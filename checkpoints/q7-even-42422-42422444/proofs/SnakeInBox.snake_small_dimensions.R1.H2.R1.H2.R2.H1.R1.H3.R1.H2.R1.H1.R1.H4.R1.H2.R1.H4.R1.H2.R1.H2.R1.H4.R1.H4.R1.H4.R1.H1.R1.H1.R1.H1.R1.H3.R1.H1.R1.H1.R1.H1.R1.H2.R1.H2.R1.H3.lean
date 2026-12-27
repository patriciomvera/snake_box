import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s25587 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131950724382778) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 954863182198259764) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 720658405899026440) (lf 1744981) (lf 1744981)) (node (lf 136905708437720) (lf 972886377069412422) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 81605370723245044590002182) (lf 119852807700504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557072917) (lf 1035953265466703924) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930391) (lf 7231844329804901122060) (lf 136904298930391) (lf 136904298930391)) (lf 3244337)) (node (node (lf 84022336846697872777953286) (lf 918820090991247388) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 112157300195386) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 101165136740374) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457393)) (node (node (lf 10805829783) (lf 1116978477548781596) (lf 10805829783) (lf 10805829783)) (node (lf 8043708269824413548682) (lf 9150548947436481200212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929871) (lf 130852890460196) (lf 62129856929871) (lf 62129856929871)) (lf 105562176487464))) (node (node (node (lf 1597587) (lf 1080989262411497483) (lf 1597587) (lf 1597587)) (node (lf 15906250917) (lf 126450682773556) (lf 15906250917) (lf 15906250917)) (node (lf 9003002017000365523092) (lf 10737680392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163)) (node (node (lf 1187857) (lf 963882476215304216) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 1026920777309962294) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350227) (lf 5903633724897170210836) (lf 122610379350227) (lf 122610379350227)) (lf 3490121)) (node (node (lf 48929945346057) (lf 8486322014807327686684) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734412128261) (lf 1117010363385823290) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369789603) (lf 7453205266386399789082) (lf 15369789603) (lf 15369789603)) (lf 3219847)) (node (node (lf 53330676293657) (lf 963870381587218472) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713566560397) (lf 9150611998930776129622) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 130853024677926) (lf 132507124990128) (lf 132507124990128)) (lf 112155286732811))) (node (node (node (lf 13221666949) (lf 1008892084880637976) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 981896874993221684) (lf 11879702699) (lf 11879702699)) (node (lf 135804250415255) (lf 108863999754248) (lf 135804250415255) (lf 135804250415255)) (lf 3244303)) (node (node (lf 1812111379) (lf 1008923970718318616) (lf 1812111379) (lf 1812111379)) (node (lf 4228341787) (lf 8412679167994082541622) (lf 4228341787) (lf 4228341787)) (node (lf 14832804045) (lf 720657309608706068) (lf 14832804045) (lf 14832804045)) (lf 3391835)) (node (node (lf 981871590655615114) (lf 7896071240443822080028) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 6912860231) (lf 1080990361923141690) (lf 6912860231) (lf 6912860231)) (node (lf 1099008066820014244) (lf 101165807829024) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 105562176487448)) (node (node (lf 1008911880453079184) (lf 1008911876090232872) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6375989319) (lf 16443179016) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 909834889216999492) (lf 2023635) (lf 2023635)) (lf 136347495333899))) (node (node (node (lf 352267) (lf 117653515960344) (lf 352267) (lf 352267)) (node (lf 16174686383) (lf 1008923970718318644) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348761) (lf 122052099571720) (lf 53332287348761) (lf 53332287348761)) (lf 3277083)) (node (node (lf 46732801187861) (lf 126450951569432) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575599) (lf 918839882200645690) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 909808493958610964) (lf 15101321375) (lf 15101321375)) (lf 3457381)) (node (node (lf 121506840682645) (lf 8412670146501176623132) (lf 121506840682645) (lf 121506840682645)) (node (lf 5973352517) (lf 8043735291414593568844) (lf 5973352517) (lf 5973352517)) (node (lf 1108012517094375590) (lf 747687703466000420) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 85770967089180)) (node (node (lf 55528894308389) (lf 981902372551442472) (lf 55528894308389) (lf 55528894308389)) (node (lf 5839167571) (lf 16443441240) (lf 5839167571) (lf 5839167571)) (node (lf 2040055) (lf 108864402407486) (lf 2040055) (lf 2040055)) (lf 105557411708939)))) (node (node (node (node (lf 1106053) (lf 963882479503720524) (lf 1106053) (lf 1106053)) (node (lf 1333091880732508196) (lf 1026920777309929524) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531270608053633044) (lf 82468740972552) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 122059079008326) (lf 2007261) (lf 2007261))) (node (node (lf 1433745) (lf 7114014744) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 126450951569460) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454570708) (lf 828752500785184780) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3522869)) (node (node (lf 118209782145171) (lf 1008892084880834588) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235326147) (lf 981901273039798330) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961569) (lf 882787995705966614) (lf 123709890961569) (lf 123709890961569)) (lf 3391859)) (node (node (lf 12819095707) (lf 105557411659816) (lf 12819095707) (lf 12819095707)) (node (lf 981897982089117834) (lf 9150566961834990714964) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 909828290939273254) (lf 16175194287) (lf 16175194287)) (lf 119856096297000))) (node (node (node (lf 872488965) (lf 131950455947370) (lf 872488965) (lf 872488965)) (node (lf 129754184630436) (lf 918839882200645684) (lf 129754184630436) (lf 129754184630436)) (node (lf 52232641372183) (lf 101166210138120) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 5435957261) (lf 1035940071326973976) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 1116992771199549494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867210) (lf 675621313334919188) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457357)) (node (node (lf 48930482233353) (lf 864776894657544220) (lf 48930482233353) (lf 48930482233353)) (node (lf 125908377247941) (lf 1080983764853276730) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 101165405175834) (lf 1876069) (lf 1876069)) (lf 9060024331)) (node (node (lf 87046201075363972919787536) (lf 112155286781992) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 990904631520952460) (lf 1008926170412744794) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 909828291610361904) (lf 974947) (lf 974947)) (lf 116557561364532))) (node (node (node (lf 188423) (lf 1080949679992307736) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 112157300195380) (lf 11745452199) (lf 11745452199)) (node (lf 8191327264458147414166) (lf 1507336) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195157)) (node (node (lf 12013707411) (lf 1117010363385823256) (lf 12013707411) (lf 12013707411)) (node (lf 532539) (lf 8265123229802647207990) (lf 532539) (lf 532539)) (node (lf 1826911) (lf 91269397528596) (lf 1826911) (lf 1826911)) (lf 3277151)) (node (node (lf 18143888236565) (lf 8486367050803601473564) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023109831) (lf 1117024657037197370) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400242012121219110) (lf 7305793446681575456800) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 116557561364504)) (node (node (lf 2886000675) (lf 1008918473160097832) (lf 2886000675) (lf 2886000675)) (node (lf 16040714443) (lf 134702523744288) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 972886383511928902) (lf 1728691) (lf 1728691)) (lf 864791193073483830))) (node (node (node (lf 1400971) (lf 126450682724376) (lf 1400971) (lf 1400971)) (node (lf 16174686353) (lf 1117010363385823284) (lf 16174686353) (lf 16174686353)) (node (lf 6510288981) (lf 15972810760) (lf 6510288981) (lf 6510288981)) (lf 3244321)) (node (node (lf 117108525670547) (lf 819740897712603164) (lf 117108525670547) (lf 117108525670547)) (node (lf 864796144030826654) (lf 1008911876090232890) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070927) (lf 9932767252) (lf 14967070927) (lf 14967070927)) (lf 3408231)) (node (node (lf 990879889489084564) (lf 9150539909450900865052) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1477229061658427460) (lf 9150548943038434689100) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1630363545429098570) (lf 96768029491236) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85771235573788)) (node (node (lf 125355399856260) (lf 1008926169741606952) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107619411) (lf 720652908340805640) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 891820483728162884) (lf 2023655) (lf 2023655)) (lf 116557561364538)))) (node (node (node (node (lf 1597573) (lf 1035940073541779532) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1116992771199516724) (lf 1400875) (lf 1400875)) (node (lf 121510330785989) (lf 101165404733448) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577847487) (lf 122059347443786) (lf 16577847487) (lf 16577847487))) (node (node (lf 1695883) (lf 981890277923356696) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 136347495776308) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 909828289194442764) (lf 1794139) (lf 1794139)) (lf 3522871)) (node (node (lf 963870385950048390) (lf 1080949679992504348) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14161633475) (lf 116555346772026) (lf 14161633475) (lf 14161633475)) (node (lf 123709958062240) (lf 108861718052886) (lf 123709958062240) (lf 123709958062240)) (lf 3375481)) (node (node (lf 14966841503) (lf 119852807651368) (lf 14966841503) (lf 14966841503)) (node (lf 42336231399437) (lf 9150611997831264501844) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 104464745218086) (lf 1974385) (lf 1974385)) (lf 9329000488))) (node (node (node (lf 2483134469) (lf 85765396856856) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1008911876090232884) (lf 3288719403) (lf 3288719403)) (node (lf 103367511405016791359471638) (lf 11140382728) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293449)) (node (node (lf 3288604689) (lf 981901273039798296) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 918834386655871030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 7305604288900155785236) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424597)) (node (node (lf 10330573015638421438472) (lf 981870486714007580) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1026937276964839618) (lf 123152416636986) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603336999258325028) (lf 107762474844186) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85771235328024)) (node (node (lf 106113677893777) (lf 123151745237032) (lf 106113677893777) (lf 106113677893777)) (node (lf 1062970472097415308) (lf 9150621008329054142554) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811059) (lf 882802289357127728) (lf 811059) (lf 811059)) (lf 123154631229492))) (node (node (node (lf 1368199) (lf 105557411561496) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 981901273039798324) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 972885277557686280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211543)) (node (node (lf 14161207443) (lf 1080983764853276696) (lf 14161207443) (lf 14161207443)) (node (lf 532509) (lf 8486511180285328752694) (lf 532509) (lf 532509)) (node (lf 12913153249393488019486) (lf 101165002522644) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408225)) (node (node (lf 18143888187405) (lf 7822338307344378200092) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575865442438) (lf 9150539929242110165056) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 127008828350631) (lf 7969885240535582031904) (lf 127008828350631) (lf 127008828350631)) (lf 123154362794008)) (node (node (lf 15235063971) (lf 1117004865827602472) (lf 15235063971) (lf 15235063971)) (node (lf 6510223439) (lf 134704671424600) (lf 6510223439) (lf 6510223439)) (node (lf 2007253) (lf 118759604551760) (lf 2007253) (lf 2007253)) (lf 963870384875814966))) (node (node (node (lf 81000833945388945089052676) (lf 954863182198259736) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 119853881704500) (lf 3691421747) (lf 3691421747)) (node (lf 5973385241) (lf 81373255860236) (lf 5973385241) (lf 5973385241)) (lf 3227943)) (node (node (lf 116558702747794) (lf 954848888546983964) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691389089) (lf 1080969471201902650) (lf 106115691389089) (lf 106115691389089)) (node (lf 8265145767599913156766) (lf 7969714098252183502870) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391851)) (node (node (lf 2214846491) (lf 8855419025868775440412) (lf 2214846491) (lf 2214846491)) (node (lf 58829174317131) (lf 981896876067078220) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177957) (lf 12349374500) (lf 16175177957) (lf 16175177957)) (lf 954848892238331932)) (node (node (lf 56628540153895) (lf 1117015860944044072) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916739) (lf 693635708220506120) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 972885277557784644) (lf 16577781943) (lf 16577781943)) (lf 119856096297018)))) (node (node (node (node (lf 1204363) (lf 1026943869671735392) (lf 1204363) (lf 1204363)) (node (lf 11879669925) (lf 117653516009524) (lf 11879669925) (lf 11879669925)) (node (lf 119311307415701) (lf 891800691847462920) (lf 119311307415701) (lf 119311307415701)) (node (lf 16510599358) (lf 130856380121176) (lf 16510599358) (lf 16510599358))) (node (node (lf 1433759) (lf 105560230330392) (lf 1433759) (lf 1433759)) (node (lf 135802505339063) (lf 954863182198292534) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275482) (lf 111060070252556) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3547567)) (node (node (lf 13745439023113) (lf 7822239228152575868956) (lf 13745439023113) (lf 13745439023113)) (node (lf 5704884293) (lf 1008923970718318650) (lf 5704884293) (lf 5704884293)) (node (lf 7181475939) (lf 122055857782806) (lf 7181475939) (lf 7181475939)) (lf 3473785)) (node (node (lf 35736342732825) (lf 7113965608) (lf 35736342732825) (lf 35736342732825)) (node (lf 1495237412451287052) (lf 8486511197877514797142) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792661942320) (lf 108862791794726) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 100059182432267))) (node (node (node (lf 10000375941) (lf 918820090991050776) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 1080969471201902644) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 882802288551657480) (lf 122610110881991) (lf 122610110881991)) (lf 3260685)) (node (node (lf 11879456909) (lf 116555346771992) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 8265096208204882935862) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 828750302298767380) (lf 14832853149) (lf 14832853149)) (lf 3359063)) (node (node (lf 120407194837147) (lf 85769020981276) (lf 120407194837147) (lf 120407194837147)) (node (lf 8412670172895966150788) (lf 125351439925306) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260036) (lf 118757591285786) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 100064618266648)) (node (node (lf 864779649745649808) (lf 131948912001064) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6376005711) (lf 9150621011627589025888) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 909831590682116158) (lf 2007267) (lf 2007267)) (lf 126450682724363))) (node (node (node (lf 79790579942186610048679940) (lf 3892740120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62126769446953) (lf 116555346772020) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426882133) (lf 972886377069330440) (lf 66526426882133) (lf 66526426882133)) (lf 3326231)) (node (node (lf 1220629) (lf 123152416636952) (lf 1220629) (lf 1220629)) (node (lf 96111964126363120197550110) (lf 8486529194683838267446) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195679) (lf 107762072190996) (lf 123710025195679) (lf 123710025195679)) (lf 3514795)) (node (node (lf 88521223397525) (lf 918820093004709916) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294601) (lf 8412724209487914467392) (lf 4765294601) (lf 4765294601)) (node (lf 135805189808295) (lf 10738073632) (lf 135805189808295) (lf 135805189808295)) (lf 131950455947288)) (node (node (lf 12013887651) (lf 1026937269984591912) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192781) (lf 134703462613062) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 14899675230) (lf 8121147447) (lf 8121147447)) (lf 1035927978913873974))) (node (node (node (lf 10537246853) (lf 105557411708952) (lf 10537246853) (lf 10537246853)) (node (lf 12282388627) (lf 1035951066443415604) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 7305604284502109274124) (lf 66526963769369) (lf 66526963769369)) (lf 3195179)) (node (node (lf 1237015) (lf 1116978477548240924) (lf 1237015) (lf 1237015)) (node (lf 106115624272032) (lf 981896874993221690) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332689952801) (lf 828753600967917590) (lf 53332689952801) (lf 53332689952801)) (lf 3285391)) (node (node (lf 4228112411) (lf 8855446047466539712540) (lf 4228112411) (lf 4228112411)) (node (lf 99739700883462732043010058) (lf 9150611993433217990732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941733) (lf 108862657576996) (lf 1941733) (lf 1941733)) (lf 9060122664)) (node (node (lf 819750800901554310) (lf 136347495776296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430134419) (lf 891794094777597960) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 130855037943876) (lf 25233924214) (lf 25233924214)) (lf 126450682773515))))) (node (node (node (node (node (lf 286725) (lf 136347495383051) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 963870381587218484) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734814781461) (lf 101165136265224) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437688) (lf 999907975236288582) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187979) (lf 123151745237016) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 125351439925300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930389) (lf 7305631306099873546252) (lf 136904298930389) (lf 136904298930389)) (lf 3391797)) (node (node (lf 84023517438318590189256710) (lf 954848888547082268) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13356277955) (lf 1080976068271767610) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 972878684648833046) (lf 123710025212121) (lf 123710025212121)) (lf 3482023)) (node (node (lf 12819112095) (lf 9150666010240467468316) (lf 12819112095) (lf 12819112095)) (node (lf 927853687049044106) (lf 8412697198885266473044) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929839) (lf 828759099599880230) (lf 62129856929839) (lf 62129856929839)) (lf 112155286634507))) (node (node (node (lf 1597603) (lf 126453166194790) (lf 1597603) (lf 1597603)) (node (lf 15906250893) (lf 7114014772) (lf 15906250893) (lf 15906250893)) (node (lf 9003002018649834291348) (lf 101166075904008) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3482023)) (node (node (lf 1140957193) (lf 981896874993221656) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 1035927976698921014) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 828744804740546580) (lf 122610245066955) (lf 122610245066955)) (lf 3162443)) (node (node (lf 18143619751945) (lf 819740901202378780) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111747289283) (lf 1008926169741606970) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 720660608143589402) (lf 15504007363) (lf 15504007363)) (lf 3416479)) (node (node (lf 87045020344130017658339344) (lf 981884780365135912) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 121509793800333) (lf 1117010363385987158) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124990128) (lf 12349423658) (lf 132507124990128) (lf 132507124990128)) (lf 112159514787892))) (node (node (node (lf 13221798021) (lf 1026906483658555416) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 1008918473160097844) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631447) (lf 111063023042568) (lf 122609976631447) (lf 122609976631447)) (lf 3260687)) (node (node (lf 1812127763) (lf 1026938369496236056) (lf 1812127763) (lf 1812127763)) (node (lf 3959840795) (lf 8486466144289054965814) (lf 3959840795) (lf 3959840795)) (node (lf 14832803997) (lf 7969714097152671875092) (lf 14832803997) (lf 14832803997)) (lf 3440987)) (node (node (lf 981870491076804746) (lf 8043645193033766928412) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 6912925767) (lf 1117019159478976570) (lf 6912925767) (lf 6912925767)) (node (lf 1892455) (lf 972878685319921696) (lf 1892455) (lf 1892455)) (lf 105557411430411)) (node (node (lf 1008911880453062800) (lf 1116998268757737512) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7449862223) (lf 2007048) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 107764488208452) (lf 2023603) (lf 2023603)) (lf 136348770959412))) (node (node (node (lf 614411) (lf 119852807651352) (lf 614411) (lf 614411)) (node (lf 132504104607919) (lf 1026938369496236084) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120901719) (lf 655368) (lf 8120901719) (lf 8120901719)) (lf 3293467)) (node (node (lf 46732801122309) (lf 136347495776280) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575583) (lf 954868679756480570) (lf 12953575583) (lf 12953575583)) (node (lf 122610245099727) (lf 111060607123476) (lf 122610245099727) (lf 122610245099727)) (lf 3506533)) (node (node (lf 121506840682637) (lf 8486457122796149047324) (lf 121506840682637) (lf 121506840682637)) (node (lf 5436383241) (lf 9150539935839179931724) (lf 5436383241) (lf 5436383241)) (node (lf 1108016365720617126) (lf 91270471270436) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 85765396856843)) (node (node (lf 10773132748219717271556) (lf 1008923970718318632) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107603027) (lf 16443621486) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 972881979022901310) (lf 16712130791) (lf 16712130791)) (lf 105562444922938)))) (node (node (node (node (lf 1138821) (lf 981896878281670732) (lf 1138821) (lf 1138821)) (node (lf 1333088032240467976) (lf 1035927976698888244) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1531272257522401300) (lf 972859988789870600) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1941725) (lf 999910174259544138) (lf 1941725) (lf 1941725))) (node (node (lf 1695889) (lf 131948912001048) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 1080990361923141684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354006221012) (lf 90169349013516) (lf 136354006221012) (lf 136354006221012)) (lf 3359031)) (node (node (lf 118209782210711) (lf 1026906483658752028) (lf 118209782210711) (lf 118209782210711)) (node (lf 13624729795) (lf 1008922871206674490) (lf 13624729795) (lf 13624729795)) (node (lf 123709958095064) (lf 107762206408726) (lf 123709958095064) (lf 123709958095064)) (lf 3424627)) (node (node (lf 14966579355) (lf 112155286732840) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 8412724220483030745172) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 972878685722574886) (lf 16040911055) (lf 16040911055)) (lf 123154362794024))) (node (node (node (lf 1409359877) (lf 131948912394251) (lf 1409359877) (lf 1409359877)) (node (lf 129754184630412) (lf 954868679756480564) (lf 129754184630412) (lf 129754184630412)) (node (lf 65426780905495) (lf 882796790993436680) (lf 65426780905495) (lf 65426780905495)) (lf 3211529)) (node (node (lf 2214731785) (lf 1080976068271767576) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 7822338321638029361206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867162) (lf 7969669061156398088212) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490125)) (node (node (lf 10330573015638421454868) (lf 918820090991296540) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 117111747289221) (lf 1117012562409111610) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848542276) (lf 972878684917268506) (lf 195719848542276) (lf 195719848542276)) (lf 9328607239)) (node (node (lf 106113677910173) (lf 116553870164008) (lf 106113677910173) (lf 106113677910173)) (node (lf 1062962225558880396) (lf 8855464095949909688410) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 12349472816) (lf 974931) (lf 974931)) (lf 117653515960331))) (node (node (node (lf 319495) (lf 1116978477548142616) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 1080976068271767604) (lf 12819226795) (lf 12819226795)) (node (lf 9076798002144061571222) (lf 12751192072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227925)) (node (node (lf 14161191059) (lf 1026940568519524376) (lf 14161191059) (lf 14161191059)) (node (lf 483381) (lf 8855419040162426601526) (lf 483381) (lf 483381)) (node (lf 53332690034775) (lf 792714903646765076) (lf 53332690034775) (lf 53332690034775)) (lf 3318163)) (node (node (lf 18143888236557) (lf 864776897476165660) (lf 18143888236557) (lf 18143888236557)) (node (lf 963883583311200390) (lf 7822338327135587500096) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13208400238163494748198) (lf 882793493264105504) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 117656804573208)) (node (node (lf 11208532131) (lf 1026932871938015272) (lf 11208532131) (lf 11208532131)) (node (lf 14966972615) (lf 16442982432) (lf 14966972615) (lf 14966972615)) (node (lf 1108019663920054450) (lf 13289062470) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 918834388870463542))) (node (node (node (lf 1663115) (lf 7113965592) (lf 1663115) (lf 1663115)) (node (lf 132504104607889) (lf 1008926169741606964) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769429) (lf 828743704692031500) (lf 66526963769429) (lf 66526963769429)) (lf 3277089)) (node (node (lf 117108525670533) (lf 85765799608348) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581121) (lf 1026926274868150330) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 118757188632596) (lf 14967070879) (lf 14967070879)) (lf 3424615)) (node (node (lf 990879889489084556) (lf 8265105201110486532124) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1477229061658427400) (lf 8265123241897275113548) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 1630363545429098538) (lf 882806693040783396) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 864776894657298443)) (node (node (lf 1368103) (lf 1035947767908483112) (lf 1368103) (lf 1368103)) (node (lf 5839151123) (lf 909804095508938760) (lf 5839151123) (lf 5839151123)) (node (lf 2023639) (lf 7969885260326791331908) (lf 2023639) (lf 2023639)) (lf 117653516009483)))) (node (node (node (node (lf 1204359) (lf 112157300195339) (lf 1204359) (lf 1204359)) (node (lf 10994520702000933650442) (lf 105557411708980) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 117112149942421) (lf 10334978056) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040845503) (lf 14496235600) (lf 16040845503) (lf 16040845503))) (node (node (lf 1302663) (lf 1008911876090232856) (lf 1302663) (lf 1302663)) (node (lf 101717107957911) (lf 1117024657037197364) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909905995) (lf 101164465651724) (lf 52232909905995) (lf 52232909905995)) (lf 3277119)) (node (node (lf 963870386419851398) (lf 1116978477548339228) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15235375299) (lf 1080980466318344250) (lf 15235375299) (lf 15235375299)) (node (lf 123709823844512) (lf 111060741341206) (lf 123709823844512) (lf 123709823844512)) (lf 3408249)) (node (node (lf 1318945) (lf 123151745187880) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 8855473099850629562452) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 7305793449980110340134) (lf 62129856716849) (lf 62129856716849)) (lf 131950724382760))) (node (node (node (lf 4630618117) (lf 819740897712504856) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1026926274868150324) (lf 3288719399) (lf 3288719399)) (node (lf 122610110882003) (lf 101166478606344) (lf 122610110882003) (lf 122610110882003)) (lf 3178765)) (node (node (lf 5436088337) (lf 1008922871206674456) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184567) (lf 9150503894947532996662) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 7453178241490100633620) (lf 15101305051) (lf 15101305051)) (lf 3473749)) (node (node (lf 1269787) (lf 1008892084880883740) (lf 1269787) (lf 1269787)) (node (lf 954875284410613892) (lf 1080987063388209210) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 195719848296484) (lf 891797393983979546) (lf 195719848296484) (lf 195719848296484)) (lf 9060024344)) (node (node (lf 123705863938193) (lf 125351036928040) (lf 123705863938193) (lf 123705863938193)) (node (lf 1695823) (lf 8486529217773582450784) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 891809488611885104) (lf 679987) (lf 679987)) (lf 125351036878859))) (node (node (node (lf 1630343) (lf 116553870016536) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 1008922871206674484) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 999906875724562440) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 12013756563) (lf 1117012562409111576) (lf 12013756563) (lf 12013756563)) (node (lf 434205) (lf 1008906379203444790) (lf 434205) (lf 434205)) (node (lf 123710025195735) (lf 972878684514615316) (lf 123710025195735) (lf 123710025195735)) (lf 3440993)) (node (node (lf 2214830101) (lf 8043699236229295472668) (lf 2214830101) (lf 2214830101)) (node (lf 8486466157489704943750) (lf 8412679173491640680512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941383) (lf 108862389141536) (lf 135805726941383) (lf 135805726941383)) (lf 123154631229464)) (node (node (lf 11476983971) (lf 963886874261880872) (lf 11476983971) (lf 11476983971)) (node (lf 7583965263) (lf 2007224) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 122058139484240) (lf 2023543) (lf 2023543)) (lf 981884783653765174))) (node (node (node (lf 9887797105876965343236) (lf 963870381587218456) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 1080983764853276724) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 82472767504396) (lf 66526426865689) (lf 66526426865689)) (lf 3309863)) (node (node (lf 116558232961156) (lf 981870486713860124) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691323553) (lf 1116998268757737530) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 87970996813846) (lf 1843297) (lf 1843297)) (lf 3441003)) (node (node (lf 2214846487) (lf 9150566931048665137180) (lf 2214846487) (lf 2214846487)) (node (lf 58829040083011) (lf 8412724216084984234060) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175177933) (lf 1071957877390688292) (lf 16175177933) (lf 16175177933)) (lf 981870486713761803)) (node (node (lf 88858040197222780681601030) (lf 1035953265466703912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295916691) (lf 720657306387382280) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 13153992772) (lf 16577650871) (lf 16577650871)) (lf 123154631229498)))) (node (node (node (node (lf 1335435) (lf 1035951068658057312) (lf 1335435) (lf 1335435)) (node (lf 15906250923) (lf 119852807700532) (lf 15906250923) (lf 15906250923)) (node (lf 9003002018649834406084) (lf 909815090625380360) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 15973728446)) (node (node (lf 1695903) (lf 1080969471201902616) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 963870381587251254) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 9395896332) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227975)) (node (node (lf 48929945346069) (lf 8043600157037493141532) (lf 48929945346069) (lf 48929945346069)) (node (lf 6778626117) (lf 1026938369496236090) (lf 6778626117) (lf 6778626117)) (node (lf 7181492323) (lf 828750302701420570) (lf 7181492323) (lf 7181492323)) (lf 3506553)) (node (node (lf 53328528777241) (lf 131948911951912) (lf 53328528777241) (lf 53328528777241)) (node (lf 1495239061920055308) (lf 1008923971389489238) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317723467824) (lf 11140726822) (lf 202317723467824) (lf 202317723467824)) (lf 3892740107))) (node (node (node (lf 11074117765) (lf 954848888546885656) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 1116998268757737524) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881943) (lf 891809487940616200) (lf 122610110881943) (lf 122610110881943)) (lf 3293453)) (node (node (lf 11879587985) (lf 1080980466318344216) (lf 11879587985) (lf 11879587985)) (node (lf 16644513974) (lf 954863183674900534) (lf 16644513974) (lf 16644513974)) (node (lf 15101305045) (lf 7231844334202947633172) (lf 15101305045) (lf 15101305045)) (lf 3408215)) (node (node (lf 120407060603027) (lf 1080949679992553500) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026937276964839556) (lf 1080989262411497530) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1099008066820260004) (lf 90170691190816) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3892510731)) (node (node (lf 1008894837821505680) (lf 136347495383080) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449747535) (lf 9150666047623862812768) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 972881985465417790) (lf 2007251) (lf 2007251)) (lf 9060565044))) (node (node (node (lf 1138699) (lf 105557411659800) (lf 1138699) (lf 1138699)) (node (lf 62125695639569) (lf 1080980466318344244) (lf 62125695639569) (lf 62125695639569)) (node (lf 48934106603545) (lf 13288128520) (lf 48934106603545) (lf 48934106603545)) (lf 3490073)) (node (node (lf 29139004497941) (lf 1080987063388209176) (lf 29139004497941) (lf 29139004497941)) (node (lf 11732412989545260630046) (lf 1026920777712959542) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321431) (lf 891794095449096212) (lf 15101321431) (lf 15101321431)) (lf 3375461)) (node (node (lf 88521223397517) (lf 8855355975473992138780) (lf 88521223397517) (lf 88521223397517)) (node (lf 5973352519) (lf 8486511185782886891584) (lf 5973352519) (lf 5973352519)) (node (lf 1108016365720846534) (lf 118757993938976) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 136348502523928)) (node (node (lf 15235113123) (lf 1035944469373550632) (lf 15235113123) (lf 15235113123)) (node (lf 7584096337) (lf 16443293766) (lf 7584096337) (lf 7584096337)) (node (lf 7986798679) (lf 15973417070) (lf 7986798679) (lf 7986798679)) (lf 100064887128118))) (node (node (node (lf 13758472325) (lf 112155286781976) (lf 13758472325) (lf 13758472325)) (node (lf 100067571941522) (lf 123152416636980) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120901657) (lf 7453178237092054122508) (lf 8120901657) (lf 8120901657)) (lf 3244331)) (node (node (lf 30238247673875) (lf 819740897712701468) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115624206496) (lf 1008918473160097850) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332287299617) (lf 91269531746326) (lf 53332287299617) (lf 53332287299617)) (lf 3375473)) (node (node (lf 4228112407) (lf 9150593952646429409308) (lf 4228112407) (lf 4228112407)) (node (lf 113813212455107) (lf 9150666036628746534988) (lf 113813212455107) (lf 113813212455107)) (node (lf 1941709) (lf 11006509092) (lf 1941709) (lf 1941709)) (lf 3489988619)) (node (node (lf 1035923583015338118) (lf 100059450884148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 81369229328392) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 909835981749305414) (lf 206716307161176) (lf 206716307161176)) (lf 126453166161978))))) (node (node (node (node (node (lf 286739) (lf 963875882433953856) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 981884780365135924) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522516036) (lf 882787994900283400) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 13288210502) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187975) (lf 125351036928024) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 1080989262411497524) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 7453205258689818394636) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3473717)) (node (node (lf 84023517546408279848181766) (lf 963856087936040988) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 13624713411) (lf 1117004865827602490) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 12349259798) (lf 123710025212065) (lf 123710025212065)) (lf 3506545)) (node (node (lf 14966595743) (lf 100059182432296) (lf 14966595743) (lf 14966595743)) (node (lf 981897982156300426) (lf 8486484175180238897236) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175194343) (lf 96768163708966) (lf 16175194343) (lf 16175194343)) (lf 116557292929064))) (node (node (node (lf 7158066364012550996100) (lf 1080990363466727526) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906152589) (lf 131948912001076) (lf 15906152589) (lf 15906152589)) (node (lf 1761367) (lf 882795691481792520) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 2214731789) (lf 1008918473160097816) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 100062672142390) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 7231799298206673846292) (lf 122610245066907) (lf 122610245066907)) (lf 3375437)) (node (node (lf 48930482233365) (lf 8855256896282189807644) (lf 48930482233365) (lf 48930482233365)) (node (lf 125907840311491) (lf 1026940568519524410) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 91269800181786) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 87046200935750735069642768) (lf 1008906378532012072) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 130305886822541) (lf 8412724223781565628506) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175186096) (lf 11409162282) (lf 16175186096) (lf 16175186096)) (lf 116557292929076))) (node (node (node (lf 1105927) (lf 1035913683047514136) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 1026932871938015284) (lf 12819243183) (lf 12819243183)) (node (lf 122609976533143) (lf 12348686344) (lf 122609976533143) (lf 122609976533143)) (lf 3293455)) (node (node (lf 10134659219) (lf 1035945568885194776) (lf 10134659219) (lf 10134659219)) (node (lf 3959775259) (lf 963870382929657910) (lf 3959775259) (lf 3959775259)) (node (lf 14832738461) (lf 87970862596116) (lf 14832738461) (lf 14832738461)) (lf 3473755)) (node (node (lf 981871590588432522) (lf 8265006121918684200988) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217821735768159698950) (lf 131948912394298) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 12349341728) (lf 61029808136231) (lf 61029808136231)) (lf 112159246352408)) (node (node (lf 2617548835) (lf 954875276826345512) (lf 2617548835) (lf 2617548835)) (node (lf 13893198023) (lf 16442900502) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 13154844740) (lf 1859795) (lf 1859795)) (lf 100059450884107))) (node (node (node (lf 1155211) (lf 123151745187864) (lf 1155211) (lf 1155211)) (node (lf 12953460881) (lf 117654858416180) (lf 12953460881) (lf 12953460881)) (node (lf 5973401625) (lf 14496235528) (lf 5973401625) (lf 5973401625)) (lf 3178785)) (node (node (lf 83417800140907063963435012) (lf 1117024657037197336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819292335) (lf 963875879145439290) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 972858889278717972) (lf 14967070935) (lf 14967070935)) (lf 3539301)) (node (node (lf 121506572181645) (lf 954848890023739420) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973254153) (lf 8043744298613848326220) (lf 5973254153) (lf 5973254153)) (node (lf 9076870067985174806694) (lf 828755800930730020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85771235524636)) (node (node (lf 15369281699) (lf 117654858416168) (lf 15369281699) (lf 15369281699)) (node (lf 5704933443) (lf 666609712007053320) (lf 5704933443) (lf 5704933443)) (node (lf 16712130775) (lf 12751339582) (lf 16712130775) (lf 16712130775)) (lf 112159514787898)))) (node (node (node (node (lf 1204357) (lf 1026932871938015243) (lf 1204357) (lf 1204357)) (node (lf 1333091880732508168) (lf 100062672109620) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 119311307530437) (lf 10066509832) (lf 119311307530437) (lf 119311307530437)) (node (lf 16376496348) (lf 13556645962) (lf 16376496348) (lf 16376496348))) (node (node (lf 1302667) (lf 136347495383064) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 1117019159478976564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007638) (lf 91268860657676) (lf 136354476007638) (lf 136354476007638)) (lf 3408183)) (node (node (lf 819742003734659206) (lf 1035913683047710748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 1026937269984591930) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764448) (lf 891795194960723990) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3506547)) (node (node (lf 12819095703) (lf 116553870114856) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921925) (lf 9150593983432754987092) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 12349390886) (lf 16040911023) (lf 16040911023)) (lf 126452897726504))) (node (node (node (lf 2483101701) (lf 1117024658043895920) (lf 2483101701) (lf 2483101701)) (node (lf 129753781928076) (lf 963875879145439284) (lf 129753781928076) (lf 129753781928076)) (node (lf 103367511432038939215151174) (lf 891803990382395400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227913)) (node (node (lf 3288473609) (lf 1117004865827602456) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 7896125297933001785398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253801626) (lf 82473304375316) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375445)) (node (node (lf 10330573011789929414664) (lf 954848888547131420) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125907840311429) (lf 1026943867054456890) (lf 125907840311429) (lf 125907840311429)) (node (lf 195719848542244) (lf 12349292570) (lf 195719848542244) (lf 195719848542244)) (lf 85770966892568)) (node (node (lf 123705863954589) (lf 117653516009512) (lf 123705863954589) (lf 123705863954589)) (node (lf 1062970472097464460) (lf 1035947768177016922) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974899) (lf 104465416306736) (lf 974899) (lf 974899)) (lf 119852807651339))) (node (node (node (lf 581639) (lf 3489988632) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 1117004865827602484) (lf 16040452267) (lf 16040452267)) (node (lf 9076770979996205891734) (lf 891820483057057800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277077)) (node (node (lf 10403111059) (lf 1035947767908483096) (lf 10403111059) (lf 10403111059)) (node (lf 483357) (lf 9150566945342316298294) (lf 483357) (lf 483357)) (node (lf 53332690001999) (lf 96766955749396) (lf 53332690001999) (lf 53332690001999)) (lf 3342687)) (node (node (lf 15944730714125) (lf 8855301932278463594524) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177349128326) (lf 8043735284817523802176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526599) (lf 107762877497376) (lf 131407143526599) (lf 131407143526599)) (lf 119855827861528)) (node (node (lf 11476967587) (lf 112157300195368) (lf 11476967587) (lf 11476967587)) (node (lf 16040714439) (lf 16443064362) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 111063023091786) (lf 2040053) (lf 2040053)) (lf 954863185621057590))) (node (node (node (lf 1155085) (lf 131948911951896) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880016) (lf 1026940568519524404) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287332377) (lf 7305577262904345001996) (lf 53332287332377) (lf 53332287332377)) (lf 3195173)) (node (node (lf 85771907383428) (lf 864776894657396764) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362477601) (lf 1035933474257109050) (lf 4362477601) (lf 4362477601)) (node (lf 14967038159) (lf 122055723565076) (lf 14967038159) (lf 14967038159)) (lf 3457383)) (node (node (lf 990878240020267148) (lf 963856089278496796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1477229061658411016) (lf 8412697194487219961932) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1630363545428901930) (lf 891813892295540772) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 954848891969896476)) (node (node (lf 30239321546787) (lf 1117012562409111592) (lf 30239321546787) (lf 30239321546787)) (node (lf 14430150867) (lf 9395339272) (lf 14430150867) (lf 14430150867)) (node (lf 2023607) (lf 108864805060676) (lf 2023607) (lf 2023607)) (lf 117657073008698)))) (node (node (node (node (lf 1335431) (lf 1080976069815566412) (lf 1335431) (lf 1335431)) (node (lf 10994736874783047434250) (lf 112155286782004) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510599237829) (lf 101165807435784) (lf 121510599237829) (lf 121510599237829)) (node (lf 16510730462) (lf 14898937936) (lf 16510730462) (lf 16510730462))) (node (node (lf 1433735) (lf 1026926274868150296) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 864791188308705334) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 12349177868) (lf 52232909840411) (lf 52232909840411)) (lf 3309887)) (node (node (lf 7896026205551422750854) (lf 819740897981153308) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8338874188302428700867) (lf 1117009263874179130) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 10066984982) (lf 1859683) (lf 1859683)) (lf 3424633)) (node (node (lf 53328528793629) (lf 125351036878888) (lf 53328528793629) (lf 53328528793629)) (node (lf 1495239061920104516) (lf 9150566962934502342742) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317723713616) (lf 882796791798988838) (lf 202317723713616) (lf 202317723713616)) (lf 136348770959400))) (node (node (node (lf 2483200005) (lf 85765799510040) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 1035933474257109044) (lf 4228259887) (lf 4228259887)) (node (lf 119311441748167) (lf 11408850952) (lf 119311441748167) (lf 119311441748167)) (lf 3195149)) (node (node (lf 5436219409) (lf 1026937269984591896) (lf 5436219409) (lf 5436219409)) (node (lf 12886417590) (lf 7896161326730020814902) (lf 12886417590) (lf 12886417590)) (node (lf 14832853205) (lf 693635711844433940) (lf 14832853205) (lf 14832853205)) (lf 3490133)) (node (node (lf 50031738724379) (lf 1026906483658801180) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026932878448541828) (lf 1117015860944044090) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 125909316706469) (lf 108861986488346) (lf 125909316706469) (lf 125909316706469)) (lf 9060122648)) (node (node (lf 123708011454621) (lf 126450682773544) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465227) (lf 1026943867457142880) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 108863462883376) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 125353654517812))) (node (node (node (lf 2751537157) (lf 123151745089560) (lf 2751537157) (lf 2751537157)) (node (lf 1450033) (lf 1026937269984591924) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 13153894408) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)) (node (node (lf 14161240211) (lf 1026943867054456856) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 8855446061760190873654) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 12349243412) (lf 123710025195727) (lf 123710025195727)) (lf 3473761)) (node (node (lf 2214830093) (lf 8265060165114212745244) (lf 2214830093) (lf 2214830093)) (node (lf 5436399685) (lf 963875880487796800) (lf 5436399685) (lf 5436399685)) (node (lf 135805726941351) (lf 111061412429856) (lf 135805726941351) (lf 135805726941351)) (lf 125353386082328)) (node (node (lf 12013854883) (lf 981901273039798312) (lf 12013854883) (lf 12013854883)) (node (lf 6510223437) (lf 1103490773510832196) (lf 6510223437) (lf 6510223437)) (node (lf 8121147495) (lf 1507408) (lf 8121147495) (lf 8121147495)) (lf 1008906381149601846))) (node (node (node (lf 10537279629) (lf 981884780365135896) (lf 10537279629) (lf 10537279629)) (node (lf 3959873587) (lf 1117012562409111604) (lf 3959873587) (lf 3959873587)) (node (lf 8120967257) (lf 828747003226963980) (lf 8120967257) (lf 8120967257)) (lf 3408169)) (node (node (lf 954848892909928580) (lf 1008892084880736284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288670369) (lf 954875276826345530) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018385) (lf 828752501456273430) (lf 53332690018385) (lf 53332690018385)) (lf 3457387)) (node (node (lf 6375612447) (lf 8412724189696705167388) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 9150593979034708475980) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974509) (lf 7305766427282834440228) (lf 1974509) (lf 1974509)) (lf 1116978478823964700)) (node (node (lf 88859811084653856798556166) (lf 125351439925288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698602707) (lf 101165002031112) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 118760409858116) (lf 2039929) (lf 2039929)) (lf 125351036928011)))) (node (node (node (node (lf 1597579) (lf 1117015861950873696) (lf 1597579) (lf 1597579)) (node (lf 11476967565) (lf 123151745237044) (lf 11476967565) (lf 11476967565)) (node (lf 9003002018649834406036) (lf 87966299193352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195139)) (node (node (lf 1695919) (lf 1116998268757737496) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 981884780365168694) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558295504352788506) (lf 118756651761676) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408201)) (node (node (lf 18143619768329) (lf 8264961085922410414108) (lf 18143619768329) (lf 18143619768329)) (node (lf 6778691653) (lf 117654858416186) (lf 6778691653) (lf 6778691653)) (node (lf 15504023779) (lf 7231844337501482516506) (lf 15504023779) (lf 15504023779)) (lf 3539321)) (node (node (lf 53328528777233) (lf 136347495333928) (lf 53328528777233) (lf 53328528777233)) (node (lf 121509793849541) (lf 9150593984532266614870) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192107185) (lf 118758396592166) (lf 132507192107185) (lf 132507192107185)) (lf 9328607284))) (node (node (node (lf 13221601413) (lf 963856087935844376) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 954875276826345524) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415303) (lf 96762392346632) (lf 135804250415303) (lf 135804250415303)) (lf 3162383)) (node (node (lf 96767761850508) (lf 1117009263874179096) (lf 96767761850508) (lf 96767761850508)) (node (lf 136352328261814) (lf 9150539923744552026166) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 7305631310497920057364) (lf 15101305037) (lf 15101305037)) (lf 3424599)) (node (node (lf 711654513434574986) (lf 1116978477548388380) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1630279) (lf 1117018059967332410) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 91270202834976) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 9328607256)) (node (node (lf 1008911880453079196) (lf 918839882200645672) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5302214727) (lf 8855473108646722584676) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 12752191550) (lf 2007219) (lf 2007219)) (lf 7113965579))) (node (node (node (lf 106507) (lf 112155286732824) (lf 106507) (lf 106507)) (node (lf 11215908654132681310224) (lf 1117009263874179124) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510288983) (lf 13556596744) (lf 6510288983) (lf 6510288983)) (lf 3522841)) (node (node (lf 46731190542357) (lf 1117015860944044056) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691372719) (lf 8855464076158700388406) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162911) (lf 7969885233938512265236) (lf 123710025162911) (lf 123710025162911)) (lf 3391845)) (node (node (lf 121506572230797) (lf 9150503880653881835548) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436399625) (lf 9150593972437638709312) (lf 5436399625) (lf 5436399625)) (node (lf 1108016365720846502) (lf 122056528871456) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 85764591550475)) (node (node (lf 1351717) (lf 116555346772008) (lf 1351717) (lf 1351717)) (node (lf 6510223377) (lf 16443326538) (lf 6510223377) (lf 6510223377)) (node (lf 7986798647) (lf 7305793463174249873470) (lf 7986798647) (lf 7986798647)) (lf 1080963975456096310))) (node (node (node (lf 13758603405) (lf 116553870163992) (lf 13758603405) (lf 13758603405)) (node (lf 3557187621) (lf 1080987063388209204) (lf 3557187621) (lf 3557187621)) (node (lf 123709622509781) (lf 693631313797922828) (lf 123709622509781) (lf 123709622509781)) (lf 3309867)) (node (node (lf 30238650343447) (lf 85765799706652) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115221553312) (lf 1026932871938015290) (lf 106115221553312) (lf 106115221553312)) (node (lf 1585320401457315920) (lf 891813891356016662) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408241)) (node (node (lf 6375596055) (lf 8855473069064303984668) (lf 6375596055) (lf 6375596055)) (node (lf 120410416455883) (lf 8043744303011894837332) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 118758262374436) (lf 1957999) (lf 1957999)) (lf 100064618266664)) (node (node (lf 1035927981061849222) (lf 864791188308672564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569875) (lf 972858889278226440) (lf 14698569875) (lf 14698569875)) (node (lf 25233924184) (lf 8191264204709729747014) (lf 25233924184) (lf 25233924184)) (lf 7114014731))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1035933476472012864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1008906378532012084) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522515988) (lf 891795194289242120) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 118760544075846) (lf 2007277) (lf 2007277))) (node (node (lf 1302673) (lf 126450682773528) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 1117018059967332404) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866687700) (lf 720652911562194956) (lf 123159866687700) (lf 123159866687700)) (lf 3506485)) (node (node (lf 84023517546408279781031942) (lf 981870486713958428) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 963886874261880890) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 7305793441184017317910) (lf 123710025179297) (lf 123710025179297)) (lf 3359091)) (node (node (lf 10671579287) (lf 3892740136) (lf 10671579287) (lf 10671579287)) (node (lf 981896882577490058) (lf 8855419056655101018196) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175194319) (lf 891813892429758502) (lf 16175194319) (lf 16175194319)) (lf 117656804573224))) (node (node (node (lf 1089541) (lf 1080990363735162982) (lf 1089541) (lf 1089541)) (node (lf 96768433094796) (lf 136347495383092) (lf 96768433094796) (lf 96768433094796)) (node (lf 52232775720983) (lf 11006148616) (lf 52232775720983) (lf 52232775720983)) (lf 3547567)) (node (node (lf 3288473613) (lf 1026932871938015256) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 1080963973643714614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 7305586274501646270484) (lf 122610245001371) (lf 122610245001371)) (lf 3391821)) (node (node (lf 48929945329673) (lf 9150404801462079504412) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377182403) (lf 1035947767908483130) (lf 125908377182403) (lf 125908377182403)) (node (lf 1035953273856082082) (lf 96767358402586) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 9059893259)) (node (node (lf 87046201075363972919820304) (lf 105557411708968) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1062970472097464516) (lf 8486511200076538052698) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175169712) (lf 118758665027626) (lf 16175169712) (lf 16175169712)) (lf 116553870114827))) (node (node (node (lf 73735) (lf 85769020735512) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 1035940071326974004) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061571270) (lf 118759604551688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178773)) (node (node (lf 10403094675) (lf 117654858416152) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 9150548930943806783542) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265136760400524181660) (lf 90169885884436) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162463)) (node (node (lf 1286173) (lf 8412580074508629049372) (lf 1286173) (lf 1286173)) (node (lf 127008023044291) (lf 136347495776314) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219142) (lf 104464342564896) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 116557292929048)) (node (node (lf 2885984291) (lf 981896874993221672) (lf 2885984291) (lf 2885984291)) (node (lf 14966972619) (lf 1103490770692259866) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 108863999836230) (lf 1859763) (lf 1859763)) (lf 100064886734902))) (node (node (node (lf 1269899) (lf 125351036878872) (lf 1269899) (lf 1269899)) (node (lf 16174817457) (lf 1080981565829988404) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882073) (lf 14898937864) (lf 66526426882073) (lf 66526426882073)) (lf 3211553)) (node (node (lf 83418980732527781374738436) (lf 85765396955164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819292319) (lf 981890277923356730) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099679) (lf 999880487445594132) (lf 122610245099679) (lf 122610245099679)) (lf 3359079)) (node (node (lf 720662262378037388) (lf 8855392004271011168284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5973352457) (lf 8412679180088710447180) (lf 5973352457) (lf 5973352457)) (node (lf 61030076604459) (lf 828759099465662500) (lf 61030076604459) (lf 61030076604459)) (lf 85765799510027)) (node (node (lf 15369281669) (lf 1117010363385823272) (lf 15369281669) (lf 15369281669)) (node (lf 5704933395) (lf 693631310173929480) (lf 5704933395) (lf 5704933395)) (node (lf 16712130743) (lf 118760007204926) (lf 16712130743) (lf 16712130743)) (lf 116553870163979)))) (node (node (node (node (lf 1335429) (lf 1026932874555457612) (lf 1335429) (lf 1335429)) (node (lf 1333091880732491784) (lf 1080963973643681844) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119311307530389) (lf 720660604922314760) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577847519) (lf 118760812511306) (lf 16577847519) (lf 16577847519))) (node (node (lf 1433739) (lf 963875879145439256) (lf 1433739) (lf 1433739)) (node (lf 105015777091763) (lf 131948912394292) (lf 105015777091763) (lf 105015777091763)) (node (lf 136354476007636) (lf 882806691430170636) (lf 136354476007636) (lf 136354476007636)) (lf 3424567)) (node (node (lf 963857191810515078) (lf 85769020932124) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235342531) (lf 1035944469373550650) (lf 15235342531) (lf 15235342531)) (node (lf 123709958095008) (lf 7969885235038023893014) (lf 123709958095008) (lf 123709958095008)) (lf 3252619)) (node (node (lf 14966579351) (lf 117653515960360) (lf 14966579351) (lf 14966579351)) (node (lf 44535388921869) (lf 8855464092651374805076) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317645164718) (lf 7969849215037097885734) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 126453166161960))) (node (node (node (lf 1409392645) (lf 85764591550488) (lf 1409392645) (lf 1409392645)) (node (lf 129754184581260) (lf 981890277923356724) (lf 129754184581260) (lf 129754184581260)) (node (lf 103367511432038939215151126) (lf 91264834125832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260681)) (node (node (lf 5435957257) (lf 963886874261880856) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 8412634131997808754742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990912328639266970) (lf 7231817312605183361044) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391829)) (node (node (lf 10330573015638421454856) (lf 963856087936090140) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 125908377182341) (lf 1035951066443415610) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603336999258325028) (lf 7305793443383040573466) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85763786211339)) (node (node (lf 123708011454623) (lf 119852807700520) (lf 123708011454623) (lf 123708011454623)) (node (lf 8707854107422429315212) (lf 8855473103149164445786) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 7305793455477668479024) (lf 811091) (lf 811091)) (lf 119856096297012))) (node (node (node (lf 1237127) (lf 3892641816) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 963886874261880884) (lf 12819226791) (lf 12819226791)) (node (lf 9076798002144061472918) (lf 107757508788232) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162391)) (node (node (lf 12013723795) (lf 119853881704472) (lf 12013723795) (lf 12013723795)) (node (lf 532533) (lf 8412724203990356328502) (lf 532533) (lf 532533)) (node (lf 12913153249393756454942) (lf 891813891221798932) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375457)) (node (node (lf 1946378261) (lf 9150449837458353291292) (lf 1946378261) (lf 1946378261)) (node (lf 1035945575395639430) (lf 8265096213702441074752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526567) (lf 891800692518862880) (lf 131407143526567) (lf 131407143526567)) (lf 119852807421963)) (node (node (lf 12013838499) (lf 1080976068271767592) (lf 12013838499) (lf 12013838499)) (node (lf 16040845519) (lf 134703463465030) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 13557497930) (lf 2007269) (lf 2007269)) (lf 954863185889493046))) (node (node (node (lf 9887580933094851559428) (lf 136347495333912) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1035947767908483124) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 7453151215494289850380) (lf 8120901717) (lf 8120901717)) (lf 3211559)) (node (node (lf 954848892909928580) (lf 918820090991149084) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389105) (lf 105560230330426) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 828750302432985110) (lf 14967038111) (lf 14967038111)) (lf 3359083)) (node (node (lf 990879889489035404) (lf 8855401011470265925660) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663051) (lf 8486484170782192386124) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 909828290805055524) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 954848888546885643)) (node (node (lf 30239724216359) (lf 1080987063388209192) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698586323) (lf 675621309442588680) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 111063828348996) (lf 16577781975) (lf 16577781975)) (lf 119852807700491)))) (node (node (node (node (lf 1597575) (lf 1008923973335646294) (lf 1597575) (lf 1597575)) (node (lf 95668988559498) (lf 116553870164020) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510599237781) (lf 882793492458504200) (lf 121510599237781) (lf 121510599237781)) (node (lf 16510730430) (lf 15972810832) (lf 16510730430) (lf 16510730430))) (node (node (lf 1695879) (lf 1035933474257109016) (lf 1695879) (lf 1695879)) (node (lf 105015777091735) (lf 918834384642457654) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 108861046964236) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935)) (node (node (lf 18143619768341) (lf 7527091322972686172188) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 981902372551442490) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 118757322850326) (lf 6913040483) (lf 6913040483)) (lf 3449251)) (node (node (lf 53328528793625) (lf 126450682724392) (lf 53328528793625) (lf 53328528793625)) (node (lf 1495239061920104460) (lf 8412724221582542372950) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317723713584) (lf 891803991053746214) (lf 202317723713584) (lf 202317723713584)) (lf 100064618266676))) (node (node (node (lf 4630683653) (lf 864776894657298456) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 105560230330420) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748119) (lf 101166881308680) (lf 119311441748119) (lf 119311441748119)) (lf 3244301)) (node (node (lf 10805715085) (lf 1035944469373550616) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 8043735279319965663286) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 84672327663636) (lf 14832853197) (lf 14832853197)) (lf 3539285)) (node (node (lf 85231410240267290920763402) (lf 1035913683047759900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276495052932) (lf 1035953265466703930) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 10335420442) (lf 130307497435301) (lf 130307497435301)) (lf 9328558104)) (node (node (lf 123708011454609) (lf 7114014760) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436465223) (lf 8855464099248444571744) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 11811815472) (lf 2023669) (lf 2023669)) (lf 126452897726516))) (node (node (node (lf 2751668233) (lf 100059182432280) (lf 2751668233) (lf 2751668233)) (node (lf 62125695688745) (lf 1035944469373550644) (lf 62125695688745) (lf 62125695688745)) (node (lf 5973401685) (lf 108857020432392) (lf 5973401685) (lf 5973401685)) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 1035951066443415576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 9150593966940080570422) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321435) (lf 104463537258516) (lf 15101321435) (lf 15101321435)) (lf 3490145)) (node (node (lf 1946329101) (lf 8486421093999130017820) (lf 1946329101) (lf 1946329101)) (node (lf 5973270597) (lf 8486484164185122619456) (lf 5973270597) (lf 5973270597)) (node (lf 131407143297191) (lf 972865486348484640) (lf 131407143297191) (lf 131407143297191)) (lf 126452897726488)) (node (node (lf 15235080355) (lf 1008922871206674472) (lf 15235080355) (lf 15235080355)) (node (lf 7583965261) (lf 16443277380) (lf 7583965261) (lf 7583965261)) (node (lf 8121147479) (lf 14497022040) (lf 8121147479) (lf 8121147479)) (lf 1026920779927552054))) (node (node (node (lf 13758505101) (lf 1116992771199516696) (lf 13758505101) (lf 13758505101)) (node (lf 12282388643) (lf 1026943867054456884) (lf 12282388643) (lf 12282388643)) (node (lf 6510288921) (lf 7231817308207136849932) (lf 6510288921) (lf 6510288921)) (lf 3457321)) (node (node (lf 116558702747780) (lf 1080949679992406044) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115624272048) (lf 963882476215304250) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018337) (lf 90170020102166) (lf 53332690018337) (lf 53332690018337)) (lf 3506539)) (node (node (lf 2080595991) (lf 8486511165991677591580) (lf 2080595991) (lf 2080595991)) (node (lf 58829979639883) (lf 8486529206778466173004) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 891802891542118436) (lf 15906676941) (lf 15906676941)) (lf 3489988615)) (node (node (lf 88859811120685952352403462) (lf 126450951569448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430134467) (lf 882786895388639240) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161176) (lf 122058944790596) (lf 206716307161176) (lf 206716307161176)) (lf 125353654517818)))) (node (node (node (node (lf 1335443) (lf 1080989263955099748) (lf 1335443) (lf 1335443)) (node (lf 11879620749) (lf 125351036928052) (lf 11879620749) (lf 11879620749)) (node (lf 9002984002601856041108) (lf 972865486348091400) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227907)) (node (node (lf 7600842271574581133446) (lf 954875276826345496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669463) (lf 1008906378532044854) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287405265141786) (lf 122055186694156) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3457353)) (node (node (lf 48930482233367) (lf 8412535038512355262492) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042086981) (lf 1080981565829988410) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 7305631313796454940698) (lf 15369789635) (lf 15369789635)) (lf 3187075)) (node (node (lf 53330676293661) (lf 100059450884136) (lf 53330676293661) (lf 53330676293661)) (node (lf 130305886871749) (lf 8855464093750886432854) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175186156) (lf 122056931524646) (lf 16175186156) (lf 16175186156)) (lf 105557411659787))) (node (node (node (lf 11074183301) (lf 981870486713761816) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 963882476215304244) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 11811553288) (lf 119311441649815) (lf 119311441649815)) (lf 3211535)) (node (node (lf 1543675923) (lf 981902372551442456) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 8265105215404137693238) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 7453205263087864905748) (lf 15101304989) (lf 15101304989)) (lf 3359067)) (node (node (lf 8043492070650799079562) (lf 7822284264148849655836) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5839052867) (lf 126450951569466) (lf 5839052867) (lf 5839052867)) (node (lf 9003074083391570215076) (lf 909828290536620064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 105557411430407)) (node (node (lf 8265006124671624773776) (lf 981890277923356712) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6375989323) (lf 1117018059967381604) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 891820490707484740) (lf 2023651) (lf 2023651)) (lf 9329000500))) (node (node (node (lf 221195) (lf 116553870114840) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 981902372551442484) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769431) (lf 118753162035208) (lf 66526963769431) (lf 66526963769431)) (lf 3195163)) (node (node (lf 46732801155093) (lf 1080989262411497496) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575607) (lf 9150666024534118629430) (lf 12953575607) (lf 12953575607)) (node (lf 15101321423) (lf 108861583835156) (lf 15101321423) (lf 15101321423)) (lf 3424613)) (node (node (lf 88521223348365) (lf 8043735265026314502172) (lf 88521223348365) (lf 88521223348365)) (node (lf 5973270537) (lf 8855464081656258527296) (lf 5973270537) (lf 5973270537)) (node (lf 1071983720075411622) (lf 828753601907441700) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 85765396856839)) (node (node (lf 29139809902627) (lf 1117009263874179112) (lf 29139809902627) (lf 29139809902627)) (node (lf 1728595) (lf 2007120) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 891817185193279550) (lf 7986667575) (lf 7986667575)) (lf 1116992772475125814))) (node (node (node (lf 7526974222789667537028) (lf 117653516009496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187605) (lf 1117015860944044084) (lf 3557187605) (lf 3557187605)) (node (lf 136903762043093) (lf 828750301761896460) (lf 136903762043093) (lf 136903762043093)) (lf 3178801)) (node (node (lf 47832447000599) (lf 864776894657495068) (lf 47832447000599) (lf 47832447000599)) (node (lf 1597507) (lf 1035940071326974010) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 909828289865531414) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3441009)) (node (node (lf 10805829787) (lf 1080949679992946716) (lf 10805829787) (lf 10805829787)) (node (lf 120410282221763) (lf 8265105231896812109908) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929895) (lf 122056797306916) (lf 62129856929895) (lf 62129856929895)) (lf 9328607272)) (node (node (lf 1035927981531652230) (lf 918834384642424884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043744303020015894674) (lf 9932275720) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775325369) (lf 111063962566726) (lf 136905775325369) (lf 136905775325369)) (lf 9329000506))))))
set_option maxRecDepth 524288 in
private def p25587 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7da0fac04b03e9041e024810682070124081410580920412080c04902010de6031837880e3017403846eb87b20e5236fc7170e151b6638b86ea8d7b1c5c35e468f8e2e1a3a353c7170dbd1a8e39186a6800f1c3c003464b8e1e192a31ec71f0c791a6638f86a28d131a64344465d8d32197236bc6d90dad1ad636c86b48d571b6435546a18db21a82377c7030de91bb638186ec8d531c0c354469f8e061a7a370c7030dc1187e392861e8dcf1c9437746cd8e4a1b9a34bc6970d9919ae37c866a8cdb1c8433645b58e1a16d230fc7070b69001e30f800685b30b1c0bc823b05b13a660258e989d57030c0248eaa9d9701447654e918bca3a4272ec03f1cb90e0603583808a77173c29d41f980a207e21c1c06b07050e1e035838683fb01440fe41fb80a207ea0ffc05103fd085e0348216883b174420e434d80a60d32086c04f0219044e0278112822b013c08a407f80ca01fa088c04f0221043e027810e8a73173c29c45418b9e150229ec5cf0a7914fe2e7853e88471744211441f8ba2107a20dc5d1083510862e884208c07173430146058b9a1812714c0671c5104fe033813e827b019c09e414380ce050a1a7c053069d0d4602983508697014c1a54ed380d23b4a77dc5e30c0139361858e4c9df319a40d14eb9815a3ae277bc5770c1932fe2bd822898df32fc0a5814918dd32fe642814d197d3bd62bd83a69de7061428381ba86a7014c1a94da99b5208146214ef19b120a1c67f463182f618c24a1c943059224c2764c0bf022e0402364c1e11c6d020626780811d921b22321c64301013bbe17a82b49d6b3ad4039464d8df21932776c6730dd13a6611c8e98848301a4120809e870b01ac1c24eeb84d2027a773c0bb03750e26035838884bb05e402f8ee683c7078c167825c9dd30a1c3184ee781860a1c7574ecd811609b2759c02900e5084e02f82129d3f3ad403747098832123a365c047023a040a349c11d1d9918f631e80808ce71c8c38485b48caf00fc076402d808e080c01680588c63011c31886cb0ce607cc00280031d3d18c602386310cae3aca31fc6f90d25187600380810c7e187233ec6cb0cf93a9e0348ea69dcb013c0c7843b021d3b760bc805f1db93b8e0e6822a9dc3031474d4edf85f60afa76ec2d9026e1a5634a86cb0cc53ad675a808092cb01a44b24edb852a0bea756c1cb1d593b662fa82ba84270b1c1094ed787d2132c24c4ed587c61012762c06104252d1654782cb16892bbe7628aee9da33b445114ed38482085a768c2c9146d3b3e16582cf15dd3b3602380ab02e6068c08086530cd118ee33e86cb0c7524e6165893892cb074c1248216917322e44358a5901ba243a45cc8b901b6037c4b248b9917203844234ecb848607e233bc7030ced3b2637c86429d1f0f8c2398e8e9d8f399427f4ec5859628da360c7230d813b0e27f8e650bf51c5638b87148c8b191404046af8e461aba760c9b70596266275fc2cb136d3af60da82fa9d37013c0c68e9a8ce31c3c3384ebb8cd218b6387862c9d73012c1028eb89d5f01240408eaf020d3ae601580588c6b1c8431a4e9d8b6a3a7436d46798e4219e275bc1b505f93ad631e871f0c65190632080808d371c3c34d4eb380b200040804eb19d5e020232ac6550101194e38786529d5f194c38786408cab190c32a81008c9f1c7c3274e9780b2020474b86289d5b093c028829503f1198637c86609d5705dc080465f8e42197a754c22b045e01a41258ea7839a085a31fc7210c7d3a9633281a49d4702c4750c1a301023a5c332414180ce050274fc10100b2193c38f86288c931c843244e9d8e4a1c1a725c06b1c95188631086728de31c8c3784e9b852e04320a2c06702893a660e481f2828b03340a2467f84ba020433f8e978e3e18f2380c41901e5188e31187009d2b019c0a24e938b0a185a348c47507b6399a313c6270d213a462e8847f0c09075e0ea81d70b953a3e20386258d6a17ec312871a9d1b066c27f4e8b8baa17da744c7130d071c8c3414e878bb60d0c2164e858bce173415986048c0317343004e839c9e0092740c6b1080d1a2e392868a9cff0f8c2034e7d81fe0a2a385c70b0b691ac638b86b09cf7178430b465b8c4a196a73cc05708ca302a73bc6ad0d7f1c9435f4e758d7e1c943884e73836a144a738c6ad0d731c9435c426b84d6098c04f4e6f803e00842934e6d8bbe118407f842e9cd716e471c4e698b7e16e424186009ccf17dc27e8e658e2a1c5c3694e6388ae39861f084049cbf003401083329cbb03240764e5b80d60f1418583889cb303140764e5781da007c0f44e558796063c22284f09ca7022c04d81ba8cab1be432a4e518122025c0124e4f839e07442e54e4d80a60f141a54e4b878e0e22724c59f0b4e091c1e7809e9c8f12f41d64e458b7e17142254e43830a13c2363c71f0d8d070e25e83b0837b070c04381bc9c8315ec3064e3f8b9a1784302444f813206fa224c44f0b82112271ec185037614143064e3b80a60c0c1a64e39898a18322b6c3750ad938de2fc852d1c6b1c4c36ec7230db938ce2dd8e318af638be25e860c9c5b0dd424e4e2b8bae119c2fd4e2981aa04fa713c4750bf938962ec85fa929b253416482d1127525364a682cd15e1388e1f883f3004938862658e1f87d2125a70ec45d07aa386a5bac3d707b62dd270dc34306d1) (q (ReplayFast.packedGroup 6 0x2442c7808f003607e40f681ef1bb5082635386fe83df15fc3ed41ed83e2363207dc0fb03ba1cf43e38fcf1fa2023c03580650032002c034801b03f21dfc64281ed04f61e740f482710af21ffc1158255041207bc0f887fb0a3a0dcc02b8c0286e71e7439e872b00ca006400580ff01fa1fb42f785cb07da0fd43f480f30fe2037c635837506ee2fd405180290e0d082667c82091852046433a8683050507b667f8d89188636e46d4811d1a7d03ee39e872b0f8e3f3c7e8808f00d6019402d8069003608b42bd857903f21dfc3f287ff0fee03ec0f0879c81f735bc6af8c8919ea308c1b9837103de07b407e80fb014600a430e500b81b20a0a804c7490fe1401e35c842e9d2717a4749466783e2199a802c3d70b29400e0358067097212b2800c5e30c05181624086049fdf12f47f74fff8b6a3ff635a84049ff7019400c800b00ce03cc0b64ff98ae218327fbc4c507593f8e2598fe29f9f3f3c15d4fef8ae63fba7fac065001601a400d81e904593fce03280690456089c2bc8fd49fb7019403482671fb53f8603280671fc13fc625d847d1eed3fbe035806507593fb628c852c9fc701ac03384d709593f8625f81b502d53f3e7e7870d05ea17347f184c30c1a002c00d8fe11fd715e40f44fe986ea15a27f1c0650032002c034806701e605b47e9c60b04551ea61ba84968ee311b473f474980d6019c25a8fe28e631cc43b8873701c21d223b8c0dd01b61ea2398c7310eca037c3b84fcf9f9e3f4c3b44fcf859a3f3a73ec5df1cf93f9e1f0845b080d39c62ef80ff08b603742178e71080d3f9634486b68e1b019400c800b00ce1c340b34fe387de12ba7f0c06500d2019c113822d05ea3f7e305816a851703e41454fdd80ca002c034801b0c1a32141164fdb8aea08aa7ecc6e10a553f5e047808304d93f56005801b03d1189e14586270bf11c76035806707ea139425846278c4e1c727e9c2cb0ec93f4600c808d021918162f2860498fb05440a48c7c8b3309542cc4fcf85a61e727e6c24903a607ea4ecc9d90636271227dc1d903b6172a27bc4f709f631827e5c0bb1f93060c04f4fc78176061404f4fc5879a0d427e1c183048a0bcc1744fc19c6a17e27dac04f1f693efe28c8530854b010c1524fb79f6e0af27decf570ad53eee2cb8fb98c461c627dbc5e50306070424082b50c093ed602984489f670f3430a454d88720c3c30a854d06993ec61c780709f5f00fc0794ec580de18ec7624fad80d2092c04f4fab849e07e27d4c50502c606fa7d3c1c71d893e962918fa38be2172a7d0c2650af601dc1154f9f830e033408a4f9d88723e161e583509d630f147c2410582e63ac40824f9b8312092c1744f99898a01f40b74f97868638127cac92d05a22b8a7c9c5170a593e461f08455080d3e3e36686da9f1b12ec3064f8b8976106a7c4c5e70c053e1e1fa84aa81ef031c09e40f181ee00340784f8586160d3219dc52b0d4e1bca198c33100220cea7c1c4b507de10727c0c6af0dba14ac2d784049eff173c3064f7d87de10827bdc5f308a1107e1f6841e9ef3171429d853900860c1c1994f7787da10727bac3290a7d3dce0da82f89ee31b9c3524f6f8da213f27b6c52100493dae02f80631e9a0f8c740ce810d853da6290851f00493d9e2358405062e0ec27b2c3ef09513bae1308eea9ec716242c381ad0a1d3d862c4809e835b06cc0d6809e9ebf094c2c747f984ce0bea3dcc7b905961fe27aec6a90d893d6e13385a29eb3018c02e8f549ea3018c0308f509eaf1c543794f5587b20e5a7a9ced70d861c542fd4f518a3215ba7a7c3c90b1d3d361f1849c9e97019405b809e9e9301940b54f47896e12ba776c3030695199e77685488347068c333806e9e8b00f403f42db858e0b6a0e1c38507120c140e14f43807e07a27a0c02f009202947a086f90c9e18ca7a0c15100dd32162e781e8983712fc0b74beb97d6306c0518c8497d702ac0528bea89c7138c79fc3f509513cf60c380cd02793cee2bd83ae9c5312947144f398bd6185a79bc06f0cce069279ac187021904060bd828702013cce1fa84b309a612a2705c13d028203542544dfd8a1218326fdcdfd07720f046fd4dfd9c160edc6fe45538a9a154c2e54f318a4e172a797c4c11e5b17443064f2b80ca05b2794c4c30c193c9e2f686149e4b136c2854ef1861e0c342e54db99de236e2791c71f06653c861f6841a9e3f161c30a4f1d87c6125a0f9c67103e53c6e1e583529a7f0bcc69f4f198c520ee431e4f178bd6136c30c4e59807e3962752c64f1d493c562b9860c9e270b1c0bc81369e2315d41164f0f821e00841a54f0d834a01c4333c6350ccd0a9638f833685470a9415185ca9d773aec0d24f0b87960d2a784c335004607a2783ce4f03d13c1618183329e07008c19a4f018b9a183277fc665034d3ace75982e89dfb0c0c1a94ec9844a183275ac4c10c1919ee1e68e3a855f0abc33d4eb384a6185274cc2850569395e2f586148e4b1afc24b472386060cda390c1630c191c7e18483070b951c5e2f584db0c291c3e36b84fc8e1b03cc385c4c302d50abe3388e98854f0a9c2e182ae8e0f017475a425d847a0972381c03f1cad1be60b98ec88d9705cc36546f580ba3aca02cc04700b104de02f813683e7012c0f9407380ba01ca10ac061042901be02e806e868b01341a241f78096) (ReplayFast.packedGroup 6 0x2f962e285bf0899206e8138c308ac7158c40d482d8d421c6a40dc25d18c51e161af8e128ac709742b1873980a638122b1c25d06b237cc1af87350ac61c2412e8e128ac70974674455f8ac616fc2af452f812602140e0425d8e6a014c39c825d18820d9c3c28dc90a5e1c246674815884a1212297c73900a60974620804f19fa04641b38dc90e6a14bc2464755874a18323a0c7411a3e0534641474182a2052463c425d84ba206c1b387390e6a014c2468e0684bb206c1b183670e720f441ea83dd07b61cd4029804f084a1d54416825d1a1e1c24683811d1a91097639a8093010a014c028804f002e00240dd81c102b20584178881517ca17443068741066a341c6c98ddd04ba34ba40ac5cf0c1a15dc2b88814905b1d5440d873900a6013c41681191a2120b639c881f80a6337a3a0c5730e8220b440f8519190a17f25f2c053002e002424783371bd51d5640d852f86c60d9c39c83d507b61cd4029875b0e8a17f438987190dba1bb429787551c0e37b4194848e8a5f1d6429787570b0a2f92297c5d50a2e152c297873384061cca5f2c05300a217bc2b288298a2a14aa082c287047a041240dc0530e72316a408c57b00fa0ec239cc73507b62044416835b0bfa1c6c36b835506ba31943c68c550e121ce45ff481186ba0d6c39a8c65091e0d6c1ae8c6506aa315420a880717861832403c017001215cc2b883348ec317a43b048059d8e17f23e4c093002638e409f4787896a18323c0c77917e62f940a58bf08ef31de45f4814d181d1de60a8814917cd1ce681a811709fd1cd63bc90310e721cd43c0847f012602140e08013001203cc3c38c210f1a045c5ff478181261de4042873503821ce40298051009e40ec2f08787184240943c680ff0f921e042b085630b8e184c158478d809e30323c3c053009e0d74688811d1aa51e0604980850382014c3c088050f0e1e3481483431aa5201604980850382015c61081a1204a206c02988108f03014c3c08805100e209602b88118686316a3a0c57310511cd681887390ef2173404980850ea207043e683d50e8a1cd475a84868e6b11fc3a08013001203cc7cc8013001203cc3968735033e33123bcc7790e7240d43e687d984ce169a3eac5710a711f4613382fc8f9b1d4481a83d50ae61d123cbcbf906aa2fda3c2c35d06c636fa3bcc7790efb179c15986028ef340c439c804f0026002480a877d06ba30343cb8779202e11fc079901d0f091e5e027877d06ba30341aa8c5500a230c42ff8017001200543cb901103d20cdc613841904022ffc61f811705ea30823cbc77d00a20d74618801300121f543cb83d507b61f640f883430fa211fc079901d0f991f660278c0d00a230c441287d9102215cc14385a705de312a3bec05318b6014c028804f00ae36643be8d10a077014c704903986ba319a81bc5790c19354606f840a9a1f014c027835d1a1e04746a850358ea20f6c3ac47b784e240d23cbc79703e21eda81ac5171f26177474e47d58faa07c440d47398e7240c2819c5e50c0140c62f0860099df045c6014cb9997204740918ca2997332e408c8ceea05f004c00480f2a05b047468a502b882e1832814c78b03421e02813c201187d1f263ea81a10f911b3e3678e6ca04b205c0d088048ec3014c02885850ac51ce680a804f0ec20acc39c902508fe405c68a50258ef21ccc00980090f0a03cc06f8ce8a043404419b501d81be2ffa3bec2b30efa1ccc0098009023a046480b828708fe03cc66282f119ad1ce680a87610566408c2f080510012005439c901d03d240446cd81f10ead1d862e68761204240948118751033e1cb40298051002e002480e8c631b36381410283591b6e37cc110860d0986131419950258e82408e02b8c62a043024c04281c11ab11d863c082cf0ef11cd63b08734a03f12e4306501d80a2318c6cd82031af5406e02b8c14a0331d5c1a1874aa02f1ccc3c380ff0ef940562f086029acf08141018d66a027080c631501180a60144807c51d0ac135b60298c41040635b2806c77f1edd1b3e35c86ce9d8b15cc75a467d81e603b4331c4c308351986728834c8c730f341a644a58136022c0e042318bda185a002c4a51d29000e0eb81f880030b1c00181370002001411840038cc6198433e86390426000c037423184623b12083c1770186041a7e8c3130b9507de11c81f69d13010419a4db9896e0df42714da9859e28926c4c16b183634fe0638e9499f30f24189838299eb136c644c47d0a1525860d687da8f4b1bbc362476d8eda1e9442180df12c11e9606d80e111691db6433890b01ba295239ac72d0e8e038439a47618f4a1d8406f876c8f4b037406d87a4990b1c4c36e852a98d71614621c5e90c29209e1f685f30b95208e2f386008ff70c7420586b30d6e1b8434485310fef16c414147e9863a1f7628c852a8fb712fc28747c78bda0b7c30c479d863614aa3c9c7930dc214b42d485b10bf23a2414147938d0a1c6414185ad0bf11e460c18fac8f1f078414186850d0e1b8435a852d0b5e101a3bfc469063a3e02395c6ab0dc50cee28c833b0ad10dde2bf851b0ad10dce2bd807d045507be047801b03f23f6c7e781ef0fba1e4c0f6882683df3f6c7e781ef0f1e024404787910b1e15fc6ed41ef9fb63f3c048808f00d601a40f78da31b9e163c41185671bb507be0478fdb1f9e))) (q (ReplayFast.packedGroup 6 0x45c0738751103e01143a283d70eb2201c306404581de00b408b80e70ea2207c059817300260d742b1838b012e00bc60e402d80260d7427b8045005a30842b18093010a005c00481bb015e0ccc19a8415206d02be2b184c5012f18341d28bec805b0114009835d0ac613dc0f9809717da02bc1d281b50059025e27b801306ba158c00b8009066a2fb405781b50af200b2022c01306ba13dc077825d01b200bc1ce8097008a3fc4610850701fa0d7462e9039071e10a440440fd80da15ec7234045882a158c00b800903e614bc17a860d0f9a01142bd8334808b02a41ae8051008a14dc6188c5d187e309c1c780fc83e70d746104097812e13dc00986970739025e04b8017073e0e0a07ec1c50466080403987070c6e03f40f9439d8ac60d74607801700da191c004839d0665191e607801700120ccc04980850c8e391c26281bb1841191e00b80090666303c1d6462f892213c20d1c15100e302940d1402b80260d7427b80ef017e18bc20a83a1005601643658735102900ae00b800906660e2c01586510c6a01c464d462f80260d74316c3591be518ae36b85008c5303643bc81670e5913de629801284bb0974624439d873a1832266cff10e950e8600b8009074613da12ec01306ba3752080c4290e9501660be84290205004e0298dcb002635dc687401381de343c02c8012815f024c0428009037601fc284875480b3016432481190e4e0404178852f0a0e04640298051008a36647028db51c1208cc0578eb902fa3c62080c64900a601446cc8e051b6a378411980af040a352a02cc053020201642b18bd48203014c08081a59bda0d8c7024101802e00242bd8579066901660298c7905ea00b66fe852e8027004c0298d528027014c02783a1002600b40b98d10805b343c0778123015600ac0298051009e00b46cb8d0d1b6602fc75c8205046618a402c864f09e61b2c40e8e010e521332016cd0f01de048c055805300a2039c0d286690c5a00b475c8d98805b014c6da40138742343c05580ef0056014c06c8051009e18ac00980e7005a2f3c6c38cfd19b605cc02c84bf18363b246b6402d8026039c68783a101de048c05580450c9205cc01682ef034a19a43298e990df1039e279825c805b18ac687869b01de192405f83a1024602ac01580d900a61ccc20084c301ce05bc323864d043e193c3178101005a35d2399c0ef1a1e004c1b1862b01b2014c00b80091bda3e64199469b80a601446cc464980a6013c68840138c560e8468780ef00a601440278dc71b2e343405f801305d60bbc64186928027014c3248d33012a0214136857500a62f6404980130c1a12e474a464980a601446cb812301b204cc0b3821f0e6518ae1d08d0f01de048c39644cd82e602fc09180ab00560114314862b0c5e193c31e86490cd61b2c07381a5084a100427984cd0e6a12121d0c0ef0126014c009814702920e8409e8d32874303bc0a38d0f06c61a6c0a880530742325a27bc41506650e8668784f7010a002403f857b0126004c09f84b700a60e845ea860c89ef0214004807f0af6024c009813f096e13dc1d3469b8292051c029808500122f1c3a08d2f0d3601fa66dcd0f01de048c0298dc70ea2097627c825c80e305440528070903f005c00484bb103d30b625e8f14983b05447864c198a721714210481d884e1174231873510391c0626083ed084103be07787011855305e60b8c1d06aa3062615c0531b7e316a604c35518112fe67dc85948e7330b46158355185d016608e8ebb00b11c065fc83630e021ce25fcc70101de014c6f6482d8ae2205e28e85388f171c642fe470186ba0d640778df28d2f105427b40ef81de004c00487010d2e33a234dc3a30ea91a5e34b835d17fd1a5e0298cdf0f1603ba32cc82d06d113de2b1860c89eb196434b84d0885b175c2fd40ef89ea10b4029869b01de205c62984f6902f024c0428161037503be0098009097e12ec07744f5885a2fe4629805309923ed40278c5718b2301c27a84270a16205a5fcc7851aed1a6e029869b17f233741b38cda97f30d7c1ae8ce48d37014c34d8bf89a930d9c6e34c538f0a314a5eacbd906c62f5227bcc7909923ed4029804f1832316427b8c07084e205a216cd491bba10b43c24ddd885a35246bbc05318f11cce3998d769a9705ec7744d49885a014c630cc5b18a731941ad8c62903f12f4199474d8aea1832383c233038a1c1c03983410c6e19c40fa4563802e00242e885cf066d10b6216881f0e9a158c63083550f16314a2b1c81f0ac610b43a685031a920d546a58c550832303a6a5c01300123cb40794d49885a318a3a6cd0f085b114c2b1881f00a6013c6a4836306b240bc23e84831c0634342838d4f023a1d6c3a585d70bee1c4435c842d07d2135c3a64d49903e40bc20c8df300a60d746f64c0f802e002419b857706652fde6a4835d1a951e2e20c902e8e133aec01645638ac6207c6078bf70f161cd43848dbf98aa0d546314bf7981e2fdc3c2c35d0f092fde5fb8c649a3f0d746f84ccf999e3162607cc0f1a1f014c62d4ccf9bd60d8c7004bf78ac61cd45fb4c83850e377a63cce0506ce381a607c5630f15207e40f8bff06ba33a23c5c75100ae1e2a5fbc75108f620725f8c61f0e211a6e5fe835b17f5158e279856284171a1433b820a868b1a6c1a24be98bfa1d6a5f3c51d0a75) (q (ReplayFast.packedGroup 6 0x4192715c37507d238ac73a8496a0d30f3c30b4ff98b9e3fe2833c329060a0e0a832c4cb1d323882831c1b105f54186290851d0cc1417e1ef841aa0bb15842ae905b879a0d2a24ec133093941662bb8e38a0af0c141c350558d7a1b0a829c5731e01414612185a0a09f17c429285caa09b0f5427e504b9c6a17da824c5ef0b95411e021803f084141162b8859e9eb715d47ad45a58b3e039c2d24fc19f821f72821c31d20831fa47fecffd0dc52e561f08b94a07f037c203503d80860cda81dc31f1f0140e625e850aa06b04342284fa99f521b8a817c5c10c3140a63668710a04f145c2ea8e36a04b09c42ee861e9edb150429d832d1ed9408628a81dd0a7540762438600a03302640dc5017859e242a808c5e10c293f9e2ea85f89fa30c447e84fcb8b8212aa7dbc3330a7d3ed601d807e9f531ad42054f9994ba0b4c4b44f958bda18627c3c1e111d93dbe18f8e609ecf0c2c1e283829eaf3d5c16982cb0ecd3d5e3b182cd0f351dbe169876e9e6f03847b54f3588c617da793c5eb0b9535d60cf819911a935b66ba8d6c9207240c4a34f1988ea11ec46a4f0d87b61402774c09b02193aee1658b089d730b3c578c2cb15e13ad60da82349d331b047b74ddd88d637742fe4e8f943a0b245184e7785962c52579c2cb15e539c61678e2f85962b9a714ca1b059228ba701c13302d5380613882829bfb0fdc0124df181be3a3a5a6c2cf169937ae2ec85f89bbf008400880f29bbb131438986af1ecd371e16689068027146c2ea80129b7f1ad43714db58712362618983050a71076e0ed81cd0a7518de2ea863706ed361e0c380cd027d35de2d984069aeb0b4c167894e9adb244c1688a3a9a970b4c4b34d3385a6260a697c2d313011aae35586f29a1f1c4c2fe482b8a3a20aa67ec6f119cb1bf42ca4cdd87b6165266dc5190d3520ae2f1855a8f071e0c4154c8587f2172a641c3e31e9a39dc2024c7987f204247bd4c6181c2037c41b4c5385a6251a615c01103d11896312840a968f0b2450f409585962d1a00ac015012a085a60ec265045d2b8e60e82cb059e2b8a60eca17059228aa607c09903812fc62808be99cca17f25ecc3430a8d1e3618e8e628eb31e343ac4bd583ce14fa5e7c1e1198d2f1e0bf809e967b0b4c499494b9d4e08ba49cc7130bed1d863c287609207066c44a482b921e0b4451b4827834220c2410c2bb05f1207e1658b20903b28941668910902b02240438217003e04f2409c5e10c3120461658834901b201c404c2d3059624ca403ca1d059a24223e6c7bd0f930b2c169892c8f7b240c1668a168f1b0b4c49c4785859e0b4c16589288f070b3c169894a8ef3287c166890a8ec31d5c3adc2d1059223f23acca23059a243a3abc8ff059a284a11ac4bf1b11000611a80008a9b10f42a64755814a3cda16dc23b05b51d462e888268e9706147d44747848a3f2a3a2c3e11ce1084e11d82128e6b131440847338302043a37cc0cd1e691bd605186f4800b062c0024397831638a202ec39700ba19a21ccc3cf049a027a02ec7330df2018c02e85790aea0e6441047338aea20aa394c3d909f91bde16782cb0fc10e5e334839705961ff22ccc61b05f615f42cc43978af20e5a355c7150bf10e5e16586f900c6017403087290ade1bdc35583968e5b06d43ed47298a321fd2393c6030c0215742ad824f052a0f2c21c8eed0a7a1c1e0e581f88df315e437c857b10191be62bd88131ea2146437986a70d361e0a365c0df1fcd1a6e0f0852c87333d4437b86ab06360e62334c7bd0cd21bcc35385790af61ecc3d086978a321e72334cf510af21eca329c57d0c9f0b7c118439787ae0e5a326c24303fd192600f800d03d1191e0e581fc8c6f3d5c2fd462b8b8e1582314c59b1f7217f22b1c2f11f6d07de0e481f68a5f13947c344f785960b2442d44cd807e03d2215cf9505920b3449f43a1897610720d2c35d03490e7e630878518f1001606a8004873b0fbc255425d8a4a00920f9ca8702030b2c59e40fd9e4e0ba2077c0cd1d35039e2ba826c815f02ec0dc81c104da025e25f874c81270314149810c810b116c23084671719014e2ea8517190a17e2009cbf10bf10026004878d00260024027802b86ba3452004c01300560d641ae80091be501162608420805b056c03f402b801230aa00bc5770b9e38ba004c02d01de002408c8c62801313dc00980450012120c23f81010e69002612e84f7008a17fc015802d062e114c0098053009e005c00483370e8e404480c84810ea21cd4264845107be1014028c6af0da21402022c31709ee114c00b80090eb6011419b848b091e1d1c0498050808b1d6c015802d09ee114c022875117d218ac38d402b810a03bc08b84f708a600ac5f4871b0dae13cc247840d091a00b4029804f09fa13242f584508057021427980ef022e064c2b184f704ba004c029804f002e00242ff8735099210a43a5847f08a20ccc60783f50f9218341d0802b0c510216077811709ee0974009801700121d4404285ff0902120c8109018810b03bc08b8751002e00243ad8045066e0214049c5d30baa40443ab408589ee03bc08b875b008a122c3a3831708a601462fd87130d5e014c02785eb09b611441ef8404808b00b427b8453002603bc06c805300a23fc426690190856157c2be85f70e32188c3b085950eb100b62b180ef005a) (ReplayFast.packedGroup 6 0x2bca8c0c6dd0a6545fe28684bb097e03c28bec5e90b1a185a8bdc0410665355e0a4838d1aad45e6270850ea2ef06dc8b74f618b0e3d828bac37d095145ce8b786170c320be417b9171848e3f1a8b7c2e305c2027a8b6c2e10c2e091c75e516b836e0bea8b4c4d70a1d459e6698c470232340a8b2c22f045a097c10b4c1d80ea30721d7c06500d60eba8b1c06700d612ba8b0c109089a43bc225515f82120ab2898cdad2261457628f83270a7100060538000a11342242a0475388ea11ec3a945558aaa172a60dc1b51835456e2f88560a2b30fbc1f98e94a2af14840f2853a83b7076c10b4c0f8112303a8aac17f1d29454e0b7816b018e3eba8a8c2791d29302e2908c0a862b0fdc18a50b18be642c28a7cd7d18ca080c6ce514d94a63b54535514b845a08bc1308216a2930b2c6614cef88ea264a65cccb9182a33bc5fa51418316059a642c5ef1909302e2b88c0aa20b01ac8a04ae585962b92851c5c1214504ee09d9104a28f061c0875145808614e28a1c1891d29450618280249f6f123c6eb4cc388ea11bc5854cab870e147c182853e9817003c0118fb6965729d41658b2a97fb302c6618bfd023a32aa081c0bf020533c6133822e9817307c605812319e1307e08b8119183d37ee1df8dfaa27f0f34228513d807a422289dc26704520bec6fec24b042d013e027818d01a237f408a513987da123234ac3d506320e6a16dc24f03f503060608f130d2a0b6a877c3cb069936ce2e7901e9b630b3c50e4c3d987a36c41ac8db2972b12e41fe813b172a394685384ae972b12e488884ab070604ec7284b89a1de2e545c45137827212aa6b3c5711851357e2f88dad0b9530a610f85a6984730a46118d671abd41ae23a906aa26b294c1658b0aa26703442e551318be632126d6c2771b5944be14985ca986f0fd48884c29985230da6d6c279004936466d68c4b040a3642896cc0d0852316a895c25103f544a66d38de7058e34e2893c1a1224b0f5428050898666147c29d507f8406311a5c6d08920fe11dc5c64dc99ba237241ae8c46a24704ec2574c29840e080461451219c7e179c15a511f8be60fe413c85caa23b447416482cf130d44764d3898893870b3c4e14b5196a20b3c84150af8b920aa2842c46b15312d468428b5108d22d72842c46f2109360e23490ae986f360c6b38c36a23709ec38f4af3808203ca51dca3b059e0b245134a3b95e628ea7fbc07d1fed3dee0858f7aa233179c88a5117897e3c02065c0c90196172a88ac2790551444e0c5816a9e77131479d5111897212a2139c27304e22a7a887c2c914494436063816aa2170b2c5814bb993e207c45dc510980ea05aa883c1ad013e01d411a510587fa12aa881c2cb1691440651282c9147143fe16589ba934f0b2c4d350fd83e227ea87dc3d51495392e25f860c9a0f0fec1c14b81970211c4683437b86f6391a6b9c3ad06f7070c1bd8e4a9adf11ec42f4d0988de11ec4574b819702119445e4d0788ae2322602cd09180a0d74683456f84220dbc2b74d659aca35cc2b38d6ea1f30c0c1a750f78a3215a287ac3e113c143ce07f8d02a1e30ad43014ee9801603cc7744bd98afe2f623fdc0df0ff53d8e25f8f630c2943be1f183e917012e5e46a8467172d43b622f84791185396e8598e5aa1d709ac17e50e98bde172c12ec52304b9417e18b905e8f171e2c2965007a00e1c427a9c45f1ea51a662c2859e8c671a64319478b8dc21e2a873c4ed0c2938d671a85fca1cb17dc71ace351fd9438e831809e8e4b1c9436d50e19026433427850df863a3ffa86ec2b52029436e0998168a01b11a480650d98d421b8a353c6a70da5435e23f8f76a1ab11547b750d3898a414a868c5170ce515ae28c856aa01b0f6c8064ce583e2366a3bfc77f19c9433e28d85dd0afe15260f88548a19b39ec1e788128f4b1e942b450cb80460ffa864c4091b7e1f721cac3750729431e18f9040a18b0f5c1ca50c384a2000a7a9c5d71ea51c9e28e8726a18315f426490108d57175435583768d8b1b0c36287150dde17e42d4856aa17f027412690baa17b096431450bb9e7213c430d46cf8d9e13f285cc3db00ae317a85bc5e90c2d42d61fb8f26a0ab415471050b3878e0e12858c3f70b95230622b8471118142be22e8477115d42b63018e3f0bca121a855c487206139b61f484cb1cd9126e1ba8e2d093616bc26485690afa4042854c37506ed1bee36686faa14f0f1c1c150a58632398a851c3f520b942862ec8a0aa13f15f430a509d81be1dc284dc25103f142662b88be6a12f4244202509387c60dd4234831907aa424a84ac17500e1424e202839521231aa4359508f9eba0e52846c3e31c59422e007802306653e8e2e7851d1f454226238907e9f7b3ef42fc508784e21764144508588ea2d3a841d08114fe11a452e508188ea11bc529507f91ba11a445e4085a0fe11a423a88bd010a2e0283fd08108de41fa840cb7f08c62e32318c23d050e04640568630a0ff115c5ce4e999dae132c74c507d870a41ee1e383c92021280e2ec85d7140541e623b845d10c141de1eb8bf8a0eb123420d5073a0e621942338a60a0e711e422f8860a0e30f3c721506f87da3c9a836c083011a0704386506b88f6118c4604f2b811613c2774c0671e55396e72d83851dd21142450c8c706ea2282832c16902da02dc0e04e7586ea)))) (q (q (ReplayFast.packedGroup 6 0x169a593cb5705922c9a91ac021002203b2919c0dd01be24224b3c96701ba037c488496792ce036c52d495fa462257c06d8a50a463037406f89069307260c06d8a92a2cf06ec05d82f69947340466881191889061e0c58e94824f459c0c38ca3024e300a0c3c12102362fd20a2c1870289423e1ba908f0cdd48be22c8f6ea0eb130c83a4ff78af63fda7e4c2531f9144be0788cb88ab302c42ac464183ae07ea2acc2370c811106087810d086e1104897455587120e0c25b84aa8aa315442ac85ca8a9f153c2aa522d848e3d8404f826d079e1f1a915c18b0c3148a625d842086a70f341a9522784a20f342c75133819e44ca912c18f021d02be0c180ae86230f1c1884d1f80ea05ba62fcf610b45314662f8d1f18a1317e1aa835918bd2e365c6922388de11ec23a88b2971711cc23c8b8a887b10f421a85ca9943048409381291941042e085844b8be6112a89bc4b9226d13de27b8879059e2162910c6090b9a1744287848ea30b0f348c2855700460d4a78fc4df1e3d487e1678994a43b010c19c521b807203d290cc04101e9485e4cb82cb136948565ef921506c62f0a90ad21523de2f5e5eb803d0e4548562ba86090b9e17441308bd7066248541d6822d060a0cdc0078216a42b18242e785d10662010c1d68305066d258e6b88d8d04063122422c84512c6037c486482fa42a20ba740c3e31d02125a90ad2150342066c47652159382066447a482f90aa21440cf882e999b33345ff82051991034e069813ca4270d741aa8c54a4230fb48244ff58aea3fd2907c08f01060194034826d045534861ec850099670f8422c840698f715dc9074c6f87c6037420347658f5e1d943d187bf06ea01ac032806718de32cc690815118f51c2e03280670e1532ce035806500ce31bc659520f89820ca41d747f18fe21f941ba87fe9e2301940348f10a41b12e4774c0190e923ba2905c4c90f8d1e961ba87a5092d38e62bd8e38a41307e42ae52078b86171c2ad520583d2089a636cfcf200207ba3bac77505a61f0a3a0c74118d918ae2e1862a8b4b023c04185a4a407106419b4f6d8aee3db2105c20b05054806011802104f547fe2bb8538a3fb15d4780424189863fe200ac22d045e00541204f4780420fec7a391bd095147ee47f869b11d9412e82587dc86fb0df426a84a8a3f315e47bf4bd58af20cbc5ea51f7845a47d605c807ea3e7139472b51ef978647cc5ef4bdb86ba0d8c5ed483390ae21c4070883297b747bc5ed51f386ba2f6a89fd13f0c2947c602181e900460cda871d18d21c53a7674e852aa3df2f5c021872283eb08cc0fa51ed89da3c7a391c5cf0ba21c8a4b4c96901be244a8f5d1710b3d22be430883d01c222ba8f4c5f10561479e3e391710c9d15262ee85488b4346c432685a09b1336241c151e59b1a34141438dbc9f7b146c2bf8fbca12315fc8488376a3c701d411751e184aa33f2251c5d11e510c4618884a30711477e7c089389e07003c78151dd8af208ba8edc5790a750eae73d83ab202147661eb859aa3af21941658882a26344c401251d58b0a41128b8c3cf22e1473e2f584ef0c31466e0f8919a9b0b173c2bc8720903735a440d8c269ad3361410282031ad136166b182071b09346e0238049009a301a0d3c4f9034d1e1e2e8878698eb175c2658e668e4b0f8c28c831f0a560dd439247a98fd211bc82546819fe212ec23e86718082106a337c3e90f5119b68e78d1b18e9078e33786710cda1a040f151d38aee15028e8c4c30841473e0a88c74a15f17048574d1d8b1e0f3c30c4cb1849a085a640d16f0c3131fe241860098ef31dc0a68149190131de63b81511a3931b663f8c6c995f32bc0a58cba98ff32f40a58cb098eb31fc0a48c749a37053468d4fb99f72166a14ec1ff03f60a740eb51cd803a0cd28e5c0cb01d947267278f42a38f12ec79651c599d20d7466f51c399da10a466f51c1892204fa8dfc35f1a2118f611e863ca237003488d51bd831604f28ddc18f0225446e010833492ef008c010911a929315e429c424992ee21140d0894883a7074c12481f8a37306040b45147819a451a1e2c3c506160d4a447c88f0342067c41e488f911e066c4a043bb87860eec27e428d8092012c14651b78aea08a28dac4b309ae12aa8d9c0c5022146c612881fe831b063408951af84aa166a297c4b50a5d46b62f2847f0c0146ae06e840aa353148c1a38560a34f0f5c18d8595041214aa8c9cfc121ee42461c685948cb319642fb43b987f2113205ac0b5077219fa67ec5190dc21bbc8c9852c8ad333f42b44c3789ca30da375c4550dd6424473051a58a8a372a8d1c17f027946860eb81fca33f01a40328226873b12d41ce477f87b61dfa34ec6af0d3936ee16f82ba9b17362c1438dba87d702fc1f5842ea33b1c6c745519b84ea0a228ccc4751d8e3a2a8cbc46b1d853ee67dc85f8a32b046408b8c20a32715ac0ee8211045146461c285730385463e27d8216a30b155c8954103822e040a8abc5e5230937ee2648dfa9e7701f479d4f758aee3dd23adc2cf0eb51d2e05b874a827712e409d4cf58af2455a393c4bb19e9041602581048cab012432a470981561c221d5c5e30e4d0ea61d5860b0751040e0b98102a31b099412f809ea2d312cc8b4518b8a460d2a8c4c5e10c2a094c40951878686316602b8c58a30b120430051839cbe) (q (ReplayFast.packedGroup 6 0x15d425142d785ae1aea2a5c5df0686145c0f8854a8f77463c113474583620bf2325c5dd233512660a387588863161432743eb9d8e10b2135c7c7057504ce0e68cb08257178c415900f17ce094438340e59aae398201bc3e10bae11ac2fd91970e261c4438d86af0d721b5c6598e61085e0fac27e803702e6045c07280b30c963be2068c0d102562a3a068c0d114f60f6c4359023133104ae3ec8ed081a309ac2188a0d0f0604cc548886b04d604ac1598e850c0a141c24180d1225d10c60998a910862455c5324431884a03444cc826b121e04cc548812b099221ac3a280ff14b2120c73c426b82662a442e684bf0c1a26641358a8f0f7628dc12c812b09b6299426b8a7107d210c426485790af62a0c52483d70636166c37e86a30d820e6c24c806d1c051eee09584df09c21eec3df8133152217848b684d7220d208e07f8c0c8d7709d473e40d18256063c08780cf01a204cc548812b031e316452c8a650b9a1aec2d485d30bb6172c544851d15060c746ab878c8d771d64095818f0d76208c0898133152204ac0c78c5914b229947d1886b021e2a2422d80211e36461c4cc4823897e04ac283925d1dca03140b446bb94ca04cc548812b031e316452c83e101f217342648a831046114c92c842f0bce1aec2e5831d0dba20a2411c12b031e044c099882315213166241810f018a03441d0414fa00e17da099c7590256132426b8a7109b629941f485d70bf21c4c36084990266053c52c84bb09be13843dd87bf1da246340da82fb02d601d48b7414f9c16292409584d714e2136c53283e90bae132422c85fb0e261abc3608e7f245e1264541814f0b9e243c25f8c590c19382e09584db14ca175c71885d10b9e296454184590bf61c4c357878c9b7315ec2514ce79f7617e2670c4bf1ce5332e06c90da9953015c1b64c598c16181c7208579149240ec5414bf9a46a0cd2511d1af05f9151e28b8548886306d4768412b84d62a3c7058453025612ec25f84bd0966142452c890f149229c443580dd1cfe1abc3898e1f07ae29c44878a5910d603c406e8ce719c2330424a8199196a28dc6c387c71952283407f8a651e2e06240a0412b8a8e382c0958a9109022994808857d090629642298a2324aa10c45448a49214a0c64359869f1c35288e28785471c1604ac548848314b221ac8c4881304d62a3c3dd87bf22ee1d1c4b08a37121e03c406e8c591995151e705812b1522120c52c848114ca40442be8813231209ac54787bb0f7e0f5c2878a4917f210c62e692551512176c1a18ef71506145c18e85471f1e14aa095ce0b08a609ac5478a230a1e04ac5328f170e2e1c9c1298a5907ae29246dc925508622a2435a919c9b731eec3df8bf9a2ee25843c14431879236e45388ed5062e0c741d38577150504ae7058a230a1e21ac2eb8425032617d4229826b151e122c1eb85f714921c4c388871b0dba1ae432d8bf90f8e283407f812b025e03641ae836308620f7c2d780450a560ca45414bf98af6128c3c14a23944628343e38ed0944709ac5478e0b08a6288c2be8bf91c49288e70584530c361c5c6218a891d161c44345886b14ca0b5473e82751445382e705850a9edf119c8794e1f8976296425984bd20fa0e14548925507922a2438b8e8b08b22992135c26b1da1382e25f875884d71d64135872c9ae70c7c7b78d579b7e14aa62cc25913312306172823084d715d42cf826b1182114c62c8a910992135c26d858514e2299454483e91c161c4435c8e8684d70f3c62c8a91099212ec25f84bd0966140c2828a59121e292453883e304d6299422c8e0b0e261abc3608e611966387c6ab849884d715d43dd87bf09ba169c1358782918315d43dd87bf1182144a62cd1570aea1a645328c59090629641f0845309922a2474386bb0d5e42945248d73208a1e345414d738a0615d43dd87bf0b4e135c2708f61017235ca2a3c5170a8d0dee03b837aa26f07c46cc4c599df62a2453283431f0a2664435846518b1382e26d842d14c9078e070840a814f08040e280a70062078a6c1ce0b0959139e27391369a13149410b4b7f88c63422460d1eb0b4d22ce6c188c1116611945bf526d8982106a935c4190065480e0209202a0931474824526981760702933d2011de1499602084191cbe03ca4ecc4831c7d0c264ec861881270fb47bb841b00820cd401083090606111c226818f021a024c3a8526384ea19ca36cc6ff0db21522930c45f0859497e0f485751dc5497621d9146a4b70b2c4dc5103a2062a4a2cec59d0c19496621d91baa4af45bc8e78f60a4ab17a426f8c258b1618524ecc2f905ee45c430b49cb827a050c0c584a8916f22dc4ec89ca806701046ef8336805300a401880331849494e778834aa033022480c5251803e008c8458f6d066d276618c89d8916f0c744ec4845908a22dc06e80e110d122de45b80db14ad493e1d884b707120ea2926c5e90c313ace75986189d2f011c10282331d2d06fe041808d037d432618f90c8a49715d43c3417f818e05fc09f5249807201fa923cef1069d49162db8e408323064474947f787b21652296c6dd0d061fdc2964da18982414a6c0cda11b02080c6345013a026366a3ecc5750fb1490e18f852a86570cac02252419b7a368c1638d2ca47f16ac203523d80ae312291dc57b045d48e625d8512a46f0b7c78b4b578aea) (ReplayFast.packedGroup 6 0x4052939c97704f63cc2612c4e10c3118ee2f584ed184905b631d816ca0e3186483886169b770bec6dd82fca4e3450c8e78e94a273450c17d4423884244e4211526f85c2441a92cc2bb1d6d0bb6176859aa4af25dc19a5251817209b286cd20124a515962e285c90ac9258604c896099832fa46604009801243621ccc00907312f1e0048bc6a1ab002486a50bf801242fa4c1c009130542c600490b08d8f00243634fcd80123f3252cc00914b10c260048308a48f0024928425d80120972874c00921d133060048cc0a45b00249164fc980123f2262fc00918bd438e00490e29abf00246af4f6980123da28f3c00923cd32060048c80a31b00248c6516f801245ba7b0c0091ec145c60049170a20b00248824dad801236b2883c009220d43ae00490ea9edb00247b6479180121e427e3c0091f8d3eb60048fac8e8f00243a34eeb80123baa7a5c0091e9506b600481ac9c930024724409f8012027a012c0090049388e0048e22a42315d434c51c38de21ba21f5c4cb07d5341e26b91b51a0e12b2712c4e51c49430626b872c9ec700242f68f6281cb0c7c072503ba38632b2712c3f510260b8c3e385e1027630dc0868e2492c3002404d89609ffb0c5c39a4f8189664842687c57b1e0128de18f8f810da21bf439490c10fed16a618f8a370b5216ac7fe852a927340ec49c447388e6343a3dbc1e10f6d0dee0048fef0ae6138477585a306f63d82125c2171962092c30b449d80fa3cec0b6836f093949162408f24a47f15ec03e822ca3c3188c8f08596a2e73a9c115474580120c241719173231a1d12377c375063e0f8c81884531daa1acc35686ef0d7e43dc86084968e4b0b2c068433b86ea0c7c392909f0675489e2648c42a19700242f48c4324aa186412989609bdf007c8654d0fa076343a698cdf71bde12546985213896a120c908c4d70a15481e26b86148c7745540b74213852a074a0e3c32324d901be01881c700de18ec10940af85e602ba83bd0770bed47b6062810ea26744cc0874fe59fca38026cac3591b292f6628d8bd8a3d712cc7fc51df8e521fdc84fc4c9213d31d622f8c749a9f0d646a74f7d896a3df269ecc7f090617041d04d3b9a7630841018d3ca39b15e425151b78baa15fc67351a988be0faa8d2c07d24753f662bc91169b17145c7ec4d039b16340a217c3e9085d467620c8af2a33712ec28551978afe1652884c1b12211461e0d2862d98c618b470250c38b8e170c2e485612186481a8bbc24b1c3d06960d2921318b545b61ea83db1605452e92c818d102530662bb83290982306289dc1f118610f4e2c083d30b29108e2618422a26307f40e5c521039614ea897c2e7239d330692b916f1e71321e643814d02963302643cc710292321a896cd4d1a62052466c4bc780ce2f1a879cd5919363d0467450db810a2f82740c3751d0143667118420a16342c489850d58b9642fe1fe83fb0049260e2e28982a147116423589e29f6300bc0a68fb0899b133490c853ea0fb1abc91f506187463d127dec5d51f7930fe01d81e892270b341658912842b106407841c9839208e410a4593987e164c631417da25a319a05ac17d01690e660348398a09f06240694ad195a20d0c55f4e45a44a0ac25f2cbe51c89401e0ba817d19e50126024804b19f521de6ed91a51b1921ce26b8c429093259c42480e110d921c6438900710ee1164439500788b611cc563487190e22ad42338abc9f9b185c8b886189f530c7c7d492428d3b170c2e3855c86d3115c731869d06d13eee28b879c9f4717b426b86189f1f0f241c14f8b85ca45f22b2d2530ac93d967b2847708e2294a7b2c86508d2217a06ac1430282361c06a802101360d342284f478316050279ec237077619fa78dc5eb060638741a64ef987b2166a768c183239d3b1e00591cc8a93146c2a444dd83063aca085c4dd02152fbe08f8bee848707ec7e68243044d3b16010801101e93a3608480d697cb43bc5f24e8b84c2168a742c9fb122a038454c495f92be22c407088629d070fb47c54969816e06e245ec8bd12d2037406d8a5c917b22f442580e110dd260e06b825c91cb260c4724e79998a46546794e73852611325afcb5f059e2a12297c3f509ca14bc2f58bf11e7a38967b384509c3f170c2de85c9231d207640e82cb05a624ea70ec4ed1f65386e2e385c30b9213ec4b28cb10ab90a862e385c30aba0a8430b49cb939612ba701ce031c17286416689049c070b4c165892e9bd30b2c5824d578ba23b12678c4cb07aa423a5b5c3db07ae2daa667c5d1242131661bf8f469523007c5484a8f8b8a2a3a544c099151100060bc800094cb16e45324c57897a49122abc557244d0df6259837c98a3099c8db4c4d8bde46a260fc57519e12fc625a8f6482ff05640bf4be98bd647b2340c3ed0d012e562ba913a970315d48a54a91801a2e52060c17901812a3e1fd90a295130b8485f411b8236307a541cb7f170129ee28f906094e309dc827430d86060c34210402d816e00b2363c03f1d05133e26786658d8e19921abca7118a20d7c1ad8357189d29c66678a7106ca0d8462b4a719bd20d9c6264a658b7e171c9234a5981d603a412e4a49849e07fa072c51708b2039251bc31f08d6477a506c47917d23a32176c2ed17e1266686c8e1c921f188c3fb486b8a2e43546df9242905311fc0498e908f7f))) (q (q (ReplayFast.packedGroup 6 0x2d6649c8f9f149522562ec85f70e361b5c38986f1112927062ec85f70e261bc41678f9f1329225616789c1133626540d08f9f1a42262a3c2c89519b6216a3adcb5919b628c23abc75b0f0a1d5a41bc47d188d1e1641b85f5057a1e141678f87059e48f47db41818bea122c0c089048f0b17642fb87130d5e1e1447f885b25ee28ac63791eb145d4bde2b891c6906f06f42fa82bd106e4bd616788271a8920de2fa82bd11da20dc6a14c6198c210aa6a1c1bd11fe28c442d819b203520de169923d106d223e0de85f5091a06044478d42a5e70b3c7dbc2d111cd2d1e16788268eb71d5c3ad84bf1ff11d6e2fa875704820af47db47578eb61d5c5a382cf0ead4bc62ec85f70e261b743f4842aa563217c49c885ca373263449c898a8f471a5c42e475b8eae1e8c3ad4f8785a220c23d1c7570bb21efc16785f70e261b7437887a28eaf26f42ec85f70e261b745198fed0eae0b4c7c349bd95d617642fb87130dba1bc428c8fed0fba077418b856f0bb214644de86c90d2e28a24dec697137939be7378f2691772ce449c8b00909321244b388baa1cb0f6c8cb504b8afe1fda6e0c3db16e5314e2778dc09467314c51941138222044c00f8099042d406680c8f4a9f3f439428c904b03ba0c5c2b74d7580ea027a5b3c1131f3e46cc8dc41819ede044c8d981812561251e51682d31281223e447896a91fb241447f883105ae23f2453c8a716ce39b45b64903928e35d44818b588a9b38742a652af9fc64b9a26cc4b309b1491e28e92ae8b5311ac2d4437b89ae0dea7d8c0a91f613c6e78d90f89c3716f470d4bd980362f620d3c0b3034d3db68ff8f6ca09f170c8274e1d8bd6387262cc4b718b12a460108a90a3ff147c8ff416182c2105c078523f845e3a5e769822c814f08cc05348298bca20a2056c0ad1d2d2f660079246834f05d40d345db8bb62f624bac1a11e191e8e28c87dd1fda1a5c3d4831703ba28f42b7d23f0ade3cea217ca030f4628fc09c90cb01fe2904264842e928f251c42181a112e9209e168882712114bbe6e28dcb06aa3752975d2eb25db0b441648834a5d720dc16688789bef11bc43e8467160d15962e08564939701ec02083b0878f37dc704835918cd03de4e58383013603dc1e352e9810a375a827c5c9209e46d2955ccb10abd0ce60208338a4ff0c7418d889e8827172c38f841322f5443693f86fca1db11d423d91d689bb135c8b484dd0c3113b679c84ed22dd36a60da84bf221a306a44dc89b059e21b25a9ca63059e2d4a24ec31709392bc66d48af1147136a61648da89d672254167886695d74aac57582cb14652e5e8768b96827349542f484d71a0e04e475952e789ae432a972c113031a060417c49a18bb22682971c4db1e2e0bc42884abfa5c629b255cc99308d6263255acab5157e2ae255ac46b08be2ad2971c4c90cdd4b860708cb2a5bf11ac22c8a60924b0b4c4924f5f9e2e3d7c38b52dd94120b4c48f529194fa11ac52d4ac18bae17645605017a522405c4a352db8b92170c001869ca2830b2c1678aec95b317642ea8ad8a1d72c942658b1a957f116455f50c38b7a430a81ad14109e12e2e5f48cc1010e06c48754ac38baa2b0a45acb8b1169139e57e8b1b0cde2c9209dc4e707ea04ec81a44d9835e1362644cb1908ce220a561c5d70bb22b0a269c4d319114b662bc92d89f6b3ed411452d9a34a08bc03c9088a5af02dc1154f5586ea3d5296ac57b1e5d413e26b904e9ee70aec7b952d3941e4b461658aa6a09f413c30c52cf92ee0cca5a8ced514e526262fa8b5091db262416988ec9d03037c74052b38b9e14d49595151a2a20ac28ffc32523fd45ae8c6916aa59b00ec01f816ea5971474807830320b94b262c3859ea58f063c158516187f24582118c2e50b1208c295ec32725794b1619491fe9e7f139479f52c3949603441ba8a729aef17ec38986af0d0635dc14152c1859626aa92dd25b1335428e0448f4493af428c4eb52bf8522313295ec51d065e4a7295dc4b309b3136428752b9a2c203b295bc2931e4530b62e78c2c938327041678992a0a307ec8959050a56b28b41648a1896172c1c22f8b0a95cb2b9451651618be6458246bc2490332067c46b52b3881a172a7dacfb504554ac66238cd30246350a957c51f17c94ab673780ca984b17b41738c24a5570b241678a1ea55311e422f88c4a54f39bc88f48b591aa11ac45a52a589661832951ceeb0b4d0f1e1ce83c71395139e1fa84e693970fbc25a89cb018e12ba950c5d107de172a94fc67100494a762e88e231abd275e4e9845f13ad4a6e172809e9d9f3b3c06852999a020474622518b8abe15741e5918a987f08a461f822a8ce319c420e529785962cb294ac7c7079e193a26ac4d50e594a4e2c6858b013d4a4616882d3146543a61fb90e8a51f03648e8528d8576375a945c5730b4d322625d8c889d0711f4741528980fa13140b5449d898a1272943c5e118fd4a161158e4f187d4a0e275881303120e721f5c45f07d50dee26f837aa50316148f9527f8dba3fb293ecd1d0c2d15ae36d86e70ad549ee711841ca4f3182c117444f8112113a93bc61b030603f26e1c18102253706276809e992306c40d582f1219a45f404f4c8f89863e0c20e83f302d90e4e1798fcc87230e441c9838f071a323a1c9cdc1072632421c8cc931b9a0e446e1527585e2) (ReplayFast.packedGroup 6 0x351408e8d04952b0f848634a4f9de2113233dc67b073d28ce1f190429463123c5c68dd6945710e47b38bf093fb396c010838693f320f44fc49ef892a31724e7cd5906ba354a46dce79024604746564797873e3c141b0436591b6303208bc89b06ca305c08b8796929b3214874802486cb04641b2894c93930d8c1ae8dae8f2f1e5c5fd494d99760d6465e4365824604746528359194d0d864a689c906ca0d8463149c998aa0d9c6f949c180420cda318c9bd18c637946db8ce91a2a18c46cd49bd937a0f541ed89ce937b27bc4d3c3d7139125d66a68c55023a342a4a6cdf51c260d8c6324947a32a303246dcd1506c6342a455cc0d050e30c21adc35b1b91229645588db07ae229244dcc0511363024603494580860cd2455c3d507b622aa447d06b111d25066288cb11eb524fe6ad8c65023a345a47ececb1f560bea461c041066d1ce6461873891db022404c81ba91930d2c1ab48c391860d8c1ae8d92918736546cb435598720d5461d489b86c60d64686489587963bb2449cdd518920d8c6e2488f911e11dc22e88c8911f23742328b9c86b7223c622835b1881223e1af8d4890ab3124428cdd506ba372a420cf851f8a40420c6c18d2376186241ec9d106ea27b241bc3d516f520be28c90de8f47091c2c7415582aa0e6a3bfc77f213e40321b4c3d706d11b6636c87f68f0b145c7d4436986320d0c1b4476b9ed236b43a8475b86f6143a231c47b08c6230a3abcc250bda12cc26b92071b060f241c18d07004204f23a1c5ed240d1cfe1f78181060a12ba12ecfa504ba357a33bc475224a3994713465b95322a7c55085a9152d18962d784088ab30f643fb8d210e52166c1dd823702ea3a8a295c4591271127606c849c889301a4032822c87a7013c224438d8af21e1a1b5c2cb15c10d167178a2e860315e46d942ed9e223bac8f1809e858f2bf458d8b2521d619ba15ec5c3196245dc30b425ba5be293c22f8a52841b1464295905f0c3d070e28c8e9c800f001c2ac418187de39441ce41399082117c41e412f88ea2192089c4f708f63b3c089812f059e0b244fd412f822627f41658a948227044c10692ea8227044c0e1820d025e04e42ec85f70e32188c2fa82bd25e6096416885970afa0b3c38b818082730834089812f0bb217dc388868b05a20b3c39388fc825f17d415e81bd25e62d1c80d41138386083409c85d90bee1c6c32d87110d1617d412d81130af217642fb87130d0617d415e88ed01e204bc1698a2b01ba015c5fa412f927e0e3447f4113857a23b40898057106e251c07f812d025e300c0a486f91821044e47f827100ae20dc4a080ff1cfa300c37c8113182230cc163892884b706f42ec85f70e221a2c38c86230dda1a7c2fa82bd11da433c6a1827105a60a343b5888f128a10941e9805719ba0f6c60a859b06da0dac0cb855906020d1212bc51d199d083609c820d0c4a095c2e7857904b642f472583db23ad096e2bc85cf0bb217dc38c86231c9621541ed82ec84af04e42e785791c9608343a1873f10a218940a385d90bee1c6c36b87190c46224c1ed859b0b2a095c12d85810a02399c0ba8ea08c4b08343ab889a841b1d6c106438d8bb2037c3128e01062e07742a0420d871a1e143d18757221e17d42ec85f70e361b5c38c8677057a20bc12c848f00ae083483f820e905f25d44c947a38f0a0e343ab85f514720af4518848f07b637423c2c2cf0f0a0e3409c85d90bee17d438c86ed134e433c3d185cf057a450428e85ef091e38e46e8882f19a6037c5a783d5169520be2e78ddf019645ec7d7853c8f4717d415e848900ae311a3c2c7571d711d6e09c842f8b9e15e4725438da39a04e216bc3290e69070e3ab8af082732bac0e1813925e1070e09c81c325da17642fb87130dba1e120e1c75b0272070c2ec85f70e261b743ee82d7059e0c5c74187190c461bb42fa82bd1f6e096486782d10b2e2434482857d188603fc8dd8d0485af17d415e923d11d9070e09c8757129904e609c89bd0eb617642fb87190dda0e3490f8259219e0b5c16787b5059e2a042bd807d1fee495497381c285af26f42ec85f70e32188c1c685970afa0b5c09c875b097e1c4c3608ffb059e2914540871721964b9c55f8b52871b04e43ab8b5e85af04e4759875b137a04e425f85f5057a375c23e8b671a0a03fc1678a62827317642fb8713137a1d6c3ab87190c461bb437882d7059e1e8c4178259217a433c2cb857d1f3e4ac438b85d90bee1c4c36e87dd097e1c4435c85f5057a4ad407f8139127210ba09cc4bf14ae28f409c8c4324aa0e341c291bb19fd20be2fb87130de22d6452d47a3937a0b3c2ec85f70e261b7444a882f0f4522562ec85f70e261bc47cf482f85ae17642fb87190dda1d5c3ad89bd0e261b74167882f219e1f7418b8e83097e1c4435c8697085f10bc523482f8bb217dc38986dd0de23e7c34b8a4a85af26f43ad8c6f05ae27042ec82cf23710b5e2ec85f70e261b743ee83170e221a2c1678e83131e0b5c4c347858f0a21423adc5f5057a225441785d90bee1c4c36e875b25da1e123adc8950eb617d415e81bd25e920be0de882f1a891d6e0de85f50bb217dc38986dd057a28cc476851923f61d6c0cd8d44912b1d5c2fa82bd137a3e1c91e88951f0f17642fb87130de231bc167889b1d6621947cf90bd07b22172637c2cf1099)) (q (ReplayFast.packedGroup 6 0x2a92145c15705a6160461c40b18bb2055c05882d300e208de4788a0f12a102c60ab85d90bf20b4c38c86ed016223bc4ac90cf12ae065e2bc8be68163055c2ec85f905a609c4388868b051a1c6c36b87190c461d8417585810eba0a2c23587f71df234843948559078608dc05881970cfd16062ec8a0e832b0b2c49b41578bb217e438c86230ec20bac0688c3b1336065458481571202242448683d90fee11ac733857d244d055e068876105d617642fc8c3b1336065458485f900e21d8417581950bea420c61e851d02ae0c5c29e41578e361b5c38986af0d46102c0a98157033a3c34521419d87ae0e6a0cac0d10e361b5c38c86230eee1dec473828b131611ac3fb8ef91a4216042c1819d032a19fa4cdc99b188315e42a0499b9876176454c83170bf201c438986af0b9e283c2bc846f254a266a61eca0f148d30ee03885d9131a28f4507c5790cb124964928a0e982f0b4c48c4c0790b20b34418491585a60b2c48a4ad591f60b344fd4a9991ce0b344c3499b947a3b5452041e3a54a078a4c7ca07141e27fc50580d1153228124aacb091df2291a3afca7d161229e233bc98b1336034482589968517305c4c9420785aa0a2a038c5f50ec201c462881d3131e02b61338c3280e302b46088071040e11d4169891c840f01c40568c11040e11d433b420780e202b44c78c1108ea081a280c3d90a01081e2ec85790cb2301a038c0710bfa1c6434f85790a820cbc58d81d3062e02b44c7875f040e0b4c4ad420787b60db43148207040a35823afc0ad00e2304433bc2d312a901c62bc87610a820c5c056898f18220bac038805515aa0f5c3af40718af2150418b80ad131e1d841758c3b00ab17f438d86d70e321a7c38986a30cee0f54826836d073605d402a805705a601c261dcc11015a15e460385d90cb2263a603c2d312f102b660880ad13fe23ec50386770336215a602c579141e1d7e1e08628815b30444c787610bea17640568c3b180a15e4603865987ae14067dc83c184aa3102056c98f0ec217d461d8c3d0bb217e438d86d70e32188c34f8c11131e15e43b082eb0a820c5c056891112021d8c3af8b9d19521562056c5790a820cbc58d81d3062e30f42ec85f90e361b5c38c869f131e311c52587a107b61a4432c850106da05d41e0819b00aa18a405682071ac1311e61e85d902ab15e42a083170bf21c4c351867707aa0552620c22903a6206a61ecc11100d30ee628826703a630ce15d8c22931f263c6198c39859623aa619c2d3131d305e16988f4931f30443b082eb0b9e33bc4c987770ef6239c4c2898b0bfa17641ea871b0dae44940ca819d182e266c628924b132231d44c783ed0bd6300a60bc5fd0e361b5c1ea86291e7a41da60ac64d12c70aec4b14c118b9e15e47c640f7a46a03da604c46f14b5301e23a8a7c980b11d45214a8b951629cc5338a0f0a360fa49318a24961f0f544ad41e39daa078c4c848f391e63b544784acf963649240448216957745948518216935726ac4d78aa588de3b522a9c553230d053e2eb814e952f38748c344438bda42bc22182b093bb17b404c82e724f90ffe00c801d07fd234e173929a915b021c795444791a60dd445643d387a6111a455c8ab189515ae2b58fec93b7393c79849d3966a2c5422a8b20939b26ac4d989b10b5226a24b5c6af0da115b62b68b2e827717ac61b84e5027524e66298c80858b1b0437882c521191b4636886fd23bd15b65848b3085db15d4176454795ba2b3c8ef8aae8927192c2a382d50afa3ce2072c6c101ca2734931896b1272276c4ea84930c6d0b16162856c9273274c4ee89c50cde275244eca9d152e227449c8aa4937326e458749b5936e26d44d489b1135e2a6628d8aba93732c445898b09153111664db89b5135226e44d589af135a0dd422c8636980713ec1254adb85c245f2333c2750ccd189e2ec82750c4d2b4e5998b03167616a45894abb8afe0dd41ec856895630dd459f49f5954a2a7c54b904b154527ce6028c889343175c4d049e595b62aec56985a91561273628c851b13e503964ee89f5139a27dc07289e4917722ec5884b3f86ee470c8674b099bd640a48674aff96222ce45808b3f01ca2c72553c9b9136226dc4da904b135125ae1f190f4827304e423c896a92730dd431b452b8a5617dc3898aa707c624e4339851715fd2a9e5878c03160d14ae5848b170a562be254dca9d154e2a6c54b83d918e9301623c845f10fd25ae233896a98070fa486849f193ae27c44f3845513bd2e6e171813c939323b417d48d99736119c46c4355987a27241aa4bfb81fe342a5fbd1890b1d2fd61eb8dc0973b0f6c1eb8954855717b415592250c312dee629913e82773d9c09d4b7987f239ba5b1cc77195e31c238fcf030e3e149a5afc48f171a2ff25aec1830c31110e1fc84431d3618620a0c141031248aa5acc23b0472363a585cc251ec125ee24492e885cb3e8c61284d70e8612cc1728f4f1b0522768428a9e83432c2c22c846b163106660cc889d034225ea4a7d1c517fd227644e8199129d2d4e60b8bf706c6353a4a3c9652555212e18d8974833f067c42548db91b6251c5ff4b4f9896351c0918cd696973f142cf4b4788a63c844474b1ba3ee08a246ec8dd17220c6418e8b7891bb0c6c18e8b628333066c0cc8b5c833f23740cf889c912f235c44b4abf9892) (ReplayFast.packedGroup 6 0x3423bdc501000e16a23bccbb3177a1fdc5bb475d8c4619665968b3b0fee2bf22d4c5a90f8e132416f8a451216219c5068a77246e3e8c53180d11c5629b2280c6590a0224543ae850103c217643bc450195aa17643ae85f90e2614042a445598ab2292a3bcc5f90e261dde36e8fed0eb11dae8b5809e8ebb001c2b5c5a90ef1090660f856b05be1f1c94a823104821fe22b5c56b0cb31c3c54c456b98a208443ae865903c23d6c2be856b0eb1196632c875d800e099c3bc85751eb615f42c280d119fa1c642fc8fe721411c3e1698c388d5704d4512469785962be234ac2cb05a624aa33fc2d31021196600385a985960b4c49a445f91b2117c23c88c68b070aec17e4581859a24322acca7d0b52296a2a4c901059a2852280c6dd099b1a5c06844758bb210462fc871306364602202c31b0a650f9e23a904c87cb0aec17b424f857628c20ffc1ff049e0bda1e1c25305f50f069008fd08777019c03584ac868f0b2c6fb41df86021d82003c007239a15e42a08007211615e40ef8e9725b1081e1648a2882af00e45674155898e47e20a2c40b1daa48c44af883e800f001c3b04071828a4542003c0070bea081c229807119c22e343a9906b09862d1c7bb80e9051101c600392950c9e081c2fa834702ae2e340aa87a30a3a099429e8f4500e1055e0ab8c50868f001c10385cf0bea48dc2bc8f8d15050a2619783270ed5081e14491cd000e081c32787c70992091c14485cf0bea0d1c2bc826704ca15048458e5f23064594032872118a648942fe8b5f0e36475c452870e868f12fc0da92370916144a190c4c3001a03ac0b6428d89860bd40b5816f01d23a52038c579045a147429e85f10b9e459403884fa8517032c2664289840e15e4132825f0a823d140ed822c81ef03dc7be4281929a00942e4834708a1081e10391cd02a909060c28f4a846f0fb47bb8671246a4ae2103d2d902a9077e89e8540833b445491282a682ab15e40aa822882af15e40aac54119ea2aea058c4e50f8d01c6208860c80270b7c2f68308800f004c8e68007002602c4038830125a6065c4c782cb113a2a8a071d2d3131e0b2c4fa40078026173c2bc8f2902ae004c08980b1000e15e42ec81550a8217e438986af0d46164418b89ab0596038c4c541558af2173c306925b183e302c0b18b94816310bc00940ad81620342003c013239a055400985cf0af2001c7259148800f02b40aa82070a7a147400382cb1371001e2ec85f70e26055413882070a7a1454339851d0b9e15e40ab8013033a392c1f18241000e2dc45848b6e800f0f9c1f285d904e217dc388868b051a1c6c36b87190c461c4c35786a30d0617d411b832108060a0c0ef8d211df21fdc3948f5902ea0eec003424197522c245d3423788160a0415d8d6a840f06742bc81550bb2081c165865915e9081e0098113062e06740ab8579183a17642fb87130d5e398476a820716ca2dc440585eb16122dbc56d863b1271081e2ec8a0f033b004c08985790b9e05540ab85d90bee1c4434587130d5e02b4138860d046e0c5c29e85c50b8e16fc290851d049645940f7822902ba05940ce825f01ae081c93e42378596078e5948ed5162506762bc85211ed201e48b241578602004a0aac0130b9e0554261903682ab034405680130bb210bc180908102aa15e45258b0917ce291a0aac5f70e261abc2bc854100aa0c5c2808b5114b5038e2bc854121160c5c8b2806d033a0e6c1ea8a7c816342346658e7e815b004c12080718ae2004c08985cf1816307c3908b9480ab294c52183192299004e009807100aa302c05890990ec202b447840b185a6004c038805518161d84058898c80ab038c03880550026426460581fd0ec217d413382d3186623a2071c055002626140388c0b01621d8202ac5d90ec201c40098c0b00aa038c84085f70e261a8c60f806d0162262c34a899281c7015400980e31202239c84c890d0bb2034423785f70e261c6435786ed0a9215f418c8e630e2e2412071c0550bb2004c2b885cf08de17dc38986af01c6262c18c81e281c71d840098071181602c684c80ad83fa17d4056405580e201542ec80132132302c0fe876105d611bc2fb87130e361a8c35786d705a602c447788f506320f546a8840b224a41341cd80e3212902c6133881a80ab11bc3b08071002617642fb871305a61abc84c8c0b03fa15c42e785f5254a099c61988ef063223ca009c0b1124a01c405880131a96296a009c5d900e202c40098a4b181217dc18c87130d5e212420540138162004c169891104e217642e785f90e261abc2bc92a512e20f8c33985150a7a0c5c23784048027176400982d3016229f40aa8a4a80271764058876105d625fc4bc891111ee17e423582710e321c44376868b00aa25f40f8854900260a242be83e105aa3ce44b740559222256c4bc851d0a7a0c5c02a40b180e202c40ab823707820b4c4ff80d105a6173c2bc92a5140a0f8c1ba828b0d56282a1e0c923122e173c2bc92a512360f8c1ba828b0d562482145c51d0a7a0c5c23790972189055e058807102ae08de60b8a0082af055c05882d3140e27fc235898507b230120abc0b1122e2474474846b07b218a42bc83c08163055c16980710162176411b40b182ae17642fc871305a602c438c86ed0d5e173c14588ef12b2433c4ab85790a3a4a9429e8953062e))))) (q (q (q (ReplayFast.packedGroup 6 0x186a208c4e90b16310a127c4750d8d073e2fa81cf049d07462fa8820839f090407284c5036a01f40b5872d031608d40da84c500fa05ac2bd84a71c8d03961208529000a0774324841108b217442618ec9099e114c64780d901d607a40e881cf01ca1e4c83944cf898617f471a871301a21b74296853301b20c5c7be816c88b31164208c005048217d420884a30442496223ac023185511662fa824e882317d41208005036a12fc15d9153043e3ada204cec922a503be77080ef02d10a360c589608483090496a828c87671744720428d851a1d6448a83b30f910a363ac828d0f7a0ece2ec87a886770b2c49d428d922a2b52120c28d04821a5215ec2cb12550a362a4824184820b4c12082cd043607741468e370a320342146c5d913f5090610d81dd048211d448a424191f6176410d81dd0821055e0ab923e847f0c7c204421b800a1d820ecc67f180d071e2378d6e834f10743388bf90835068625e875a8303076415e415d896a1cfa08ac4b5030103e6010916081cb174483740e387e2071a057c08322d5029617588d680df09140574015836e3bca002c241000a1f1c00a80a50986128c111806f0356444a037c241000a005405284a30446086c132864f0f8e0b7c0718147245a0a340338dbd1ae237546d18d2d192a02a403740a5800a4a5400a824104ca193c12385f50f8e0b7c07180e5050a051c17580f921c6479c62980a481f3006c0328ffb0c1648fa072d2951fc2309488340e3897213ac774922c816b122486d40a58316063c24480851a2e34e46ad80c30d26319200ac00505be090494a87c70c9e0bec83181ab0732005456d80499e96089a00ac0070482001416f90630f8e193c17d81ab0732064c94a85a91d7a13248cf809f04a208a411386070c16057c40d80151c864a9c0248f771dca18c2024c9cd242e0b2c2ea899315723b0a00ac64f05be418c94a82fb0356027c1288ebd0f8e02c454892250c6100161208559000a01241328fc3014a162c00a40a5800e09042ac80491f8616a400280b501ca0bbc12a861305c6051c17581ef1bb235c46a2918d0e5a05d41d98dd5014a13e40d384250cca134205ac2ef04ca184c0a382eb092200541d98dd91a8a37540ba84f9099e069a024c559000a184412085f51fe601242c582bb0e89012612085f51fe6156400286130c220b542d482eb2362038c0248c8107921cb476c8dd91b5636346118dcf1baa012c119925b136a018c16580b50c4e263a071c61305c2163c1e48c3717e21cb42c182f112f500162ac8241000a012408a8fc309ce17a462180150796156c00382410ab2001408a8fc301c616a407284e70092310c00a92550abe11642fc871b0dae1c6431187130d82024426485e905c20b5428a8d0902ba03e411f81a10596273211fc0d1047e189c19d40e38c16038a0aec5b90b8e08b4306807902ba05944c1433b940a2ad42a389ff0676280200ac2e322de019c0328fdf0029139e00382410ab2001408a8fc301ca0bbc12a82e30b5207bc6b88bd3231a139c2af80a481cb130c25180e3844600c6018816a814b2b0c6a285f90e261c6405286231446038c072852b0ebe13e40f092968abf17ac87344e79d6a088c7254115800e09042ac800500920b542d485f51fe645bc08a9255188618ec26490b307960aec17e81930abe07ac0e984e70bae17644d08a0315822b140f08d6489cf17e4388868b0e261b04273908705962a6c54f44e781a241cc7618a6b14c219bc52144598bb2280c165865a83430b2c0d082cb0d92139c45d423f9436285c50f833b142904562ac85a90bea292415d8c231bb61dec92d40e588b2275c07240a595a62d141658a8a809306c460e80750c163f7c018c16f018e450a002c55905c6090425c91f31522045400282651f8600c462184e922de019c7a440319f860bbc0a38a4903de01246a28bd31ae236346ed8d05231a407c11f81730766086c1118da3192a018401880a51d3d001612084b90ab20b847f986770bd2310c274916f183a442403a8607000a1eea33bc2410bea16a42ac90c123e629245618c330bf21c643118aa7059619dc4c945598b52001c12085f507ca0954132825f0ed615f47b9880b102217a492685590946086c15d830900ce490407d45598ab2176432d89e50f96314c1658a028f971f4c3e787d706761f2a408c5f50b520f9412f876b0afa09548d88d1d0ba6339c4b1925a901712e4405924d0b1613ac77490e29017163c68e83c9079e1704888476b8b5217d41f282550c2e174c2f4876b24b6339c3bdcec10afe485a3b5c5f507ca185c2f48c148a5717e438987190d82188c071875f059609c40d08aff0a56139a3afc0d1151625543af455999ce2b4c1658559150916a612085a905be4a5411887f903560bb22d4c2410bea15d41338fdb183a0f941718c5e8a033f2c30a42418a021dac120870f0f8e13244c988e7141a2132120c241000e1dac280864f0afa48dc2d4870f10151dae280864f04821dec3b5881103c215f416582d3101a207449587f7221a1d62408c2410a02193c3b5857d1022203441f85fd08f2301a41fc719121e1522408c7c7099229f44888a0d10d91dae3bd85010c9e15f494a82df0482309491b880b03c20b2c81382d3126e1da456d876a9017202c2eb8e0a901717e43898719103a1bc42a486232326) (q (ReplayFast.packedGroup 6 0xf8c2ad85cf103a25842bc8a4b2586392c53e92910bfa1c4c36082c5092e38842be84c91cae299a4c7c55b0af2173c80f881c8ab72a141f38a5b08de17f438986dd08f31fa406843e7903a0f9c8e68a8487cf2664072855b14fa263c525886d08f217f438d86d724160f9a4ccc98f1496156c53e8a3910da11e42fe871b0dae449a355cfc101a1156e2ad847b10d9156e6088a850ab60394880455ba2021aac2ad8a728d57263c4cc89110e4e299c1f486ab0d861c542fe46ab949603443558e2c93332bc40da872714ce263c52580d10bfa1c4c360866f09921f6a4c7cdb9103904364c7886c819f04340678b78931f263c94545738ae6168a4c7c26709ed260e2cf85871dd5115e4c1885f0396219c22b898f10c1115e1f084570f92217486380d08f93173471841cb8bc20eac28e877d22ae1f242bb91ff039641724c7d157130721944c188670efa301c4b087c89307217c2f0877f10da16147ad497f84b221322d0c5a11ac51f262bc875b902e2f9c09580431e0918ce3198bfe8cb714740f2875b0f924afc49e41cd84ce15d416f92950f8e17b411887f9030a073432d497d897a12fc10d495b835a135c90382530c3124362bc822c89db13b472b45459b36385c2a28e048e670e444e881f115650af615e890081af02340c580d7004918ce2e6853512190de6319837889eb10e4246438989220e22066c0cd0e65016605f842909ea0162478c5031d91228645088be917703148ce410382a23a9408141cb8396426a459d0bf2246009241fd08b1021070609281c0826746940998372865b15dc2f385cd102e147419683250b9643540e58a8e8fab179c80e46118bc617bc24545398fb2005c2bc85cf0c1a258406c8c1923fe1cc441f87d503ce33d4308851d0a720e8c45d88b3073e123c3ad812a917717a456d864f241122ce1e6905b129a386c7e9918d05c6473a308c0d91832258442488b923fe21142bf8611230e18e46348df906c6385a308c96101b230642bc85cf0c1a33d41d18611108a212445c824b1fa6095412f927d05de180c8db88bc8c23173c4b0857901b230643068017096e0e8c3088fd31512076a308c849117221142bf88b30c221e8c2f085ed01360aec45d48b391e2179485685ff11663862478cb8d091e386244bcd8112b6206a429c8f1131a036c42947d58af233d48e985cf0c1a0e8c91f4797998e2ffc1018cc8814b029444b46259f5a0e6430b449d893a2d0a288c5310d6a18920e6c9650462060494a87c704960ac40c781cd0ff23d2c60f449d85962a321c0c3c919f20e043ea847486c3142c25f9039093a086c8cd836100861e5a24ec49d0a2119ee33d836081c3249c0708abc8a23142c25f87d91ad91276285860b0a22169c3008e3f0bce3bba232c4651d0d0df626b857b097a16ec2db84ab240e18640c4825306fa01dc40a9169017608aa216c3e3085a1c4c35786c11966127473040d78b8a171c06b4365850a03fc4be90f9069e0084088836492fb34446e191b31aa6337c0918c5a88b7116c22a8864866f103419b47a587d21e924b8cadf01ca2b724b7c14b19290f3e1e7850e92c700144fc49618b9e4162414c4c3105120ae28e85e320ba1c1c04e8251069620aa4afc7211c79256e48287a292b312fc92249578566004a34dc5b10d35255604e8eec837f41b40df4953a4aa30947c5809e927b079c0f2802492770ad42f382be909f273c6104313909e0b2c4264249a1fe2672100c201060a0c4c3ea42018706429c1e4861a83eb094414e854f0522430a053c1c5014e08040fa40a5849202940cd8b5a9273010c01e923e849f3f54127493794b24742495cbb1159a07c44f6411f823e048461049258c72167a491c2d3124d082618d9005041214ca490ce4d21f20e9a48ed0d90695245e48b8aa892370b2c55449178596284248ac18f2265243e044808705d124360658fae921737bc72741258306061440940998132242a08dcbfd1942243408d8125180124366508bef17e5242e043826c920b027476648d7a4d2026446b48f9801a270247bc9a501fe278a46bc0bb04d91e061228e7a8e831e0446b835d0e8123d67c28fc50c2923ce2f682df033a1f1a477c5d71e6923665fb901091af321c6918c8718fa32d216dc2db225639ea463c579247d22ee8b382f8913b0bcc3eb483f99ea00940f38f6c906f43cc68a48118af214840f2853e901717145ea8e228faf4b5c7da47d3896e343a39fc5f30e7d1f3e2e68e388f4b132c3d2454784f2151a3e5ca6521f214e23e4c5390a76010c85847bd8aee0a2a3d4c1fb1bde1902192c325065a36b21d6d10507591dee47c82cd13751dae33b80d08ebf01dc05e430da46a0c323adc01f001a008488f929d090d0aae00f827705551d1609a8a748e7f09e48af46fb9fa20e1a364d29509e21f1a363c4711aa11a5618d89991f751a4e19891868cef0f8422b90428ccb244c51382d31279196e7a5822a8c63439437d85da8c4f2dd441b8bba8b5313ec58d412f88f604ba2adc2df1f4515662338a2c8a9315ec110821a8a8f0fe4746452b9a1225948ad432180f20c8227cc06700d201947ef822c86fb12f48b1837d013d139e2e490b089a3039408943b38bd60fb45bd42419cfe297a0e7c4e922e9039612080e5098a0ecc0e744cf8a5a078475f44a7891a375a22cc3cb079a) (ReplayFast.packedGroup 6 0xb626b84b323f20aac860834106c212a41af809b079204f48b4861b003e003401682f31bfa1924113435fa1820d7c1b0c4b306fa39021afc4b309ae0aac1a084a90706008426c813c868317041fe8b9b0c310aae26b84b3236a12b428083fb1c663e3a108c4e907922fc20f5d0551cd907567ba800683970b2c08d41c787963eca08dc05310ce0754069c0d300a6219a069c4f701a61f6443640d38b22046c43785e101a631fc8d681cb114a21844208f9710d1034e069811b10de21740e38869042221941ec885f10ba0c646f98d9b21160b6a0e3c11b10de115c27b40d3823621bc81885e110ba07ac0e3851d0ac203447b381cb08ae216c155848101a50aae42f903110ca121c8498863186e4bb20e5d1ad01a5071e08d886f10d2072c0e34211a062120c240885f06d221820eac961180d072e3be84f6838f215c0f8884c81a7178c0698c7f0396216c1688fd91061057625991f8821b10548fc40d381a60c5c09740d390c22194086885d2062121c1d5858b01a2178c39b8cf110c64a0c069812f8af2205a069c51d254212d419783272596419c0ae81d51166034a086c51d258a04342438efa821b47fc2bb8be7020620aa029c05310de043427b405389ee17d4268812f10d214a439b8adb05be1f1c94a8c0700a6438c42e81ab03164a220e1c0e509ed05f647982ab225505d62608e40821b14a40ba8529021a17842e6817d25aa21943bf885e82fb014c718885c821b04340bac05310b904be4378fe70e32188c38986f101a214642ea8e3703ba1aac09791b71f7a424412a8211197e2172097c86d021a217410d831f0f7e217a029c867025e05f40ee805310be0c6c0ba886d0aea4a1c60f869910ca01b443483d507361cac7dd417590ce04bc029885f02ea215c18d885904ea17841c581c710c2177c1a088650976120c67081a701a20f7c0e14341863641e436886dd067b1f74068417d825e219c0be805310bd05f6433831b0a661b6c366868b025e2164426817510ae09d40be8869038e21842ef833d242221b219ec861063614cc36e85e101a2070c1f488632426219483c86d0838f0e2c4148c0682fb152c249886080a71004029845710d105d639b8956825f219c1c5886f01ca001432781dd0afa0734104886c80a7145c1c5831f24861b6c42c8737025e004c159805310dd04be28b8857025e177413a861f07c20f8c43088631c4a301a097c8570a8621bc0728867000e191c1f3884c8237301c42e812f0e32188c802857d023504be47785fd10c2071c393812e823721741eb85cf0b3625fc42d80d10afe21a42f486150c9e132442b85d90d2215e4725886482070eac28e92550bc231fc80a91570c0217348ed8579102e3bb4965829503ea204c7bc831111e2391a013c5cf0ae24a9401340958f8e1d8202cc09501a1011e15d828f1dbd009e1af833d0ae2009c29d8c2d0702415c18b804722ae169c1b085cf09e6111c0818d3d023612640ba88db00b205f41a1835d11c22334454908f06ea10a468941759cbe455c0888f890bce4ada02cc8db114223147088d551a260d040ba80588933397c82b8ce319aa17fc791865511b6126232ac2930221046e1c08c2d008e15c4013853b088e040c69e8e5f06be0cf482b91570b4e0d842868601097e179c088811b077e338c24cd03b11410efe4228343115d0d7e2b880270a7630b41c09057008e455c2d38361088e2d2c0818dff1aa6316c66f8d3d0246397c45083bf0c02381c2f3811106bd0efe616838120ae011c8ab8571004e14ec2238b4b1bfe0d846a9810319be316c0918d3d066602ac2d38e0902ea0efc0318dcb0b9e17fc7918977050a0a4c14782911a2237846cc80bf047a1952223d157185a15c42e790011df6178c24192cb1e460a443ad41038702169c616836124ca45fa013cc2d0702011c2d385bf1cd2180c72f844702060e040238e69185a173c2e385bf1e4600f4013851f22f614748ab8a650a6a14842d383610ae213cc46d88a102fa40ec24c8d5d193e34646bf815102e61c248288d9e8933401c24c8429192e354c0a88754893331cc6798cf702a21c248288cfa8207011c8ab85bf0c060e047348c2d0b9e171c791803d1cbe147c8bd851d14ca415c2d3836109e62fac2238ce31c2235546ff8c9911b6344c8038102888f3a6c40941038852040a1c0c04722ae15c44168b4b230d011e616804706c2169c3ed838104d6126422382d31499111e1ba8446870330b42b8859f07020d842d387db008e143c25d88bd01e2338a1c0c5711956415c1c0444785a629d2135c98112e60dd44ae4081888e238a023ccf50b9e025c61685a706c215c427991d5259241446c4804704d61f42023c57102260afc2f68231189235146ec8d8d1b9e05040ed804702ea02ac1df80631a5a368c24a8239010114ee8a2853a92df34b44b78d448e6712743998d8c931f322c646820317d9169e2d3857109c2137c95146618ae24a8a2d3cc2d0ae2173c00d800b0032007430691c70a060ccc416866106ad109e25d847d0a2503860708a1086c315c41b085091efd0d862b885cf06c214142d3859d0b3d0d7e0be91bf06be109c704455b8b9e4122071c0e3253d125e0db81af15b6495404f426d81ba036c50040e78136022c04e809101ce392413643e7857607b2162c0d1144a0f9c52d898f14e6))) (q (q (ReplayFast.packedGroup 6 0x48dc8e6857d0fee056a0a7c96103b104de08d8137110a053c0e1c42f0cfd053e446812b026e221443f811b24c2053c43e82d3106a1c4c3578961214a21ea0a7c137110a046c8e6867e826f223443f811b07f6070c09589f3091a04dc07282cf10f104de43f92610e260fec09b88811f0603641f3852c826f0a142658f5307d60fa40a781711d56030c328865f05a604da0e1c5d7038617e40ec87130d8200b44408db910f62224337920b09ed0fee43f85d710fa37dc1f085fb0e261abc970922f106a21ec03e857b085a3774440802d02550aae28e8adb0efa09cc29e82ab17b207e21fbc2cf18c10f9e0f08312878b214c06e80df11cd0eae3b6831b063a49fc4a880db14790e6e2f185ff0f9621521c0d1cd0af23ebc579853e866f16ec2b242e585ca1812183c307066d0df623b9126839f12dc0e74365858a2a4a140c5ef05010d862e4844286bf0fdc52740d59e8e0352057c087015d0d062f38c7e85cb12049714273905647fc2bc915d0eb5094e1598e90842307f402a420b97722b5a0fec2cb025504d628d8fe880ab3a3c02a87d914f9015606887b11d1e01540fe813514ee015474785f5041615ec327811b08f615f42fe91e10e3104d602a8e8f026a1df453f87b104a61f1c32782df0e3215f4311880d0b2e0954107413580aa3a3c3d8813503fb255c53f413580aa08447474055826a29fc5038deb0e261c643578623068244d484182731486015480283190afa47cc0fe427385ca09cc53b434185ca29dc2bc84a3101907f689a8a6104b6398209ac2e514ee15e409a834113261d6c53c82e514ee04d41a0883f148644d45038b3f03e207f41ba8a6b0602046c078923319910d061728a77026a44d474787d314d60f8c4c98a07068229e428d857f0bba199c095434192c2173c2f1851d0f7a046c29c8208826b0b9453b8579026a3cbc521413585ca29dc2bc878714d60f5c1ba8341062e04d21a0c2e514ee15e4503881714f22cfc4c941358af21e1c53583950d4a1afc37391cd0936242409a812a85cb281c74780e514fe17341728a61068205d452185e10236063407f83d71a290d06530834114861f3c4034341a26a146422d8d7285cb3a3c0728a7f0a520b9452183d7063646b4196c3311be50b962e687d314d605d489a8f6514650ae608c8d148557178c965853c854b015c618427392c2201a129d0ed0bf9084653c864f0afa1f1c16f85cf0baa15e481b81cd14fa339c12a880d05f6418c390818507323f4a105ca7f14861ec416f864f0f8e2034002811b03ba409c53c820f08e60884105420fa0c60bec0c292928417128c89a41ff856a40020dcc8db052e2d3a0aecce906c633620add135143a220c66180df0bfa202438986af20fa35446bb831703ba1cd4002412b83fe44d40ad812b166a330c2fe87130d5e2874169893312c22bec18c86c7110504ae0ae815b041615c40dc81ff0efa2a7c09589b1165e07c42d0821104a5082e4d881ff226a056c2bc820b0bc62f9c40b8a1d1106015c06f8632841736c45748a1d165e2ccc4d8820b02b506e610781b903ba056c2b881ff12c2302c2a09089007a2e02107c1dd02b62ccc1078197165d083e50e81b9136207740ad8961000e2cd41678ae904171fcc4ab820a8413015c5ff41ff901a130c8fc815b910607fc59a847b165a056c50e85fd0e261b74357820f098226c40f085330f26202418b80d9084507fe0ad8b2d110628740ff8a1d0b9a082437186b502ea083e89a831d0d8d08267f68b3082b709cc59a8a1d0fe608244ab815a841320345968afb0636287454f89b103c214cc8c086e50cea1a24700888301be015c89a820f0f7e09545998593041109ce57d8a1d165a0c6c87685fd0e261b740ff85328417220c54f8543041615b459a420b8416150c152420b953e07c42ee827300ae46b489a80df08e2082c0ee82b90556146c59842b98af20c5c18c853d15f639ac40642ab9aa21ad440485b506020f8c59142a591062cbc54f8b1906860d920ffc1e1136104ae2b89099105a04ac0ee8303054a46b40ff42a590562f9a129cb2f110626c458c857116962092108c5e50c060844159815c842326c4441805703ba2a7c0ff8b2f0c8e44ea0ffca9f110640cc22991350ae2205c18b8a1d01be3f946a841b9967a28720c1c4c123f1057650e815b859e2ba209ec64d03fd00b609e84d7005a056c04a811282b704f40ad802d1ad904f6957813c82b704f42f4887324aa17349098fe30b1a056c04f815d22d23d2c4ad904f03061d5c1968c590af6493c152822e830704f401685e909b9057605d916882b7049495d413da2d2056c09e87430bda3f8c0ae895b079208447c08f330915057609e8c25005a06e405d82e525161d5a0adc13d02b612cc92282e524261f3c42091f90d25056e7f1874309ae3d8c585875701764a2a09ec13d02ba094c0ae8183005a056a129c183005a481c2db890f012e06e209ec13d02bb3c5c26b86190b8212cc25483c5102600b415c8854827b00b44878183005a04f40adc25305d104f60c1815d027a00b426b84b3240e170425491b51f360aac04e81b902b60dcc113847507050aae26b802d1fc60aac04f413d805a3f8c09e89050e8d04f605d84d70966186430d85c1048e12a41e4813c82b7056c80c42ab813a49da09ecfe309ae2f1c7e4902f2369) (ReplayFast.packedGroup 6 0x61a055c01304f209dc075910501c60194012828906460c0c08581bf04a609dc2128475172a001442a862705260a441478c631c1a37947028d591a2a366c0558063077a047408241bf81d609dc13c80e300ca0094181834101d609dc13c80e300ca009418184d68217004c21340e381d6004c13c83ed01c611f40858ff109a608d407640e38be606fc1f680eb04ee09e4071802506061134149835a81c708dc13b8279037e038c7634237846e06fc00982790af20a2402d920f04a61c2c3a98774846f055413b8b8101d607a2071c3ed098215ec0718c7b1faa48fa0dfc5d1082a03ac23f8013083205bc13b81bf046e1832124c56b1c6a1d6211bc2771fd506fe91f857b046d03ae009827700f60104021803d1272024c305847f02de08da009c2770be6004c005868101d6010c01e824b1da2089c7e682f324d103ae13b801301d601ee1f6857b00f60cac01f923e81d7004c3408277012611fc1f681bf01d610820dfc60b098606f44768e1f0fae0bd4449409387da19c430584c31272107c72e8156802709e413b85f325aa06fc012801308fa3a0c25d82890606024c1ad40138026303c00982490aea06fc25283ed0ba20ee413c82770b8e17cc30a86190b1e0a8c14043b9849215e413b8e1f002606fc25281851e963f1c90242498026128c0de4013837e004c12983b904ee09e40df802525aa0a4417a8475000a206c12443b98af206fc13c827722ba00920dfd2d5077206fc3a48ff305e60bd424c43f98c1607a422443b9803a4b547f88e83097647e474440eb807e03ac11b418784f2061c7bd8e94868317cc1f6847f1ce63a4211bc21b0cc9080e34b8a408397001413386271af6318c6cd8ce91baa080c17a8313024635620cfc05509ee209c0cd88fe8333072c09b411f8332067a07cc215023e03e42f9800d02120ee439183f904f217cc2ad91c8823f008420988c32236480c2e881090be60ee4260823709ba0fe413c855105620d0408485f304f217441dc83f9098208dc2a882b109ba115c40d811f06250d0617882bf068206f222bc2ef20620afa08fc93f023e115a26ec3f904f2154439f44138b9e042413c85f301e20854194924708250c962e783250a6a42c20fec1fd1d1d05560aa912f17d2198226cc2bf25dd05560aa8fdb08f5055626c871d01061df48d681c10e1a055226cc571003a167c2c286391fb6135e15f88548937034416587fe893301ac034806724821fc46e7449381be04da23dc9610ec111ce94a87c70b9e46342bc822b05f602dc4af446781ca22d2231cedb05f9058e0b182fc88bf074c326822888bb38e4078445b9872239a22bcc0d025233ca223c3190d8d012e025863c888743f4510426d906609b448c80df11f510b60f0831f05061a1434386e10a2110a60f087fa8847046c186c2cb029d06561698194820f0fa4083420d861a0d2a09cc7471f99014e0298b7f027230442314139972e41cc16991cd0271014e029845f08a6034416982cf041a119c4b68ce116a908364238ce11131014e10682cf0592014c2338a18841b2dfc835820d0bae380c5bf906b041a175c2298ce115c9083696a84bb0a32114c2fc8e370e261c440ee86dd041a086c13e8ce10ab2014a1f3c50923f10dc68c88e4685af13845ae9178848b3d8404f8617048a168a157c2470f01098640d823991b60c4a0e4c15901e1070e1d18f1482ef15d40a6c2610b12168a083c4610d9d028e7f680d080b7375c212828500ce01a40328d391b4e327402d8d17052e379c0518ceb029a0302051cdd7084a016c68b829300d2369c14d829716b2019c894801900360a140518e591f5e130c1f68751083614d47a140a39b3a35f48a782af1f4d016e0348da700ce34e400c8dd7050a041c06186510cf2197c0e18ceb00b60a546f391291e2608ec7d381470cae35f202dc0671a72041c32886350cf205dc061806b1c1e019464e80691b4e016c6ce823918ca072405186f506e23aba0e1c28500ce34e408386510c6a01ac7078065193a3ec470941a5862e06920a7c14f025604dc0e1887f12b20b9497541c385ae21f40a7812b0236070c442867711110b5e0a7812b026e120c0a7812b09ee33840ec414f83b222240a782d7110d053e09b87cf07ce221409b814f10fe21ec414887d0dde11a451b88812502222a1f3c137029e21fc27985cd0e7a400481891ad12c215e40cb865b0eb5053e1f3888523aa222c2bc91cd12c2205c43e887b062e053a1f3c137085248444458519026e11748d3879d0afa1b8c80886d70992413216bc42d10fe0f9c2118881085a21fc28d82d70c62222a16bc87f09e604dc82282d70afa1e9443d442d8846220409b91ad10fa424c214c7cf10f5108e2a181370972108c43f8f3f09ca41ec8fe88d8884712e48fc83e7826e17344428e390d2a21ea16bc2d72155053e444811b05a620d437583750602220209bc88d026e053c1f3888487fb12fc79243fb97d244bc118809e87cf046c39e84f70cfe039432782df252a473c87183130b1a07848138886829f223408d814f0e2a19fc8e681c3198617f20a7c11b029e258433f414f8236053c0e1812a829f13cc446887b029e1bfc36981370bd6046c39e84f70cfe473415d8cc31716477c445415b84b23be20a7c14f1116073427b414f911a1bfc09b811b029e21ec27b867f0c9e)) (q (ReplayFast.packedGroup 6 0x1e643d6864f0f8e15f4264812101a1050e02e85d905961f1416580e900ba16ac085805f00c601843f787fd0c9e1f1c2be84c902431b1424f410b80ba048408585d90f320b2c3e2412180ba03ac07480b1021b014c2fe410b81d617e402e40eb821a1c4c08580ea821b1c4c7ab85790d82017c03184a30602043416587e71e9a1fba086c05f00c61e9c7a687ac82171bc47a8810c80bb0174085411f81be44d2086c7250ff9042e37b879f020b0b243cd40eb8fea0b2c3d940e98fc20b2c3cf405d81d203ac08280e901d640c4229810b00ba19a408d87631e0203742598f6b0f59017681884530b9a0174952810d0e5e3cdc3a7410d81be3dac1698772821703a4075903109061dbc3d3410580ba445a074c21101d203ac082810b021a017416982cb2062047c3f5847f0fcd047e8188425090e128c3b3410da062017c031811b0f4e11fc3d583e909963b5c0f586c30f321af4159846520021ee2085c05d2062114c7b5810b023603743b1810d0f421314780410da062114c031805f0632320a085c06300be3d3436186b1213a0b2c39d41058f5a0b2c3f740e981d203aa076c3c5062503a60748f5681d71f04165880281d3173402e901e819f114c7bb888e8153099c2ba8c5e81070df43538fba80e702a41c7837900e501060898a3a807f4a141144039a35a4b5401f852f0072004c01f811325aa1c9c020800b0032020c04680ed037602de3b282cb01f5010600983ed0bd600e408992d5007e1744020857905760c2460182e3113a0bf4132918d09da0f3442a404180724b5401f821b0ba217ac1f68e4f03d200e400992d5007e086c02182bb112500fe009803902264b5400280130072044c8e687bf25aa04ec2518221007e1c2c020403f89a21c9c78c85fd0e361b5c0898193036206ac01f8819224a203a01fc4d10e4e3c642fe87190c46044c2f585d109da15f49498779019e00fc64084c923322edc5fa85948103340462281211ba100e601c87bf09861c9c00985d11c82189c040404189860bec17e80ef0081020615d8dd4808317442618e4123f217ac00983ed05f60c8492b91d101d203ac884916f007f02741d9403980260fb42f58d6d25aa14bc4fe80b7001e003413d92710ba2300c39380390576047c3138d291b9a3344135810d010100e679385eb18060044005800f008200fc01c88c7044e149c132855309d902de00982bb1ada4b5439385eb00260fb42e88c030a5e05044fe811f020a3b4477381bb016e050c7e98579034e495c21091cb0a9a4bba082c62705fa47d46948dcd0216041464941439da23b9c3eb411f8aea099c3eb87d0821b036c3a28a268217189c6a041099dc608ba075d1552271038e10c8dfd1392085a055c79503da1f7a049c2b70e6501ee8c682fc802717441f685f300260354049807b08ea276a03dc09303ba035403d80130be60fb43a880ab01c6010c01f90470076107c8e8860b01d6224c8c3843f05620bbc75440eb88a614546b6878b202d038e1f685d101aa17cc783809281570fb400985d11f4a024c06a80ab098225141f685f301aa004c2e8875101c6461a055c5d10be6024c1f68e4f01aa029e82381e8812701ec00983ed0ba2024c7f880ab01d6029c8e887011efa29c42f986fb043604244a086270396383440d8962814f03ac055801307da174405381098a9e193a053c0ab01d6150c06a807b01263fc42e88c4d02ea001419a803d183e189c0e58d9b1af636dc0538c9a81d701ec0498ff107da03ac305857b0aea107415f8cd51baa312445281191a0a03e621f885481d7024c7f8807b1e5a130426181bd0436047c15f8d4481574b5404980d5002617cc1f685d10ea21c7c8e88421230e182c77880aa8127024c8c38419073d024e2e883ed0be6004c06a80930ea215ec3058ef11d12153420d40e39de2075c2a885268127038c08480eb01f2042c08680130ea20354293834907da1744224802501d2031c2f9809307da130493683a708721552086c0eb00261d4408485d10a4a40ac5f2410b81d617cc1f685d120561132084c01301d617cc2e8902b06bd03e622480130be60fb420c844d08960c0c87783ed0ba21d4412e8a5901f103ae25181090be60fb42e8809301d603b2049c09302ad038e00780e281d713044e540e3807248fa06ac0d50af21124071810905121502071c0130ea2491c0868c4101ab004c3a8853503ce0fb42ad91cd01c63df406a8a7b230d03562f980d50a8d038e00987511cb2491c20b91f88157149c4ed8093801e16a203dc47f0be61802009c5c7015625240094047808e0bf2009c01300f602ac13c827707da11fc049867d083d004e00980ab230d004e03d80eb002609e41f680ab23a217442f9824f0cc610fc21c8f671456038c08587c7057d042e55f80811b9d038e00282bf157e108a03dc0ab04f209dc03d80e281d709dc07581dd03d2024c229824901d609dc0f4803b0e0602ac7418013050a224c149828f057e1fe4313883681d709e405580f702863a0c009827707da086c075842101da48d40ab8039070e15d43138d591c1a34dc64d8105829609aa075c0ab1d0609dc305815701d6224c14881cb057d03ae3058277030230fa03dc4c10af60ebc03d8701004a03b41858f3a81c702ac009827904ee171c1f684c10af60ebc03d8701004a03b418a928906fe) (ReplayFast.packedGroup 6 0x1b0463d87ed0ffe40243f287690cde0b4426487c70fc5043628e81d503ca077401b80950e261a0c086420189863fe44b0851d03aa079401b80950e261a0c0ee82cb0e32188c100810d901614742e785f1257a04342e542018fca3fcc40083d7235d04362e4826f2016108201bc0950e32188c086864f086215f41628595006e0f6c02a4037982200da086c51d006e07542fa810d0ec2079483692bd101641d201bd1d5058a080402a85f5010a025438d86d7006e1f1c26483db09f900de23d91d5006d056e50a898702b6284a103c207142900de162820100aa17c41058a3f147a285416682c9006e482c514420b80aa096c04a871b0dae1c6431191de8403009c16280950e32188c10090b70afa165c12a842f0ec20bec7f9849684030b7c086c42f0ec1025608680130bfa08044c484db0bfa114c1fe8094840348dc91185fc83db173c145405d9cbe422c13d404b80ba012a0f5c05d0c3907a602e86428397017432241c380ba3aba0d0ccb9033106462468013091d06261ed90fa82eb137c3124145863e078421685b10b6614c46df823e81c7191c22f40899faa13e2041c8111bf9018e074857501061f3c031808904ce3f6c2b985870b1205140ba8c5f1e963e8460f810901c5051609282e30ff1022604187cf1286020c0c480e90b9a070c07480831b420624074857501061f3c34c85e10a52173404492ad2435022607480830f9e05140448177024a10ac18e912c831303a404187cf028a02240bb8125013606246d0894303222d8c18e842a832315d43e78da11d8a493a0c4c0e901061f3c0a2808902ee04942ba86990a523c6c6ab88f924321d044a141778312062c40941458a523fd2044c0e9010614a404485752591022603187cf028a05d42ba85e1011209120baceeb0ebe027a0a2ceeb0aea113c7a58d57045e11d481e924e80c7178478f81a106f6018c7f781252312027a041c08322ae03a40418175202a14a415a81451d260a540bb41458bc2210463f8692810705d4041819121c203a480a82b5052a05dc0a281ca82ef17846358585231505160a281768323020c074819102ee05d40e5814583c2051437186d70596053c573812b06fa2be20e5ca5f1d1e29bc34a8a4082ef27844f489c70d2a27aa041c0e9007247f40bb84c701d214a47fa803917d2072c043912f1982020a0e5c0e90aea14a47fa85e1048a3bac0dfc2ed00ea45ca0ddd18f1bde085a0bac7d901d105167c9814506362dba0a2cfbf1f262eb2041c083169a2942041c08303fe2c9a041c14501d205d47478a2f010606ec5204175828a0c7481884531aa2362c359414582360b3c44840e981d229cc16781ca81d305d407481cb059e072c0df81cb063a05d423c82eb09ee11c437186dd0d6a1bf48ec81450f9e29020e5c175039629cc5c3903108a6496c0f087fb11a1072e0e589bf02ea27540f581e9062507ae3c4895683d3268c2f0877f063a05d429489e90bc20b940c687c90662342c07f89e0839705d429485e103961ebc08d8a51145e255c18e877f140a0154172818d0f92297c1988bfa83973aec0f0903108a61fec1864175839605d418641cb823605d60ca8175039640c4241847f14be1ebc2f0895725aa063450280ff03b5072e0ba8e28837f09644c8417582ea06fc3be81cb1d2205d40ca89e113b227a47488e3f229607a407f89a283d30f6c68041cb82ea06540e59031090611fc8a589a313d2278407f83db1a29076e5b58d14839705d415981bf859e26fa0bac5e118fe065402b85cd18c605d45b54191832231aa0ddc2cf05a2434c48341a799ea15c40ed8cb11d15065653982cb1651061e7388e2882fb0224045910682af0b7c32782b302f9052e0f8828522620a920a1c5e11a6504f625b8ef6821717b42f082bb00a103862f0866480a317a42f681ef0b6e170417c82f70176042c0a1805104c6061c25b820102ae186c2588587178d01460a1810b0bd217b409e8d8d05f20bdc8fc802d04aa064c2f085ed0bd2174c25b84b50972052c0288ab50bf61c4c38c86af0c4620740708e850596015477c89fe81c3084477c8aad1f222aaa028c20b158e2acc56f80e1157a0f647c8845500a1052e12a84b90bd2052c0f881950bd212e42f685810885052e25c84b5096e00b42f0925b13e219942fe87190c461c3c02a8ef91315050e0a185e90bda04f40a582f8830f098c2ce861b02af13a47e3414b9b8647920a1c5ed0bc2245c0728a0905962a82085c5e90bda04f417c85e1021606d46e1814323ca055c07292dc8287042c2f485ed05f206d409e85e1028612740a58157924e0b34554414b83da1dea0a1c10b0bd217b417c8dc3027a17841f3814300a6340a0a1c1b507ce47e425d887101e209b4669410b8bda17a42f0813d1b1a042c0908053094d048624e892b0416132c090410b85f217a42f6813d0215048656381ed13cd042e0908143032617a42e9810b17324aa476141438bda04840c985e9028646a456489e903da2e9a0a1c19302420fac10841218bc217a424e810b8216376422c8e42821737643078876820b2b6c208809e81d7309c6bd835d1af103a675d8a5080ef0f041c140638aea01dc1b84061874a3f7c0b780c723390176030810500b90186167805c80bf488c12b8f1880bb017407585f900ba042c074805f00c601842d585d90286)))) (q (q (ReplayFast.packedGroup 6 0x13148a186490009030e8c685f51b7502c6057804d00ee17d47f081b501621cb426f918d24de0bea058c2e31ee502be026929505be02bc7f08ebd184a4632057c04d015e02c400d800b07f23fea058c04d0f8e02c40d5864f03620e648b8929306e6030c00240b1815e013432787c705be4a542f680770e1a0bec05890e3239e062c94480050c923ebc10f8200815f013426185d10f8e0b7c2f68077007236e43649071000a062c764816a809b013432780dc809b0134057821b018711d431c8945230d02be057804d0bea030c3e3867b0a0e0642061c04d01863f141e68eb10c7238ec2f58ef50c12499a061c5f5016b0aec42a40af81620134057858f252a0372058c247078502be0e680dc809b013492a8adb01ba0b7c61280af013e006c00583f91fe615247ee40aba31a0994055404d81ba17a403b85f505d60b7c3e3864f086213240268141016a155c8f4818121da13d405840b580ee01343e382df15b60bac87684c90bd217d40a0852b032202c61428de71a2e34e48948da7018604ac0a7823b141a3b72026c0950e361b5c3e384c90c9e0b7c94a828515b601dc1758d871caa063c29584f1087643b46f38d392252369c02d8e0702f20b64095823b2526013431f84fd01420f440f440ab89c2320203bc07709ca00b42fa80ab096e4b5405a8e40815702ac03b84e909ca02c401685f50436192423a91bd022a487424488c881bb03942b540aba41a01dc27584e909ca02c42fa918d1b7606c48b7809f020a042c1f288c104a204cc54880051c8a11d41a98dad0086461a049c089231901de03b80b10f8e039405585c10b6e174c2f585e900a617dc389856b0de212e4888874d06de0b2c04940ab80ee02ac3e380e50162186430a857d0ad612e4086900301b904362be802d08220f24271858715b2014c2fb871905961d7206ec4b901ca02c4016916f036201d468f80d9059604ac5508afd0bb209c42fc87130e321a0c31182830fee077460f8b3a815712dc72083bb015501de3e380e501621ed403b84b71c8202ae2dd85b7039e12ac30c861522de09947d08133102901de3e380e5016228242ec802d00aa15ac03b8a5508d617dc06e80ab14c5037638986af14aa4294522407781a21f1c07280b10ba2492c5f88039058a0dbc0298637150217a4208807681630c0405840d78bea4a32058c38d005a17d4247838d01e2035c675838d01621f6442440b1871a035c058802d0bfa1c6c36b810d05a6054c02a8d2101b904361c680d70bfa1c6431180b1005a17d45ce8dd10b2a194c15d40dd81a6240406e8a3c81af00b491140b18b9e04f2055c0b10275024e59d8b3706ee2ce2012c0d70b7e18042bc807f01261f6430182b5004e41b401280ab090e04268e6807e81cf15e42a08cf512c2473449c908881af009c2e7810901ce04f408685e70c02035c243410d81ce173c09e81090af2252429d85cf066617844bb40e78212039c3ec8579004e043409084c723fe43c42f18925073e17941cd41218af23c02086c109004e1f540138154821315e47808949082a18043ec912081cf473401387d90442258406b80270fa9035e2bc89490fb214ec01385cf0bca40cc7bc8e5f1e0a42b415a809308a23dec22040ab8a3a147c11f40258a3e33d42bc893d004a24e42a040418fb20102049ccf50fb2009c2bc814d034e024c0aa84ef17d2044c15a81f905d24054749849d01563bac0848228812747540d385790126035c22489830451035e2bc8c290126069c3ec80270af208ac06b810d01ce13c2086cff9033a1f642e784a10b9617b42f0810881af15e40d3822b04d2024c67a9051033a1f642df8217003248942d2861305624374084409399ea15e48288ff9033a1f64046809b09d604846da811301ae359c086853507524374049410d99ea1f6401385cf12923bf408685cb1016086411b40d7831e021c67a857923b6150491f851f127241840b280d6833b077c2bc92c90b8e2524013819d02aa00e4277805d1dd64a2a0cec1df23aa15e42e1859f0c2633d42e3814d03f614ec3ec80270b9e09141248dad033a45743ea82be8493009c15a827b04320664064848d024d077e3ec8579259233d40138019011a09ec0aa81df09e109162e385c3122908fe4928c78846f0adc4bd42358f7e1d82084c647056e044c6c6849d021208d448d41218bda048211ac1f11385042650881f1133901fe3ec8760801f3ed4658800f00fe0422056c5cf0af2005c95285f90e26304452b846f14ae1b043578a6f148e39fc42281b5097e02b2110c2b52159086680a87d90569085e9648244840318648389034826f19ac0f4412185ce4b1c7ca410d8bd2178424e85ed0bd60adc32388771b1a183c0908dd8806f00dc0868347040225840868037012a1c4c35785f50596085c57a813715ed085e01b80950e261a0c00381dd059604343578217050608848ea821884430b2c11a8b070bae088211ac2cb0bea124a10bc037012a1c4c165810d0be21abc2d9826f0b5a085c10c827f080e0886571865320ed086658990a5163d085e28e85cf0ae220b429d8f2284170c5c0ea4201821a00dc04a87130d5e17d41658df70f9a380c09bc3e1207e04da0eac7cd1cc6380a086c0370a3a075416582010416079408684c1097612d495e812b105a45b41698e0318ea24c2105c0950e26) (q (ReplayFast.packedGroup 6 0x17b450880490ba6289c0278a8700a629341ec80e1060229d42658e990e520b04369868f0c95014e2f0804d0ba601242f4849d00aa17b450885eb14d22974027805b150d013e513827507c2145c4358fff149a3ff4332404d809a013c02985e11bd217842f4849d0bd60da440f405d84e21b7c33986f30dd20ddc867883c809b013402dc96101c1014e2f08e76809f013c2f09102809f17842f68040809b01342f08100809b013c02685e10bd212743db805307c239da029c5e10bd6207a027c5e10bda245a026c5e121fd01262f585e10109006e80a804d004a40c402485070036178417882f51cf649f412688ed009e361407385370455013e818804900363e748c3404d8092006c8188f9d230e178481885cd1e060cc488d847f081a055c939401b8036012693a88128037178400d92750c2d006e56d804d0efa07e400d85e107261c1c4b281250b160122026d031009a0acc16f82a722323b92026d031024a17840298e7b219a31b49498393041e17842e6804d0ac2403c8c38523042a0cc420a90d7009d014e1789000809f141c4568487022a03dc88d91a2809b10e448e404799d200c615c8c62801f003c0268053006247e400384bb085e14742bc85e903da25f40f381e5002e173c03b8047009e02dc4a6404f8062013428e85e90b9e011c2e591f9000e25f456d8ea7002e495403b83850976079c02992cf03ca23f4217857903da13cc175925307fe0cdc05582fb1f6a013c30980a11a36045c44d83c70e720d545a981731bf608cc09b81a8808f00c48fc800712fa013492a85e900a607942fa827b003202ac02340538062001c91b8036809b00c48fc800712fa079c25d842f002e17d402d82df00ba252428f804d0e2e18e405a404d8062001c03b87d923f2005c21784bb12fa079c02d82df00ba252428a81dd1586014c2fb805f0e261c6435786ed103a1f3402684030ce6380c3ac827f0bb602b202ec5cf062e14d4199805d12ee42d42e9805f80a617dc38986af03a9016e018800723f212ec21787d91e2e0bec12f805324fa17f42df871312921abc105400f8062001c217801723f215e428281b70f8e016c38b8f171f86003a02dc031000e47e428287c70bea0aec21784bb01e21424972812703b1001e054805b006214a40578083000e07940f3808908a6014c058801903de09ec02f40b184ca0b8c170918d18a6071c1e94089816200c42e780af01061f64003821f05de02a402d80770bfa1c4c35780c3058a2074165896103c6022458183170721030e041825504220f6c31440b1806202bc04187d9000e087c17982ef04aa02a403b8183239a00e40a080530bfa1c64311881d101a3be44b782bc800f00c404185790a8200c4003896104ca47e4830890d23b614847694083815e00c48fc85790162001c65f822f0746020a058c5f500b6160c01881e5015e02a48fc82f10162058c1258fd2816302bc01881e50af20b8c1708dfd0456394c7a540af80b617d41f280af04ca097c05486170c32016c8e78c530732019c07d8fcf248102be054805b00ee17d48388820815300c42df80a9129100be0178173034502a601885eb00b647e42fa80af082a121202dc0310fb201dc058803100b6001c0f285ed04961f1c26482df23f201dc06a91cf098e11cc03380190151016e01887d900ee016c058c0370161016e16f91cf0062060c2e785f5091e488c061805b08e5030e2f68c0312ca0d82058c9dd0d9102a601880070bea3ebc05481931b76087c0b340af80a6035a054d223100a0842026ccb31aee0902018c04d006206ac17180c281130f041c3405182d634fc0b74031816202bc072804d00ee00c406781930362022406e90bb00a2186483884c9073200e4402881901523f341b940a980aa2e945b988d5176a3a0489a405180ee02c401880dd217615f402680af019e02240d8819301ca17d42db85d30bd617a40288e390bee0bdc38987190e221c6c7e786f10c461ae436b80a90ef2034c5d28b73026a2ed206ec04d015e02c401880cf011206c40c980e500ee17d4048806d015216dc2f585e90bfa38e438987110e361bc435c86d701a62e945db8b73176a42a45d940d381a625c446f8bab1cda2e7a069cd21114e2aba028c5eb05ea0142067c031018702bc0e8406da0d21862018c03105e202bc7e1804d03620b8416a80c30f2245bc7a58fd31fb601b47fd40c3809a02bc058803101120bc47e181b103260b540728077012202a42fe871b0dae01b408280c30abe04cc1658055058a348452240c38bea370c2448bd11c720b2c5048a631ede034a036c04d015e02c404485fd0e361b5c388868b01ca01dc2fa84c3007236e4036848d0326323c0bf8211084634ac27f90eb05960b0c5048e7d14c50226029803908cd01b602680b1015e039403b85f500da057c04487130bfa033c23340898d460374165812b16762c9459c8f5515f900c605880af01ca013403b80890186022c018806d00fa02a4085863b0abe2b642be85f90e261c64351862301ba0b2c32c410b9582014c2fd87130d461b0406e82cb02560b1c59c40dd81ba0152082caa1143e2c9458688850bb237c206eca6d058a03447aa8a448063013417080af01ca01dc01884c5098603740b3810505de001423a8339070e0e4457e82cb14890416305894b1fa5037602680770062) (ReplayFast.packedGroup 6 0x1784241848100de182c25e84bf0a06112430c9011013e026c1e6922d230e014c8458938813f182c22482af0bc2234c090809f027a08b204fd061230d01be04f809109be01ba04fc4810906027c005801d069603ec1999186813f0abc2f0809f027245e2037d1892022178430c806f013e3f248bc406fa022178430c806f079d01d601685e100ea089c93c9245017a05342859189090604f20a6c4e102e902f681880752476120c045807524f2491411385e1017a006c28381b30c32405407885e104260ad440d828f06260f1407b894e817b01d405e414b908e210c41d86ef107101d681880750a0646242f084810c1608a425d802d0279050e0ae8bfe80eb03ec8cf903100ea120c92285e105ae050c28784df029600f419885792111052e2f091871e1e21040a58f8b0241052e8c388410bc203dc0a582a10201052e078918504c1050e00d896880eb120c21780750f9e0cc492285e105ae050c92a8953013e2b6c15a812125dd050e47a918680a7014c967414180a60f0209ec053037504ee0299256826f014c22e403f80a600fa09ac05324cd04ce02981f4825b014c204412580a6242a090c0531239047602986fa822f014c320411580a61ea2089c053049d04360298c028217014c3dd410580a6407a080c05325b501be029806e81ff014c899409780a6025a07dc0531c8103de029925281d3014c2a840e780a61102070c053087903760298d5e81af014c14e40d580a625da069c0532341033e029911e8197014c79140c380a6032a05bc0531c9502d60298a708163014c79340af80a6075a001c053000502b602984fa8157014c7d240a980a63b22050c0531c9d023e02985ca811347b408783f30841020e02985c509cd01de029860c80c72e74587897880bf12dc02d405d80a638e202dc18700ba0e2c02f903100b611fc03183d500ee14a418d832c80ef017c818805b08fe022402e807701060c5c18c8ab7170615e440b89d502962e12041c7d900c6017c818805b08fe1794044805d08a6020c2bc808f13aa496c4c8896b1aa1023e02e838b00be01dc818805b08fe1d6c3ec8089011e2b2c0a58bae811f022402b805d00c60f5402f903100b61794229836d0d3e1a8436a870523bd020e02e838b00c60f5402f903100b611fc19640638106084202dc08300be018c02d808f1749016e02e83d500b6017c044838b0036318c08e8d5880b7017c050819500ba0e2c041805b00ee40c424384c316ce076a050c05300be016c8188083090e130c3a6408f8106016c02f9031239a121a044c08f00be22c404491cd00b5023e050808f0625028603b8874811f017420080830716017c03b808f004a22942bc875b01c63394466408f80be022603188ca8107017c818845300b601dc25f84810906020c43a811b116222fc13885df07c2233c41791f91195020e02f805b097e01dc818848116ce120c0448ab713aa020c5be408981120b2c4d7805d0632022402f80df2062114c6a886b70596197403b8057025a023c07f8a9c811f017c8188481162d022602f805b097e01dc818848116ce28144c88a5f0107015c411405d80b6020c101896100ba03a402f40838106023c0448b60811f017c869805a8113017c0128b6d148240c422988a30852271a041c08300be016c2618d0e8107017c02d8063094615e45b6407780be1df40c34069864e0cbc6d6405f80d2017c1a2406985920b3c50d405f801e2caa02ecb25059629b202dc05b0596371a02dc93105a6286a029c05317862f6c5ef4053978647bc5ef805306c62f5a029c0530c0e08ba029c0530b9a1744541848b17c1014e02d805d0b7a017c2db807705520bd403480530c1216e42e685d10ac210fc222850d171a2f8203bc05b05de2f0402d82f305de01dc5e485cd17a204a40cc407780b60bcc034843b244101a602f805d00b6014c2db85bd055a0bbc8f4405f80ba016c2e68bd305ea0a6c5e58bc5033204745e1405d97a6173415d405380b62f4c17791cf00b62f4c177921500a616dc036918c80b7173415f8bd280a701a4035808f01222f345ee858f17c6159c24d404f84e62f9a024c18900a9009e00b8041004e003c4c480490aea08c4013800f20da013c1fd8be9225e09a40df404f801e17d415f802712f5013610382cf06d501262fa8027001e07f488e84f715e2064485c40278082005c25f91f9005a009c47c833115e601f40b64027804e005c024802d184a05f44a9804d152e3d7a026c5f5000e122c47a8356809312fc7fd4027802e01041188c25000e3c7c01384bf05da025c7fa9215035a027c966807524bd005e0078760800f0134003802d009e17842f680410bd2127400b80490bd62e240cc805301be2e8c5d090c918ae2da2029c04103321b2c16586ad204a2aa2027c5e10bda010400b85eb009a29a43b58a86802f005c00385e1004e0d942178142802f013c00b8006809f001c2f0804f01a210bc697404f8bc2001c01685eb171217a424e85ed0ba6013c5088a75149a2ac44ce404f8a3600b402e842f12450136026800f15c50136003804d085e17847cc404d800e00b42f085ed0bd217ac026849d1712297455e8b910f6e277a026c5ed0083003c08940078bda010400381128093145c28d8bbe808317842f6804d009201041b240498bc201344ce85e9093a015452e85eb14d2))) (q (q (ReplayFast.packedGroup 6 0x19b418883a9072202e2006c0d9009605249438199001a068400a8126801b012c06c80651fe212ec912801f001a49ec283807105f905269438ff1097606d40b491470341012e0259287036a0472025c4bb0096143a059cc6713de304a025c0d9250e06647f882eb09e60574912914723760084785884f0246316c0cc8123053603646318c13037230c405983b7029205c40258efe82bb036494388db033104be6e984951a51022e097808a819b3754624836706ba375c6e5847d21f2033444a8854819b31240668e4d10a103360668d4502ba276420c819902463352066cdd91b9e14240ae89d9081a10640cc808b19aa125408c8d2d019a34120aec48b0c22180a0adc1850c5d013602680178bd21854045858b002d055e24884c682ab124474a405b8956016a0a9c4ad00b50536257805a829712c402d41418972016a097c4b500b504561fa805a80e70ed40394103801649f207ac00b11b1025e081812e80ff11840cc407787b202ea026c36f06ee04b2005c00b16ad006609580e50f4a01f2005c00b004a040a005c14104d20064005810280333fd41fd400b828209a42ba92c90016006403b8eeb02ee025c0e681c100b61d84944804d1d9e2bac3778ae28017006403b81410bda08c49088115012e09a40e68603038202347ea870d21c20b5400540778282073411a40198aea01da005c00b003203d40dc87310f2e0c4a03bc077097201fa0a1c27b0a4e023a0a0c219020504fe05080a6827b139402d4139859602ea081c7d90249025e01687d9012e040a002c00503e504be0029102825b001424e4125800a28ea08ec0050cc9044e00289d2821f00144894109800a22f2082c00511c9040e0028d6c81df00143e140e5800a2c8205ec00514d102ee0028a4c817300144ae40a3800a289a04fc005142102560028a5c80fb00145824059800a2d22022c0051629010600289ba806f00144ce4027800a016200bc1410705003e1f7805a800b001400b8027001e10bc0fe40278082025438c8623004e003c01c800500fa011401b82c9059e056c578407d800a04240134037804e00e40078041000a00dc0228af10082025438c8623001e2bbc03e82cb1452412c51a407d95da412c5704005801e00145754045898215dc2fa8329006e248426c401380a204aa002c4d1012a1c4c36e8045080a00142e4802703ba170400983ef023a016c02285f500fa3b3c1ba82bf1b9d0016020809f000a025438986dd008a13340f0911c813f025438986dd0a660c5c0138fed000a028c296928f0f0500160098005008a025438986dd03ba1012022c09f01ca025438986dd002600140ee8fed008902de7be805a815324dc047409f8026013203ec013000901163928b008027027c26880950e26011400982cb163a00e40548b11063a4602009c09f05a6134404a87130de2146436e8fed03ba1f7418b856f0fd2011403e892d002624ba03ec2cb013d011604f84d1012a1c4c37886dd00fa011428c87dd1fda0b3c18b81dd0ade0b2c0078928808b027c26880950e26133c26880950e261abc3c68045013e03641658b11015202dc7be407d85a6027a022c09f0596027c26880950e26011406c852d03c2009c00989ad00fa011406c84d1013e025438985190a5a016c38885d707d202ea03ec09f09a20254389804501b202a4296404589a20254389809f0dba01f40f080b9013e01f40f08027008a26dc28c809f03c2134400989ad07be027c26880950e22175c05dc27d0c3d01f626880950e26027c0138777098215ec03e80bb02da0ec400f8317247e07748c040bb80fa130436e857b01b214b41d883170fba02a205cc3170fba26da05bc317230102a60f089b6813f003c26880950e261b7405181dd0de2034428c87dd062e15bc3b04093820a016a045c4a900b5021e1ce805a80d301a4959407b80863c2203acd251a4e08146094051885e00b425f805100ea01740da82bb00f63af423180ef0a2602a4002881b04c206640f989d124d6212a03dc051044602da03ac4bf1d6e01c6111807680a312fc7f081b51b5205ac14680710072043c028928705762afc0cc4051836a12fc6d4816b18363f84028915909aa01ec8c68ebd05320b74089810a80e300b402e84bf036a04b400283311fc205ac146819911ba25d46e286f9053e03bc14d80711d7a135404940538bfe224a01dc3cd024100b68188481005a210492a8eed025e014c240802d1082495423a834a805b00ec0298509015200b424085e1090604948fc809e8077120c029803b097e04b201dc053090601d411280a90076087c10e84bd0a063ed404586930bc218642418053004a461c42a80cb1d5a18ac46c407580a600b424085e10906049403a9187010e0aac08181fe80eb014c01684810bc2120c0928075013f461c043c331008623e425e857b075901d624180f100a600b424085e1024a0b6c8c38535109e253c422807511b608e41df91371a223d0464b4075890217848a58c2501fd014e029806f897a03ea029d0310902120c03a8053017202ec045808700de2104776834b1e1e065c0108ddf013e12fc68f409f890600b409f802d00b6050c1d5897516c6052a037d03100ea014c2408483017202ec1328269010e461c198908b1cbe46740cb842f0486043c11c894f1092211444b857f1171014e8188075005a) (ReplayFast.packedGroup 6 0x62492d8a5b00ae007c542802512c2259c3b88036804b0014818848100aa00040c486b70cba258400290310902015400083db0236114c0018024803f0014818848100aa00041ed800314b60c7400f86b30dc20cf2012c9671222066c098401f800a40c4229800308163b540498848800300143be8005006a40c4000843f086e00ec4ca8025003e265a012c00501a240c42408055006a00ec4ca802524b6000437c8003131a10ec21b811b08a615fc28d91970ad21bf41b786af02961dc476a802f01d900ee00086f901a200140018035131a0c748188001087610dc08d845320821f741f186e300b61ad40a091ab11cd00d6811811a803f430c2ad40018236408c08d8001003d00be001898d063a0c644ca89611315007e6ac902d18c50006017801f02b2057c002801f0362051c2f2877d0c06345464d8d37130a158c17a8de51b6e0a1c0008d9b03a63692017c0470235007e08d9023000603c40768ce88037047c02a4003800a40c402282b30072014c00f803b25aa446c08884150bfe103409f8f010fb2106494382eb006a000c00d8261044600ba00dc01b000900be46d8313114a34ec4c78797005e345201ac00520620114159803900a6007c01d92d52236044420a85ff081a04fc20c8035250e097c476806104c1014e00290310076103402285ff0566034c01c818d082a106407d91f9003601ec11c881b05de097c0814045800a011401dc0052062014c8c38005007600e43be81208077071c8c34035800a40c401c80350efa01042ff803b013604848c3403b800a40c402085ff0efa00d402c870b00ca00ec0d280679c0a0d64631403b800a01643859031008217fc3be80350075019662a8df306ba00ec6f64061815e23f201dc0391c9a00ec09a81211e160d3c04e8007009a04048ac80a880b30014020877d006a00e47e78c911082461a026c0b31a620d8c0824041a02a001201ac00509863c042bc805d000a40c4261840d009a17fc09f8035008200e43be805880bf0f6c4d340599e0604ec03c8227021625544a34035800a010402c82fb006a258400d4035800a016401a9031009a17fc206877d01a60104261803916ce4a1c09f8d6900be414c0304041800a0134818841909860bd4020405f80be496a030c00520623c0c88d804d0bfe1df420680d50285017e18990f9003204241ed88f680b30014818804d0bfe10343be80d30072130c5b3841905de0bc40308239103614dc03d4035800a40c402685ff081a1df401c90f909862d9c20c9287006a00944b090cd0c2e006c3d182fa806b346c069803918b601640568c3117fe30344558c631896029c05f8ad1076e05ec11e8c2707ba070c01a81c5067e07aa02ccd1b18b630c45ff8c0d1156318c6258c35017e2b441db817b047a0f740e581c30c420d0c0fb404d800a011601c900121f22152020c22302dd00de02f8f0080571a6c3c74027840a0c4a00cc02b1a21005e6cd835d1b31005603380cc801f3934003c00f0115001608e805d0032043c00a8007084a010427981250032002c0cc808509120b2c05d8077012a001404984cb1d32041c160809f05be378a002c579000a2a540134007812e006402280190596009c092804d0f8e027c72b857d0082047404a800b002a13cc03b80ef0176001c096851b0db200da003c1250082001c30c82e105c6395c2be863b231a019400b8059000a47748fc8ea71fa5016618f8058802f1f1c08a8141002d01661ba83951ee243da026c041012a002c00a84f300ee02ec264813d0172009a020c01900720104022c2cb0179010600c810f003204e402286fd0d1a01040cc801905960054230812509e60064005836500ee3484394819309921f1c04f82751cfa0b542cc40458082005409284c30332118400c800b0de2011400782cb06ca1ca4264802701161f1c026404183321b5431186d30d1e005400c800b05960d9401387f700160d9409280190afa010432782d50d76027a022c6c1002a132c3378026808315f42bf80ff0c2d00560928041002a0152020c2cb0033049400a80a300fa002c02c802702560f6408e8041025a057428d857f0d661b540cc807f008a00e4072801908c2003c2b4872906de1324045407f81be11b484e8785028247e4002404180fa0474095807f007201140058059014601040898005018e0512089c5e923f20504234896b029101fe2f4802700fa0474005805902560f6405180e5022600140208cdb0dba01fc368411381ca04ac8fc91cd0282044c73a415d8c46465c0964149863211a476a406d80da18ba097c40f02b2022404541278b8e170c2ae83cd0c5502e61ba80b8821349ac02341059a6e385424a8e0c81ff17a409640db8bda36b4047407780aa01dc1b240cd80d60532032c0651ae9031e06f819881730c6478e8f5d072902260978dcc809f031c8e0404b99c633b424a8cb6802b014408e400d802a00340168108803f15e40274015897e06d428780d919c206d425f816924ba03640da88db084500363ec84bb001a143c943819901b2012c0a481051fe212ec0d7801f011202e400a83d7194502e606c801f1c6648a200fc04b0199005600a80ba801b03640258149250e3fc40cc800d036e06bc77983a10b82171407f8126802b036c05c400d81b212ec943804b0292003491c8015019a108200ac397081a)) (q (ReplayFast.packedGroup 6 0x34003833111f204f40178033225e00142628054801f00340008039000e23e41988115060e10dc017803d00ba000401c800d000e47c4019800b000a00ac004874108b500368c3800b8082000421c854d01c20a3c0284007808200040068535019e44bc00a81550086004c8ce80e7001e001c21a84330022014402580b300360a5408c8017004e36da003c0410002003429a80cf225e00540aa919d01ce14dc021800f007200140058035050a0284058810d051e0a4403291f9045601441928045000e055c46d8d91199a01d40a388a50182369200ac041027a0454024401380d601641828389022a036a008c0191819001e002800b062626f40188006801f0034000800b0102021c0f38cf5010600440078c4d0a3a0372007c041001633d400681e7010200040438077007200d4038810308720a3c8c3832501950036005800d010e01e42bc8cf5247d003601a857919ea092c1144001800a00042434009800a00ac078800911b6003a004c01d1989000600a8009004a0014005840d08321054010800d00ce206c3cb807b00ee021c03c801f1a76263c03f815101d6078402f83290026018c3d18545000100860208009082a10642068015004a002c01a802100b600ec0278eed026601bc40d4021808200140058295052e206c03d801f1a76236c01640158082002401a8021081a105409f80692566023400a828f009d00860028486803b001403f8bcf00bd00460208035022e00dc0334009808200142438025001600d48c38e4d00c23e2c029834b01ee008c01082ff07e20c3c14782910012036420b9235000e013440d806f00f20174027898f114a00a4039805718b90026020918700c2014c1a58023006a03dc148869d07e20a3c6588011003a002c05b8009009e182c037915d007d014e2c583cb00a5013e002804e80cf010414a81330075013e0368050805f02140aa402d861a01fa00dc0b306ba37fc70484951a69004e017900e800f004c016801300ce00e4001801b00fa33a420c840f082e18b405a8037000e171c0648127041a024c026c381014d001e01c8e4d015603dc0478f0b0122026c0038a59009e0132033cce90112022c0028089090e004c3168439086a000c2a6804980a20a3c0584037852203a200dc01300fa00dc0098ce900ce3e7400d834f086a0d3404e80d7013618e421f807d000602542e3804905610256009801b069e00e41a6809d01ae01f40618faf012735ec809802480373ac40108011060603cc00d800701360554026406780ce37cc20c8ddf00ce37cc20c917b0066258410a408b826e4992044c013005b01f401b4005805a0012043c2af0009000600080a4810b05dc002408180023f5a03fc001033d01f6000893a80f7000446b40798002494203bc001120901c607a800480df000404c40658002483a030c8410009017e000890280b743340024059a0f6001202ac00120c9014e808800480a3204c0024049800203f2023d03100090116000874a807739ec00240378c02001201ac5e7000900be2f18004805700040de40258002447200fc07102dd004e009842280370d441a680391bbd004e00f80131c9a2152009c0050026350400d8ca30102058401284830a0e07240448152804b000400f80131a82006c651808102c2121c0de84a5081e04bc0ac815b0299007e0028605007242b200dc005003600e4302801f1ba211c423b9134803f03e400dc0131a82370c7c480048027311409481232532374466888bb018a4bbc772843f1c9a451c8f680890136021c6ef834a801f00041fb811a801b00e444a800e80070ad4000c7d900020b4c006800306760002001c05100ba1f640128005001a0104159800125a2007c35b86890d5a00ac009800d0002000c1388035226a006c216802f176d00d60028013003e1adc34486ad0056003402082b3000600dc0178579008a038c01a402f801a000406f8e01059607748fc8579032e05041f1802f168100de009802b000600dc02b831907aa0cc46274037805600340018b8f00060c6c1ea832c806b00d40f88b92806b004c02b83d5185d007e015801f001a00040018447162500ae3ec8001001a442a009c00d0fb2496a006c0010596053c01580130006003401b91348057004c00192c1000100360378013000600ac44f83d7001a000c02880f119d100ae037800d0026000c02880f1041233a41eb89c48027000400980df0049004e00082cb05a600940158013006a014401d4045800a010415980030eb500ee095803787b6408a01ac00301e20822009c013006a23ac02e89a88027004c4754035806a15e41ec8037012623aa01bc579000242741f186b30d5a1adc35486891c0200bc0ee8541032e0c5c1ca89f6806b001402082b3133d00ae002803700a2017400080252062114c01a903f0056000c198805f116e37ca015c00500ba014435986e120620004229802b17ea408a01bc005000240c42298025006a40fc35986e105a60104159803704e223a4015891e806b000416585b3006a00de002800105a60b2c81884530e1e1e3c49a4035800a16bc818845300a2017409583db204626a47d489b2805f00047009021204900961868000803f0b2c000c00500060004818802d090d000600f857b000a007c8188481000215d4024401f8fb20014818848100aa00041ed811b0006) (ReplayFast.packedGroup 1 0x1040018047000a0104000843b052e0142002c0010072003400380350016003c22891f100660014008802b001208e2008c0010072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25587 : (runProg 6 (evenMask 217) (s25587,get4 s25587 0) p25587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h68 h76 h84 h86 h90 h93 h100 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25587 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4412 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,(R Z5317 u90 90),Z971,Z971⟩,⟨Z2136,(R Z6749 u68 68),Z2136,Z2136⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7823 u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4818 u76 76) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1305 30),(R Z5403 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2274,Z6938,Z2274,Z2274⟩,Z3547⟩,⟨⟨Z514,(R Z4941 u90 90),Z514,Z514⟩,⟨(R u1 Z1663 1),(R (R Z5538 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7252 u28 28) u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3829⟩,⟨⟨(R u71 Z736 71),(R Z5052 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1919,Z5759,Z1919,Z1919⟩,⟨Z2828,(R (R Z7566 u52 52) u116 116),Z2828,Z2828⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1115 86),(R (R Z5335 u90 90) u93 93),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2187,(R (R (R Z6791 u52 52) u68 68) u116 116),Z2187,Z2187⟩,Z3326⟩,⟨⟨Z334,(R Z4850 u76 76),Z334,Z334⟩,⟨Z1378,(R Z5425 u93 93),Z1378,Z1378⟩,⟨Z2322,Z7038,Z2322,Z2322⟩,Z3658⟩,⟨⟨Z555,Z4961,Z555,Z555⟩,⟨Z1730,(R Z5557 u93 93),Z1730,Z1730⟩,⟨(R u121 Z2542 121),Z7301,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3868⟩,⟨⟨Z777,(R Z5093 u84 84),Z777,Z777⟩,⟨Z1957,Z5805,Z1957,Z1957⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7632 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4744 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R Z5365 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2225,(R (R Z6841 u28 28) u68 68),Z2225,Z2225⟩,Z3385⟩,⟨⟨(R u1 Z392 1),(R Z4869 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1450 30),Z5475,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2391 126),(R Z7077 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3735⟩,⟨⟨(R Z649 u93 93),Z4982,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u36 Z1771 36),(R Z5578 u93 93),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2612 u116 116),(R (R Z7448 u28 28) u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z3998 u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z5120 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1995 7),(R (R Z5990 u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z7742 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4790 u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1212 86),(R Z5383 u90 90),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2249,(R (R Z6875 u68 68) u104 104),Z2249,Z2249⟩,Z3446⟩,⟨⟨Z459,(R (R Z4894 u76 76) u117 117),Z459,Z459⟩,⟨(R u127 Z1588 127),(R Z5510 u93 93),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2437 127),(R Z7158 u104 104),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3780⟩,⟨⟨Z691,Z5015,Z691,Z691⟩,⟨(R u36 Z1829 36),Z5709,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2663 u116 116),(R Z7496 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4058 u90 90)⟩,⟨⟨Z879,(R Z5157 u84 84),Z879,Z879⟩,⟨(R u57 Z2086 57),(R (R Z6694 u52 52) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7780 u52 52) u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4518,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5321 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6759 u68 68) u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R (R Z7830 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R (R Z5408 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2291 u76 76),(R Z6949 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3570⟩,⟨⟨Z535,(R Z4945 u90 90),Z535,Z535⟩,⟨(R u65 Z1695 65),(R Z5543 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2493,(R Z7267 u104 104),Z2493,Z2493⟩,Z3835⟩,⟨⟨(R u71 Z745 71),(R (R Z5075 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1923 u117 117),Z5766,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u127 Z2860 127),(R Z7591 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4710 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5341 u90 90),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2207,(R (R Z6808 u28 28) u68 68),Z2207,Z2207⟩,Z3351⟩,⟨⟨(R u7 Z338 7),(R Z4854 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,(R Z5429 u93 93),Z1389,Z1389⟩,⟨(R Z2342 u125 125),(R Z7048 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3675⟩,⟨⟨Z564,(R Z4966 u93 93),Z564,Z564⟩,⟨Z1755,(R Z5563 u93 93),Z1755,Z1755⟩,⟨Z2560,(R (R Z7357 u28 28) u104 104),Z2560,Z2560⟩,(R Z3903 u84 84)⟩,⟨⟨Z783,(R (R Z5104 u84 84) u93 93),Z783,Z783⟩,⟨(R Z1972 u104 104),(R Z5819 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2939 57),(R Z7691 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4748 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5369 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2237,(R (R (R (R Z6846 u28 28) u52 52) u68 68) u116 116),Z2237,Z2237⟩,Z3413⟩,⟨⟨(R u65 Z421 65),(R Z4874 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5481,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2401,(R (R Z7105 u52 52) u116 116),Z2401,Z2401⟩,Z3754⟩,⟨⟨Z653,Z4986,Z653,Z653⟩,⟨Z1808,(R Z5584 u93 93),Z1808,Z1808⟩,⟨(R Z2635 u52 52),Z7461,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5141 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2019 71),(R Z6310 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z7750 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4318⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4794 u76 76) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1224 86),(R Z5388 u90 90),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u36 Z2253 36),(R (R (R Z6883 u52 52) u68 68) u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3471⟩,⟨⟨Z473,(R Z4906 u84 84),Z473,Z473⟩,⟨(R Z1600 u93 93),(R Z5514 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u127 Z2441 127),(R (R (R Z7165 u52 52) u104 104) u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3786⟩,⟨⟨(R Z701 u94 94),Z5019,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5723,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7520 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4068 u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5165 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R Z6716 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7798 u104 104),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4534,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5325 u90 90),Z1023,Z1023⟩,⟨Z2167,(R (R Z6769 u28 28) u68 68),Z2167,Z2167⟩,⟨(R u127 Z3255 127),(R (R Z7840 u52 52) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4830 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,(R (R Z5413 u90 90) u117 117),Z1369,Z1369⟩,⟨Z2295,(R Z6995 u28 28),Z2295,Z2295⟩,Z3579⟩,⟨⟨(R Z543 u76 76),(R Z4949 u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z7276 u52 52) u116 116),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3858⟩,⟨⟨(R u71 Z751 71),(R (R Z5080 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1931,Z5777,Z1931,Z1931⟩,⟨Z2878,(R (R Z7603 u52 52) u116 116),Z2878,Z2878⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4735 u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5345 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2213,(R (R (R Z6816 u52 52) u68 68) u116 116),Z2213,Z2213⟩,Z3357⟩,⟨⟨(R u7 Z342 7),(R Z4860 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1393,(R Z5460 u117 117),Z1393,Z1393⟩,⟨(R Z2347 u125 125),Z7061,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3710⟩,⟨⟨(R Z572 u28 28),(R Z4971 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1759 u100 100),(R (R Z5568 u93 93) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7375 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z3976 u76 76)⟩,⟨⟨Z798,(R (R Z5108 u84 84) u93 93),Z798,Z798⟩,⟨(R Z1976 u104 104),Z5830,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2946 57),(R Z7707 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4755 u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5374 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2241,(R Z6859 u68 68),Z2241,Z2241⟩,Z3424⟩,⟨⟨(R u65 Z428 65),(R Z4880 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5489,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2426 u63 63),(R (R Z7132 u28 28) u104 104),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3759⟩,⟨⟨Z663,Z5002,Z663,Z663⟩,⟨(R Z1816 u100 100),Z5615,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2655,Z7470,Z2655,Z2655⟩,(R Z4022 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5146 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z2035 36),(R Z6554 u28 28),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7759 u28 28) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4334⟩⟩,⟨⟨⟨Z269,(R Z4803 u76 76),Z269,Z269⟩,⟨(R u57 Z1239 57),(R (R Z5393 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2257 36),(R (R Z6899 u52 52) u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3501⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4911 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1638,(R Z5518 u93 93),Z1638,Z1638⟩,⟨Z2449,Z7198,Z2449,Z2449⟩,Z3803⟩,⟨⟨(R u7 Z707 7),Z5033,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1874,(R Z5728 u117 117),Z1874,Z1874⟩,⟨(R u126 Z2809 126),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4084⟩,⟨⟨Z926,(R Z5176 u84 84),Z926,Z926⟩,⟨(R u121 Z2117 121),(R Z6732 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z7808 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1103 86),(R (R Z5331 u90 90) u93 93),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2177,(R Z6786 u68 68),Z2177,Z2177⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7851 u52 52) u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4834 u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1374,(R Z5421 u93 93),Z1374,Z1374⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7025 u52 52) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3620⟩,⟨⟨Z548,Z4956,Z548,Z548⟩,⟨(R u36 Z1723 36),(R Z5552 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2512 57),(R (R Z7290 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3862⟩,⟨⟨Z770,(R (R (R Z5084 u84 84) u90 90) u117 117),Z770,Z770⟩,⟨(R (R Z1949 u46 46) u54 54),Z5797,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7616 u52 52) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4740 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5349 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,(R Z6831 u68 68),Z2220,Z2220⟩,Z3376⟩,⟨⟨(R u71 Z363 71),(R (R Z4864 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5466,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2384 126),(R Z7072 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3716⟩,⟨⟨Z629,(R (R Z4975 u93 93) u117 117),Z629,Z629⟩,⟨Z1763,(R (R Z5573 u93 93) u117 117),Z1763,Z1763⟩,⟨(R Z2607 u116 116),(R (R Z7393 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z3990 u76 76)⟩,⟨⟨(R Z805 u76 76),(R (R Z5112 u84 84) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1986 7),Z5845,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z7735 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4785 u76 76) u90 90) u93 93),Z162,Z162⟩,⟨Z1200,(R (R Z5378 u90 90) u117 117),Z1200,Z1200⟩,⟨Z2245,(R Z6865 u68 68),Z2245,Z2245⟩,Z3430⟩,⟨⟨Z440,(R (R Z4885 u76 76) u117 117),Z440,Z440⟩,⟨Z1574,Z5494,Z1574,Z1574⟩,⟨Z2431,(R (R Z7150 u52 52) u116 116),Z2431,Z2431⟩,Z3763⟩,⟨⟨Z679,(R Z5008 u117 117),Z679,Z679⟩,⟨(R u36 Z1822 36),Z5632,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2659,(R (R (R Z7481 u52 52) u104 104) u116 116),Z2659,Z2659⟩,(R Z4038 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5151 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2044,(R Z6634 u104 104),Z2044,Z2044⟩,⟨(R u57 Z3022 57),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4350⟩⟩,⟨⟨⟨(R u86 Z290 86),(R (R Z4813 u76 76) u93 93),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u121 Z1277 121),(R Z5398 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,Z6925,Z2261,Z2261⟩,Z3519⟩,⟨⟨Z493,(R Z4919 u84 84),Z493,Z493⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5534 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2463,(R Z7217 u28 28),Z2463,Z2463⟩,Z3823⟩,⟨⟨(R u7 Z719 7),Z5039,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1893,Z5741,Z1893,Z1893⟩,⟨(R u126 (R u86 Z2816 86) 126),(R (R Z7550 u52 52) u116 116),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z964 u84 84),(R (R Z5188 u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2125 121),(R Z6741 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7817 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4403 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4415 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R Z5318 u90 90),Z973,Z973⟩,⟨Z2145,(R (R Z6754 u28 28) u68 68),Z2145,Z2145⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7824 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4819 u76 76) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5404 u90 90) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2280,Z6939,Z2280,Z2280⟩,Z3564⟩,⟨⟨Z515,(R Z4942 u90 90),Z515,Z515⟩,⟨(R u65 Z1689 65),(R Z5539 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,(R Z7253 u28 28),Z2481,Z2481⟩,Z3830⟩,⟨⟨(R u71 Z739 71),Z5054,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1920 u117 117),Z5762,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2829,(R Z7578 u28 28),Z2829,Z2829⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4696 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1118 86),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2188,(R (R Z6796 u28 28) u68 68),Z2188,Z2188⟩,Z3335⟩,⟨⟨(R u7 Z335 7),(R Z4851 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R Z5426 u93 93),Z1379,Z1379⟩,⟨Z2332,(R Z7043 u28 28),Z2332,Z2332⟩,Z3661⟩,⟨⟨Z557,(R Z4962 u117 117),Z557,Z557⟩,⟨Z1743,(R Z5559 u93 93),Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z7302 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3875⟩,⟨⟨Z779,(R Z5094 u84 84),Z779,Z779⟩,⟨Z1968,(R Z5812 u117 117),Z1968,Z1968⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R (R Z7650 u28 28) u52 52) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4745 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z5366 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2228,(R (R Z6842 u28 28) u68 68),Z2228,Z2228⟩,Z3386⟩,⟨⟨(R u1 Z398 1),(R Z4870 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1453 30),Z5476,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u126 Z2393 126),Z7078,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3737⟩,⟨⟨(R Z650 u93 93),Z4983,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u36 Z1773 36),(R Z5579 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2613,(R Z7449 u28 28),Z2613,Z2613⟩,(R Z3999 u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z5125 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1997 7),(R (R (R Z6022 u52 52) u68 68) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4791 u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1217,(R Z5384 u90 90),Z1217,Z1217⟩,⟨(R u36 Z2250 36),(R (R (R (R Z6876 u52 52) u68 68) u104 104) u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3447⟩,⟨⟨Z460,(R (R Z4899 u76 76) u117 117),Z460,Z460⟩,⟨(R u127 Z1589 127),(R Z5511 u93 93),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2438,(R (R Z7161 u52 52) u116 116),Z2438,Z2438⟩,Z3782⟩,⟨⟨Z693,Z5016,Z693,Z693⟩,⟨(R u36 Z1831 36),Z5715,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2664 u116 116),(R (R Z7499 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4059 u90 90)⟩,⟨⟨(R Z885 u22 22),(R Z5158 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u57 Z2089 57),(R (R Z6710 u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z7787 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5322 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6760 u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R Z7834 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4823 u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z5409 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6957 u52 52) u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3572⟩,⟨⟨Z538,(R Z4946 u90 90),Z538,Z538⟩,⟨(R u65 Z1698 65),(R Z5544 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z7270 u52 52) u116 116),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3837⟩,⟨⟨(R u71 Z746 71),(R (R Z5077 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1924,Z5768,Z1924,Z1924⟩,⟨(R u127 Z2868 127),(R Z7593 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4711 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5342 u90 90),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2209,(R Z6810 u68 68),Z2209,Z2209⟩,Z3352⟩,⟨⟨(R u7 Z339 7),(R Z4856 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,Z5454,Z1390,Z1390⟩,⟨(R Z2344 u125 125),Z7049,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3677⟩,⟨⟨(R Z569 u28 28),(R Z4968 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1756,(R Z5564 u93 93),Z1756,Z1756⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7358 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z3918 u93 93)⟩,⟨⟨Z787,(R (R Z5105 u84 84) u93 93),Z787,Z787⟩,⟨(R Z1973 u104 104),Z5825,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2940 57),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4279 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5370 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2238,(R (R (R Z6854 u52 52) u68 68) u116 116),Z2238,Z2238⟩,Z3415⟩,⟨⟨(R u65 Z422 65),(R Z4877 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5485,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2402,(R Z7123 u104 104),Z2402,Z2402⟩,Z3756⟩,⟨⟨Z654,(R Z4987 u117 117),Z654,Z654⟩,⟨(R Z1813 u100 100),Z5598,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2637 u52 52),(R Z7463 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4014 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5142 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2021 71),(R (R Z6342 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z7752 u28 28) u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4328⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1228,(R Z5390 u90 90),Z1228,Z1228⟩,⟨Z2254,(R Z6891 u28 28),Z2254,Z2254⟩,Z3472⟩,⟨⟨Z484,(R (R Z4907 u84 84) u93 93),Z484,Z484⟩,⟨Z1606,(R Z5515 u93 93),Z1606,Z1606⟩,⟨(R u127 Z2443 127),(R (R Z7168 u52 52) u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3787⟩,⟨⟨(R Z702 u94 94),Z5022,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5725,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7523 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4071⟩,⟨⟨Z917,(R Z5167 u84 84),Z917,Z917⟩,⟨(R u57 Z2099 57),(R Z6725 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7799,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R Z4387 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4539 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1044 u22 22),(R (R Z5327 u90 90) u93 93),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2171,(R (R (R Z6777 u52 52) u68 68) u116 116),Z2171,Z2171⟩,⟨(R u127 Z3257 127),(R (R (R Z7844 u52 52) u104 104) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4831 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1370,(R Z5415 u90 90),Z1370,Z1370⟩,⟨Z2306,(R (R Z6996 u28 28) u104 104),Z2306,Z2306⟩,Z3610⟩,⟨⟨(R Z544 u76 76),(R Z4950 u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5548 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z7281 u52 52) u116 116),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3859⟩,⟨⟨Z758,(R (R Z5081 u84 84) u90 90),Z758,Z758⟩,⟨Z1937,Z5780,Z1937,Z1937⟩,⟨Z2888,Z7605,Z2888,Z2888⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4736 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5346 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2216,(R (R Z6819 u28 28) u68 68),Z2216,Z2216⟩,Z3372⟩,⟨⟨(R u7 Z343 7),(R Z4861 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1427,Z5462,Z1427,Z1427⟩,⟨(R u126 Z2377 126),Z7062,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3712⟩,⟨⟨Z599,(R Z4972 u93 93),Z599,Z599⟩,⟨(R Z1760 u100 100),(R Z5569 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7378 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z799,(R (R Z5109 u84 84) u93 93),Z799,Z799⟩,⟨Z1977,Z5838,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z7713 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4758 u76 76) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5375 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,(R Z6860 u68 68),Z2242,Z2242⟩,Z3425⟩,⟨⟨(R u65 Z430 65),(R Z4881 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5490 u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2428,(R Z7133 u28 28),Z2428,Z2428⟩,Z3760⟩,⟨⟨(R u30 Z664 30),Z5004,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1817,Z5619,Z1817,Z1817⟩,⟨Z2656,(R (R Z7472 u52 52) u116 116),Z2656,Z2656⟩,(R Z4024 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5148 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z2036 36),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3018,(R (R Z7760 u28 28) u104 104),Z3018,Z3018⟩,Z4340⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4804 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u57 Z1242 57),(R Z5394 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,(R (R Z6915 u52 52) u116 116),Z2258,Z2258⟩,Z3505⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4913 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1640,(R Z5519 u93 93),Z1640,Z1640⟩,⟨Z2454,(R (R Z7200 u52 52) u116 116),Z2454,Z2454⟩,Z3805⟩,⟨⟨(R u7 Z710 7),Z5034,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1877,Z5732,Z1877,Z1877⟩,⟨(R u126 Z2812 126),(R Z7530 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4091⟩,⟨⟨Z938,(R Z5178 u84 84),Z938,Z938⟩,⟨(R u121 Z2119 121),(R Z6733 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),(R (R (R Z7810 u52 52) u104 104) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1106 86),(R (R Z5332 u90 90) u93 93),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z2183,(R Z6787 u68 68),Z2183,Z2183⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z331 71),(R Z4835 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R Z5422 u93 93),Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z7029 u52 52) u104 104) u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3645⟩,⟨⟨Z550,Z4958,Z550,Z550⟩,⟨(R u36 Z1724 36),(R Z5553 u93 93),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2518 57),(R Z7297 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3863⟩,⟨⟨Z771,(R (R Z5085 u84 84) u90 90),Z771,Z771⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5798 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7625 u52 52) u104 104) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4741 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R Z5350 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2222,(R Z6832 u68 68),Z2222,Z2222⟩,Z3378⟩,⟨⟨(R u71 Z368 71),(R Z4865 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5469 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z7074,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3718⟩,⟨⟨Z632,(R Z4976 u93 93),Z632,Z632⟩,⟨(R Z1764 u100 100),(R Z5574 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2608 u116 116),(R (R Z7409 u52 52) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R Z806 u76 76),(R (R Z5113 u84 84) u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1987 7),Z5850,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z7737 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4298 u90 90) u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z4786 u76 76) u90 90),Z194,Z194⟩,⟨Z1201,(R Z5379 u90 90),Z1201,Z1201⟩,⟨Z2246,(R (R (R Z6867 u52 52) u68 68) u116 116),Z2246,Z2246⟩,Z3437⟩,⟨⟨Z452,(R Z4886 u76 76),Z452,Z452⟩,⟨(R Z1579 u63 63),(R Z5495 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2433 127),(R Z7153 u104 104),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3775⟩,⟨⟨Z680,Z5009,Z680,Z680⟩,⟨(R u36 Z1823 36),Z5633,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2660 u116 116),(R (R Z7484 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5152 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z2047 36),(R (R Z6646 u52 52) u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3032 57),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u86 Z292 86),(R (R Z4815 u76 76) u93 93),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5399 u90 90) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u36 Z2262 36),Z6926,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3521⟩,⟨⟨Z496,(R Z4937 u90 90),Z496,Z496⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5535 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2472,(R (R Z7225 u52 52) u116 116),Z2472,Z2472⟩,Z3826⟩,⟨⟨(R u7 Z722 7),Z5040,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1898,Z5750,Z1898,Z1898⟩,⟨(R u126 (R u86 Z2818 86) 126),(R (R (R Z7559 u52 52) u104 104) u116 116),(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z966 u84 84),(R (R Z5313 u90 90) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2126 121),(R (R Z6743 u68 68) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7818 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4404 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4434,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R Z5319 u90 90),Z976,Z976⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6756 u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R (R (R Z7825 u52 52) u104 104) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4820 u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,(R Z5405 u90 90),Z1341,Z1341⟩,⟨(R Z2289 u100 100),Z6940,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3568⟩,⟨⟨Z518,(R Z4943 u90 90),Z518,Z518⟩,⟨(R u65 Z1692 65),(R Z5540 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2484,Z2484⟩,Z3831⟩,⟨⟨(R u71 Z740 71),(R (R Z5073 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1921 u117 117),Z5763,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u127 Z2856 127),(R (R Z7586 u52 52) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4698,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1121 86),(R (R Z5337 u90 90) u93 93),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2189,(R Z6798 u68 68),Z2189,Z2189⟩,Z3337⟩,⟨⟨(R u7 Z336 7),(R Z4852 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1386,(R (R Z5427 u93 93) u117 117),Z1386,Z1386⟩,⟨Z2334,Z7045,Z2334,Z2334⟩,Z3671⟩,⟨⟨Z559,Z4963,Z559,Z559⟩,⟨Z1744,(R Z5560 u93 93),Z1744,Z1744⟩,⟨(R u121 Z2548 121),(R (R Z7330 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3881⟩,⟨⟨Z780,(R Z5095 u84 84),Z780,Z780⟩,⟨Z1969,Z5817,Z1969,Z1969⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z7680 u52 52) u104 104) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4746 u76 76),Z88,Z88⟩,⟨(R u71 Z1163 71),(R Z5367 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2233,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2233,Z2233⟩,Z3388⟩,⟨⟨(R u65 Z415 65),(R Z4871 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1455 30),(R Z5477 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2394 126),(R (R Z7080 u52 52) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3738⟩,⟨⟨(R Z651 u93 93),Z4984,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1791,(R (R Z5581 u93 93) u117 117),Z1791,Z1791⟩,⟨Z2632,(R (R (R Z7451 u28 28) u52 52) u116 116),Z2632,Z2632⟩,(R Z4006 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5138 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2016 71),(R (R Z6226 u52 52) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4792 u76 76) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1222 86),(R (R Z5386 u90 90) u117 117),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u36 Z2251 36),(R (R (R Z6879 u52 52) u68 68) u116 116),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3469⟩,⟨⟨Z461,(R Z4901 u76 76),Z461,Z461⟩,⟨(R u127 Z1597 127),(R Z5512 u93 93),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2439 127),(R Z7163 u104 104),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3783⟩,⟨⟨Z696,(R Z5017 u117 117),Z696,Z696⟩,⟨(R u36 Z1833 36),Z5717,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2665,(R Z7502 u28 28),Z2665,Z2665⟩,(R Z4060 u90 90)⟩,⟨⟨(R u86 Z897 86),(R (R Z5161 u84 84) u117 117),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u57 Z2091 57),(R Z6713 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3047 121),(R (R (R Z7789 u52 52) u104 104) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5323 u90 90) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2164,(R (R (R Z6762 u52 52) u68 68) u116 116),Z2164,Z2164⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R (R Z7835 u52 52) u104 104) u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4824 u76 76) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R Z5410 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z6969 u52 52) u116 116),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3574⟩,⟨⟨(R Z540 u76 76),(R Z4947 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5545 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u128 128),(R Z7273 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3840⟩,⟨⟨(R u71 Z748 71),(R (R Z5078 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1925,Z5772,Z1925,Z1925⟩,⟨(R u127 Z2869 127),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5343 u90 90),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2210,(R Z6811 u68 68),Z2210,Z2210⟩,Z3353⟩,⟨⟨(R u7 Z340 7),(R Z4857 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,Z5455,Z1391,Z1391⟩,⟨(R Z2345 u125 125),(R (R Z7051 u52 52) u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3707⟩,⟨⟨(R Z570 u28 28),(R Z4969 u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1757,(R Z5566 u93 93),Z1757,Z1757⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z7360 u28 28) u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z3974 u76 76)⟩,⟨⟨Z788,(R (R Z5106 u84 84) u93 93),Z788,Z788⟩,⟨(R Z1974 u104 104),(R Z5828 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2941 57),(R (R Z7703 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5371 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2239,(R Z6856 u68 68),Z2239,Z2239⟩,Z3417⟩,⟨⟨(R u65 Z424 65),(R Z4878 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5486,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2406,(R (R Z7126 u52 52) u116 116),Z2406,Z2406⟩,Z3757⟩,⟨⟨Z657,Z4988,Z657,Z657⟩,⟨(R Z1814 u100 100),Z5609,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2651,(R (R Z7466 u52 52) u116 116),Z2651,Z2651⟩,(R Z4018 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5144 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2022 71),(R (R Z6486 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7754 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4330⟩⟩,⟨⟨⟨Z247,(R (R Z4796 u76 76) u90 90),Z247,Z247⟩,⟨(R Z1233 u84 84),(R Z5391 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2255,Z6894,Z2255,Z2255⟩,Z3489⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4908 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u30 Z1620 30),(R Z5516 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u127 Z2444 127),(R (R Z7170 u52 52) u116 116),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3789⟩,⟨⟨(R Z703 u94 94),(R Z5025 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5726,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7524 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4082⟩,⟨⟨Z919,(R Z5170 u84 84),Z919,Z919⟩,⟨(R u121 Z2112 121),(R (R (R Z6729 u52 52) u68 68) u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7801 u52 52) u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R Z4388 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4542,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1046 u22 22),(R (R Z5329 u90 90) u93 93),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2173,(R (R Z6783 u28 28) u68 68),Z2173,Z2173⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R (R Z7846 u52 52) u104 104) u116 116),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4832 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,(R Z5418 u93 93),Z1372,Z1372⟩,⟨Z2310,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2310,Z2310⟩,Z3611⟩,⟨⟨Z545,(R Z4952 u93 93),Z545,Z545⟩,⟨Z1706,(R Z5549 u93 93),Z1706,Z1706⟩,⟨Z2507,(R (R (R Z7285 u52 52) u104 104) u116 116),Z2507,Z2507⟩,Z3860⟩,⟨⟨Z762,(R (R Z5082 u84 84) u90 90),Z762,Z762⟩,⟨(R (R Z1945 u46 46) u54 54),Z5794,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7607 u104 104),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4737 u76 76) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R Z5347 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2217,(R (R (R Z6827 u52 52) u68 68) u116 116),Z2217,Z2217⟩,Z3373⟩,⟨⟨(R u7 Z344 7),(R Z4862 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5464,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R Z7063 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3713⟩,⟨⟨Z609,(R Z4973 u93 93),Z609,Z609⟩,⟨(R Z1761 u100 100),(R Z5570 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2596,(R (R Z7381 u52 52) u116 116),Z2596,Z2596⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z800,(R (R Z5110 u84 84) u93 93),Z800,Z800⟩,⟨(R u7 Z1981 7),(R Z5839 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7716 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4761 u76 76) u84 84),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1182,(R Z5376 u90 90),Z1182,Z1182⟩,⟨Z2243,(R (R (R Z6861 u52 52) u68 68) u116 116),Z2243,Z2243⟩,Z3427⟩,⟨⟨(R u65 Z431 65),(R Z4883 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,Z5491,Z1553,Z1553⟩,⟨Z2429,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2429,Z2429⟩,Z3761⟩,⟨⟨(R u30 Z666 30),Z5005,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u36 Z1819 36),(R Z5621 u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2657,(R (R Z7477 u52 52) u116 116),Z2657,Z2657⟩,(R Z4026 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5149 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z2041 36),Z6602,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3020 57),(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z4805 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u57 Z1248 57),(R Z5395 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2259 36),(R Z6922 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3509⟩,⟨⟨(R Z491 u90 90),(R Z4914 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1649,(R Z5532 u93 93),Z1649,Z1649⟩,⟨Z2459,(R Z7205 u28 28),Z2459,Z2459⟩,Z3806⟩,⟨⟨(R u7 Z714 7),Z5036,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,Z5736,Z1879,Z1879⟩,⟨(R u126 (R u86 Z2813 86) 126),Z7532,(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩,Z4116⟩,⟨⟨Z940,(R (R Z5179 u84 84) u117 117),Z940,Z940⟩,⟨(R u121 Z2121 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,(R (R Z7813 u52 52) u116 116),Z3071,Z3071⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4666,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1108 86),(R (R Z5333 u90 90) u93 93),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2185,(R (R Z6788 u68 68) u104 104),Z2185,Z2185⟩,Z3319⟩,⟨⟨(R u71 Z332 71),(R Z4836 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R Z5423 u93 93),Z1376,Z1376⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7032 u52 52) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3653⟩,⟨⟨Z551,Z4959,Z551,Z551⟩,⟨(R u36 Z1726 36),(R (R Z5555 u93 93) u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2535 121),Z7299,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3864⟩,⟨⟨Z773,(R (R Z5086 u84 84) u90 90),Z773,Z773⟩,⟨Z1955,Z5800,Z1955,Z1955⟩,⟨Z2908,(R (R Z7628 u52 52) u116 116),Z2908,Z2908⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4742 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5363 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2223,(R (R Z6834 u68 68) u104 104),Z2223,Z2223⟩,Z3382⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4866 u76 76),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5471,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2388 126),Z7075,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3719⟩,⟨⟨(R Z646 u93 93),(R Z4977 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1765,(R Z5575 u93 93),Z1765,Z1765⟩,⟨(R Z2610 u116 116),(R (R Z7421 u52 52) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R Z807 u76 76),(R Z5116 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1990 7),Z5854,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4788 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u22 22),(R Z5380 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u36 Z2247 36),(R (R (R Z6872 u52 52) u68 68) u116 116),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3439⟩,⟨⟨Z453,(R Z4887 u76 76),Z453,Z453⟩,⟨Z1584,Z5496,Z1584,Z1584⟩,⟨Z2434,Z7154,Z2434,Z2434⟩,Z3776⟩,⟨⟨Z687,Z5010,Z687,Z687⟩,⟨(R u36 Z1825 36),Z5636,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2661 u116 116),(R (R Z7486 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4051 u84 84)⟩,⟨⟨Z864,(R (R Z5153 u84 84) u117 117),Z864,Z864⟩,⟨(R u36 Z2048 36),(R (R Z6666 u52 52) u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3033 57),Z7769,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4360⟩⟩,⟨⟨⟨(R u86 Z293 86),(R (R Z4816 u76 76) u93 93),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u30 Z1293 30),(R Z5400 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2269,(R Z6927 u104 104),Z2269,Z2269⟩,Z3524⟩,⟨⟨Z499,(R (R Z4938 u90 90) u93 93),Z499,Z499⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5536 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7250 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3827⟩,⟨⟨(R u7 Z723 7),Z5048,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1899,Z5753,Z1899,Z1899⟩,⟨Z2825,(R (R Z7562 u52 52) u116 116),Z2825,Z2825⟩,(R Z4130 u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z5314 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2128 121),(R Z6744 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7820,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4450,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R Z5320 u90 90),Z982,Z982⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6757 u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R (R Z7828 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4821 u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R Z5406 u90 90),Z1358,Z1358⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6941 u104 104),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3569⟩,⟨⟨Z519,(R Z4944 u90 90),Z519,Z519⟩,⟨(R u65 Z1694 65),(R Z5542 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z7265,Z2487,Z2487⟩,Z3833⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1922 u117 117),Z5765,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u127 Z2859 127),(R Z7590 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨Z35,Z4700,Z35,Z35⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5338 u90 90) u93 93),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2196,(R (R (R Z6804 u52 52) u68 68) u116 116),Z2196,Z2196⟩,Z3339⟩,⟨⟨(R u7 Z337 7),(R Z4853 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,(R Z5428 u93 93),Z1388,Z1388⟩,⟨Z2336,Z7046,Z2336,Z2336⟩,Z3672⟩,⟨⟨Z561,Z4964,Z561,Z561⟩,⟨Z1746,(R Z5561 u93 93),Z1746,Z1746⟩,⟨(R Z2556 u117 117),(R (R Z7351 u52 52) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z3895 u76 76)⟩,⟨⟨Z782,(R (R Z5102 u84 84) u93 93),Z782,Z782⟩,⟨(R Z1971 u104 104),Z5818,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z7683 u52 52) u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4747 u76 76) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5368 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2236,(R (R Z6844 u28 28) u68 68),Z2236,Z2236⟩,Z3412⟩,⟨⟨(R u65 Z418 65),(R (R Z4872 u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z5479,Z1461,Z1461⟩,⟨Z2396,(R (R Z7093 u52 52) u116 116),Z2396,Z2396⟩,Z3750⟩,⟨⟨Z652,Z4985,Z652,Z652⟩,⟨Z1805,(R (R Z5582 u93 93) u117 117),Z1805,Z1805⟩,⟨(R Z2634 u52 52),(R (R Z7459 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5140 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2018 71),Z6266,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4793 u76 76) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1223 86),(R Z5387 u90 90),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2252,(R (R (R Z6881 u52 52) u68 68) u116 116),Z2252,Z2252⟩,Z3470⟩,⟨⟨Z462,(R (R Z4905 u84 84) u90 90),Z462,Z462⟩,⟨(R u127 Z1598 127),(R Z5513 u93 93),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2440,(R Z7164 u104 104),Z2440,Z2440⟩,Z3784⟩,⟨⟨(R Z699 u94 94),Z5018,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1836 36),Z5719,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2735,(R Z7512 u28 28),Z2735,Z2735⟩,(R Z4067 u93 93)⟩,⟨⟨(R u86 Z909 86),(R Z5163 u84 84),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u57 Z2093 57),(R Z6715 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3048 121),(R (R Z7792 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4532,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5324 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2166,(R Z6764 u68 68),Z2166,Z2166⟩,⟨(R u127 Z3254 127),(R (R Z7838 u52 52) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4829 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1368,(R (R Z5412 u90 90) u117 117),Z1368,Z1368⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6993 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3575⟩,⟨⟨(R Z541 u76 76),(R (R Z4948 u90 90) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1701 65),(R Z5546 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7274,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3854⟩,⟨⟨(R u71 Z749 71),(R (R Z5079 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1928,Z5776,Z1928,Z1928⟩,⟨(R Z2874 u117 117),Z7601,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4733 u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5344 u90 90),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2212,(R (R Z6813 u68 68) u104 104),Z2212,Z2212⟩,Z3355⟩,⟨⟨(R u7 Z341 7),(R Z4859 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1392,Z5458,Z1392,Z1392⟩,⟨(R Z2346 u125 125),Z7060,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3708⟩,⟨⟨(R Z571 u28 28),(R Z4970 u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1758,(R Z5567 u93 93),Z1758,Z1758⟩,⟨(R (R Z2584 u52 52) u58 58),Z7370,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z3975 u76 76)⟩,⟨⟨Z794,(R (R Z5107 u84 84) u93 93),Z794,Z794⟩,⟨Z1975,Z5829,Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z7705,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5373 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2240,(R (R Z6858 u68 68) u104 104),Z2240,Z2240⟩,Z3422⟩,⟨⟨(R u65 Z427 65),(R (R Z4879 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5488,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2425 u63 63),(R Z7130 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3758⟩,⟨⟨(R u30 Z658 30),Z4989,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1815 u100 100),Z5610,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2652,(R Z7469 u104 104),Z2652,Z2652⟩,(R Z4019 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5145 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2023 71),(R Z6542 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4332⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4797 u76 76) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1235,(R Z5392 u90 90),Z1235,Z1235⟩,⟨(R u36 Z2256 36),Z6895,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3500⟩,⟨⟨(R Z488 u76 76),(R Z4910 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1637,(R (R Z5517 u93 93) u117 117),Z1637,Z1637⟩,⟨(R u127 Z2446 127),(R Z7192 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3801⟩,⟨⟨(R Z704 u94 94),Z5026,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1871,Z5727,Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7525 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4083⟩,⟨⟨Z922,(R Z5175 u84 84),Z922,Z922⟩,⟨(R u121 Z2115 121),(R Z6731 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),(R (R Z7806 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5330 u90 90) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2175,(R Z6785 u68 68),Z2175,Z2175⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R (R Z7848 u52 52) u104 104) u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4833 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1373,(R Z5420 u93 93),Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7020 u52 52) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z547,Z4955,Z547,Z547⟩,⟨Z1712,(R Z5551 u93 93),Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R (R Z7288 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3861⟩,⟨⟨Z765,(R (R Z5083 u84 84) u90 90),Z765,Z765⟩,⟨(R (R Z1948 u46 46) u54 54),Z5796,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7613 u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4738 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2219,(R (R Z6829 u28 28) u68 68),Z2219,Z2219⟩,Z3375⟩,⟨⟨(R u71 Z362 71),(R Z4863 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5465,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R (R Z7066 u52 52) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3715⟩,⟨⟨Z620,(R Z4974 u93 93),Z620,Z620⟩,⟨(R Z1762 u100 100),(R Z5572 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2605,(R (R (R Z7390 u52 52) u104 104) u116 116),Z2605,Z2605⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z804,(R (R (R Z5111 u84 84) u93 93) u117 117),Z804,Z804⟩,⟨(R u7 Z1984 7),Z5840,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R (R (R Z7725 u52 52) u104 104) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4784 u76 76) u90 90),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1189,(R Z5377 u90 90),Z1189,Z1189⟩,⟨(R u36 Z2244 36),(R (R Z6864 u68 68) u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3428⟩,⟨⟨Z436,(R Z4884 u76 76),Z436,Z436⟩,⟨Z1554,Z5492,Z1554,Z1554⟩,⟨(R u127 Z2430 127),(R (R Z7143 u52 52) u116 116),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3762⟩,⟨⟨(R u30 Z669 30),Z5007,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u36 Z1820 36),Z5627,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2658,(R Z7479 u104 104),Z2658,Z2658⟩,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5150 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z2042 36),(R (R Z6622 u52 52) u116 116),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3021 57),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4348⟩⟩,⟨⟨⟨(R u86 Z289 86),(R Z4811 u76 76),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u121 Z1276 121),(R Z5397 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2260 36),Z6924,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3512⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4918 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5533 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2461,(R (R Z7213 u52 52) u116 116),Z2461,Z2461⟩,Z3808⟩,⟨⟨(R u7 Z716 7),Z5037,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1885,Z5738,Z1885,Z1885⟩,⟨(R u126 Z2815 126),(R Z7547 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨Z943,(R (R Z5183 u84 84) u117 117),Z943,Z943⟩,⟨(R u121 Z2123 121),(R Z6740 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7815 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4682,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1114 86),(R (R Z5334 u90 90) u93 93),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2186,(R Z6789 u68 68),Z2186,Z2186⟩,Z3321⟩,⟨⟨(R u71 Z333 71),(R Z4849 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1377,(R Z5424 u93 93),Z1377,Z1377⟩,⟨(R Z2321 u61 61),(R (R Z7034 u52 52) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3656⟩,⟨⟨Z553,Z4960,Z553,Z553⟩,⟨Z1729,(R Z5556 u93 93),Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z7300,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3866⟩,⟨⟨Z774,(R (R Z5088 u84 84) u93 93),Z774,Z774⟩,⟨Z1956,Z5804,Z1956,Z1956⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z7630 u52 52) u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4743 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5364 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,(R (R (R Z6837 u52 52) u68 68) u116 116),Z2224,Z2224⟩,Z3384⟩,⟨⟨(R u1 Z389 1),(R Z4868 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5474,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z7076,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3733⟩,⟨⟨Z647,Z4981,Z647,Z647⟩,⟨(R u36 Z1767 36),(R (R Z5577 u93 93) u117 117),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2611,(R Z7447 u28 28),Z2611,Z2611⟩,(R Z3997 u76 76)⟩,⟨⟨Z808,(R Z5119 u84 84),Z808,Z808⟩,⟨(R u7 Z1992 7),(R Z5858 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7741 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4789 u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1210 86),(R Z5382 u90 90),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2248,(R (R Z6874 u68 68) u104 104),Z2248,Z2248⟩,Z3443⟩,⟨⟨Z456,(R Z4891 u76 76),Z456,Z456⟩,⟨(R u127 Z1586 127),Z5506,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2435 127),(R (R Z7156 u52 52) u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3778⟩,⟨⟨Z689,Z5013,Z689,Z689⟩,⟨(R u36 Z1827 36),Z5640,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2662 u116 116),(R Z7491 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4057 u90 90)⟩,⟨⟨Z866,(R Z5155 u84 84),Z866,Z866⟩,⟨Z2083,(R (R (R Z6682 u52 52) u104 104) u116 116),Z2083,Z2083⟩,⟨(R u57 Z3034 57),(R Z7777 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4364⟩⟩,⟨⟨⟨Z295,(R (R Z4817 u76 76) u93 93),Z295,Z295⟩,⟨(R u30 Z1294 30),(R Z5401 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2271,(R Z6936 u28 28),Z2271,Z2271⟩,Z3545⟩,⟨⟨Z503,(R Z4939 u90 90),Z503,Z503⟩,⟨Z1659,(R Z5537 u93 93),Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7251 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3828⟩,⟨⟨(R u71 Z733 71),(R Z5051 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1902,Z5754,Z1902,Z1902⟩,⟨Z2826,(R (R Z7564 u52 52) u116 116),Z2826,Z2826⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R Z968 u84 84),(R Z5316 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2131,(R (R (R Z6746 u52 52) u68 68) u116 116),Z2131,Z2131⟩,⟨Z3107,(R (R Z7821 u52 52) u116 116),Z3107,Z3107⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25587 ok25587)
