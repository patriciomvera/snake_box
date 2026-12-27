import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s24553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116555346771979) (lf 57349) (lf 57349)) (node (lf 11611234467) (lf 131948912263208) (lf 11611234467) (lf 11611234467)) (node (lf 122609976533143) (lf 7969903241739952013320) (lf 122609976533143) (lf 122609976533143)) (lf 3195157)) (node (node (lf 1663115) (lf 15301640232) (lf 1663115) (lf 1663115)) (node (lf 169328146415636) (lf 1117019162968784998) (lf 169328146415636) (lf 169328146415636)) (node (lf 1585320401054597152) (lf 999887085186564128) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244369)) (node (node (lf 1243039678052057092) (lf 16107044954) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 13758931077) (lf 8412679184486756958292) (lf 13758931077) (lf 13758931077)) (node (lf 13282196226605860044840) (lf 972874283515314224) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3441023)) (node (node (lf 1297089471455674384) (lf 117658213892182) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 6375989323) (lf 1080990361923174502) (lf 6375989323) (lf 6375989323)) (lf 1108019663920054450) (lf 112155286634503))) (node (node (node (lf 1335431) (lf 136348770959450) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 112161729380406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564384981) (lf 909828289194442764) (lf 14564384981) (lf 14564384981)) (lf 3244321)) (node (node (lf 81605370723245044590002182) (lf 1572918) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12752076954) (lf 123152416636982) (lf 12752076954) (lf 12752076954)) (node (lf 6913024035) (lf 882806693040783396) (lf 6913024035) (lf 6913024035)) (lf 3473755)) (node (node (lf 117658348609670) (lf 136355548954736) (lf 117658348609670) (lf 117658348609670)) (node (lf 127008023044291) (lf 9150611997831264501844) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584211051) (lf 111063023091786) (lf 7584211051) (lf 7584211051)) (lf 1572871)) (node (node (lf 2886000675) (lf 125354795417700) (lf 2886000675) (lf 2886000675)) (node (lf 12396644407632502292496) (lf 134703731900490) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16712130775) (lf 117659288002646))) (node (node (node (lf 4630683653) (lf 126453166194790) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 954875282731991116) (lf 11745452199) (lf 11745452199)) (node (lf 15101305037) (lf 1071938082557460500) (lf 15101305037) (lf 15101305037)) (lf 3391797)) (node (node (lf 1187857) (lf 15302393956) (lf 1187857) (lf 1187857)) (node (lf 106115624272032) (lf 125357211287642) (lf 106115624272032) (lf 106115624272032)) (node (lf 1099008066820260004) (lf 8781442903887011250214) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3457383)) (node (node (lf 121506840682637) (lf 112161730035788) (lf 121506840682637) (lf 121506840682637)) (node (lf 927853687049044106) (lf 1026938369899003990) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080995317645164718) (lf 999910174930747466) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 15301927012)) (node (node (lf 125905692565637) (lf 11543593000) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933972369429) (lf 720650714149552136) (lf 48933972369429) (lf 48933972369429)) (lf 16376496348) (lf 116557292929078))) (node (node (node (lf 1122439) (lf 14362574934) (lf 1122439) (lf 1122439)) (node (lf 132504104607917) (lf 1080981569856733270) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025162911) (lf 972859989864153110) (lf 123710025162911) (lf 123710025162911)) (lf 3162439)) (node (node (lf 792721505079361672) (lf 123159530176596) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1613893) (lf 8412679180088710447180) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 8191327237512327004198) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391859)) (node (node (lf 6375596055) (lf 123158188490848) (lf 6375596055) (lf 6375596055)) (node (lf 121509793849485) (lf 1117024657037197402) (lf 121509793849485) (lf 121509793849485)) (lf 974947) (lf 11544002571)) (node (node (lf 26940786663461) (lf 112156226453544) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834291348) (lf 7969741112153366380552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227913) (lf 131954281373808)))) (node (node (node (node (lf 155655) (lf 117656804606038) (lf 155655) (lf 155655)) (node (lf 97318390292621) (lf 1080987063388209192) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061571222) (lf 999873891047030792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162391)) (node (node (lf 9887797105876965343236) (lf 16643981352) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512780695877238806) (lf 112163071557686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709958095064) (lf 7305658340891777351716) (lf 123709958095064) (lf 123709958095064)) (lf 3391829)) (node (node (lf 954848892909928580) (lf 15033253984) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377247941) (lf 1008922871206723668) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098538) (lf 972881985465417790) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1277963)) (node (node (lf 123705863938193) (lf 1117010365802020950) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449862223) (lf 134702523547656) (lf 7449862223) (lf 7449862223)) (lf 2023543) (lf 116557561364520))) (node (node (node (lf 1597579) (lf 1035951068926492768) (lf 1597579) (lf 1597579)) (node (lf 3288719399) (lf 123156845822006) (lf 3288719399) (lf 3288719399)) (node (lf 16711885015) (lf 101164465848332) (lf 16711885015) (lf 16711885015)) (lf 3162407)) (node (node (lf 1433745) (lf 737334) (lf 1433745) (lf 1433745)) (node (lf 4228309039) (lf 954875284074168396) (lf 4228309039) (lf 4228309039)) (node (lf 15369789603) (lf 8191264186018032074788) (lf 15369789603) (lf 15369789603)) (lf 3408225)) (node (node (lf 87421711769747) (lf 112160655638568) (lf 87421711769747) (lf 87421711769747)) (node (lf 14564253833) (lf 1080980466318524500) (lf 14564253833) (lf 14564253833)) (node (lf 7584211023) (lf 118759604551760) (lf 7584211023) (lf 7584211023)) (lf 13690830859)) (node (node (lf 15235063971) (lf 131951865233514) (lf 15235063971) (lf 15235063971)) (node (lf 1728595) (lf 16443179112) (lf 1728595) (lf 1728595)) (lf 1693419988264484952) (lf 11543863386))) (node (node (node (lf 11074084997) (lf 131948912394251) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 1080976072298594380) (lf 16040452263) (lf 16040452263)) (node (lf 14832738461) (lf 828753600967917590) (lf 14832738461) (lf 14832738461)) (lf 3359031)) (node (node (lf 2214731785) (lf 16644571256) (lf 2214731785) (lf 2214731785)) (node (lf 4765294659) (lf 1026943873228505184) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 909828290939273254) (lf 1892455) (lf 1892455)) (lf 3391851)) (node (node (lf 990879889489084556) (lf 123156846313568) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 113263322349706) (lf 1026943867054456922) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129856913457) (lf 1071975465952673872) (lf 62129856913457) (lf 62129856913457)) (lf 1106026)) (node (node (lf 125355869642884) (lf 117653515976744) (lf 125355869642884) (lf 125355869642884)) (node (lf 1531272257522515988) (lf 7305649318299359805448) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 210014103650366) (lf 7113981959))) (node (node (node (lf 1122313) (lf 15436316774) (lf 1122313) (lf 1122313)) (node (lf 1080969475564880044) (lf 126455380754522) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123160269275294) (lf 6125057710773940551712) (lf 123160269275294) (lf 123160269275294)) (lf 3293511)) (node (node (lf 1812127763) (lf 131955623329876) (lf 1812127763) (lf 1812127763)) (node (lf 55531042021381) (lf 112157300310092) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870067985174806694) (lf 101166479114282) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481)) (node (node (lf 12819112095) (lf 136352328024184) (lf 12819112095) (lf 12819112095)) (node (lf 1062970472097464516) (lf 9150612004428334268512) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 679987) (lf 125354795368459)) (node (node (lf 57727649128487) (lf 1117004865827602472) (lf 57727649128487) (lf 57727649128487)) (node (lf 52232775720983) (lf 828759097586614280) (lf 52232775720983) (lf 52232775720983)) (lf 3178765) (lf 1026932871938015243)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631229530) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 1117018059967332392) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 7453223273088327909388) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 112711552966797) (lf 14362706006) (lf 112711552966797) (lf 112711552966797)) (node (lf 2031801) (lf 1117004865827602486) (lf 2031801) (lf 2031801)) (node (lf 123709823844512) (lf 747687705076613156) (lf 123709823844512) (lf 123709823844512)) (lf 3539285)) (node (node (lf 116558702747780) (lf 15301689444) (lf 116558702747780) (lf 116558702747780)) (node (lf 1630279) (lf 1117009263874228308) (lf 1630279) (lf 1630279)) (node (lf 16175177933) (lf 909834889216999492) (lf 16175177933) (lf 16175177933)) (lf 327691)) (node (node (lf 1008894837821505680) (lf 10469851226) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14966972615) (lf 134702523695130) (lf 14966972615) (lf 14966972615)) (lf 8121147447) (lf 7113867271))) (node (node (node (lf 7158066364012550996100) (lf 1080987065200279648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243499) (lf 112163072344140) (lf 4228243499) (lf 4228243499)) (node (lf 16711950553) (lf 972854492306014220) (lf 16711950553) (lf 16711950553)) (lf 3457321)) (node (node (lf 1695883) (lf 868406) (lf 1695883) (lf 1695883)) (node (lf 12953575583) (lf 963886881375436884) (lf 12953575583) (lf 12953575583)) (node (lf 57731139018789) (lf 999889284209819684) (lf 57731139018789) (lf 57731139018789)) (lf 3375461)) (node (node (lf 88521223397525) (lf 123155772080168) (lf 88521223397525) (lf 88521223397525)) (node (lf 13289160840) (lf 117654858448982) (lf 13289160840) (lf 13289160840)) (node (lf 7449927727) (lf 118759604682840) (lf 7449927727) (lf 7449927727)) (lf 14362001415)) (node (node (lf 15235113123) (lf 12886310952) (lf 15235113123) (lf 15235113123)) (node (lf 5704933395) (lf 6493884492663606050824) (lf 5704933395) (lf 5704933395)) (lf 136905775325369) (lf 11543592967))) (node (node (node (lf 13221601413) (lf 1117024657037197323) (lf 13221601413) (lf 13221601413)) (node (lf 62125695639569) (lf 1008922876307046484) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510338139) (lf 855785094336987158) (lf 6510338139) (lf 6510338139)) (lf 3309887)) (node (node (lf 5436088337) (lf 123158993305676) (lf 5436088337) (lf 5436088337)) (node (lf 13624713411) (lf 1117018064799334500) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 101166210678822) (lf 57731273252903) (lf 57731273252903)) (lf 3244399)) (node (node (lf 2214846491) (lf 131952939335792) (lf 2214846491) (lf 2214846491)) (node (lf 42336231399437) (lf 1117015860944044122) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662138928) (lf 1071975465952804952) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 16107233392)) (node (node (lf 56628540153895) (lf 117660629778472) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311307530389) (lf 738665112659066888) (lf 119311307530389) (lf 119311307530389)) (lf 3260675) (lf 116561118552148))) (node (node (node (lf 79174032212100) (lf 1409064) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 1026943871886327904) (lf 1466419) (lf 1466419)) (node (lf 53332690018385) (lf 792721500716531744) (lf 53332690018385) (lf 53332690018385)) (lf 3293515)) (node (node (lf 14161191059) (lf 125358687682646) (lf 14161191059) (lf 14161191059)) (node (lf 13758931139) (lf 8855446073854818779212) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 101166881570864) (lf 66528037642343) (lf 66528037642343)) (lf 3473785)) (node (node (lf 14966579355) (lf 1035940074951065676) (lf 14966579355) (lf 14966579355)) (node (lf 8707854107422429315212) (lf 1080987063388291168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007251) (lf 131951865233419)) (node (node (lf 57727112224777) (lf 1026937269984591912) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215151174) (lf 792708308187611144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293453) (lf 112157300195339)))) (node (node (node (node (lf 1335429) (lf 9329000538) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 131948912394280) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769429) (lf 747674510937079820) (lf 66526963769429) (lf 66526963769429)) (lf 3277083)) (node (node (lf 253969) (lf 15436447846) (lf 253969) (lf 253969)) (node (lf 12819194011) (lf 1080981565829988406) (lf 12819194011) (lf 12819194011)) (node (lf 6778806339) (lf 7305703376888051138596) (lf 6778806339) (lf 6778806339)) (lf 3342681)) (node (node (lf 118208171532435) (lf 131956831289446) (lf 118208171532435) (lf 118208171532435)) (node (lf 15503777987) (lf 9150593983432754987092) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 972886383511928902) (lf 15906480301) (lf 15906480301)) (lf 442375)) (node (node (lf 1008911880453062800) (lf 1035951070067343456) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62128917192783) (lf 134702523826218) (lf 62128917192783) (lf 62128917192783)) (lf 7986798679) (lf 112161729380363))) (node (node (node (lf 2483101701) (lf 125353654567012) (lf 2483101701) (lf 2483101701)) (node (lf 11879702699) (lf 126456723505254) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224275482) (lf 747678908983590932) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178801)) (node (node (lf 1433759) (lf 14228652116) (lf 1433759) (lf 1433759)) (node (lf 106115691323553) (lf 1080980471687282772) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603336999258325028) (lf 7305703377987562766374) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506533)) (node (node (lf 121506572230805) (lf 131951865233448) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829979623499) (lf 8486511197877514797142) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235982) (lf 108858631127110) (lf 131957436235982) (lf 131957436235982)) (lf 737291)) (node (node (lf 6778298403) (lf 11543461928) (lf 6778298403) (lf 6778298403)) (node (lf 14295916691) (lf 6493929528659879837704) (lf 14295916691) (lf 14295916691)) (lf 136905573990584) (lf 136350985551883))) (node (node (node (lf 73735) (lf 1278006) (lf 73735) (lf 73735)) (node (lf 106114751783085) (lf 1080980470345105492) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510338079) (lf 1071957876451164182) (lf 6510338079) (lf 6510338079)) (lf 3195205)) (node (node (lf 11879456909) (lf 131955086458956) (lf 11879456909) (lf 11879456909)) (node (lf 14161600707) (lf 8412670172889455689804) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 8191264187117543702566) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408241)) (node (node (lf 2080595991) (lf 10469851190) (lf 2080595991) (lf 2080595991)) (node (lf 1495237412451287052) (lf 126450951569498) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132507124990128) (lf 16643981323)) (node (node (lf 1035923583015338118) (lf 126456722931752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002018649834406084) (lf 828753600028393480) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3514795) (lf 123158187999243))) (node (node (node (lf 614411) (lf 14227767336) (lf 614411) (lf 614411)) (node (lf 1466515) (lf 1117015864433901664) (lf 1466515) (lf 1466515)) (node (lf 1585320401457315920) (lf 8191264183819008819232) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457357)) (node (node (lf 7748434236364146507923) (lf 136353804124246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840311491) (lf 1035940071595622476) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227497) (lf 8191246178216592326704) (lf 62129454227497) (lf 62129454227497)) (lf 3416479)) (node (node (lf 1318945) (lf 1008922875233304660) (lf 1318945) (lf 1318945)) (node (lf 5436465223) (lf 9150621013826612281444) (lf 5436465223) (lf 5436465223)) (lf 2023603) (lf 11543052295)) (node (node (lf 1400875) (lf 1117009263874179112) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 101164197412872) (lf 119311441649815) (lf 119311441649815)) (lf 3244303) (lf 1008922871206674443))))) (node (node (node (node (node (lf 90117) (lf 1080980466318344203) (lf 90117) (lf 90117)) (node (lf 11745452195) (lf 136347495645224) (lf 11745452195) (lf 11745452195)) (node (lf 135804653068439) (lf 972852292208951304) (lf 135804653068439) (lf 135804653068439)) (lf 3227925)) (node (node (lf 1155085) (lf 15435874344) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 131952938975338) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025212065) (lf 1071944679627227168) (lf 123710025212065) (lf 123710025212065)) (lf 3260753)) (node (node (lf 117108525670547) (lf 16643981402) (lf 117108525670547) (lf 117108525670547)) (node (lf 15369674949) (lf 963886875604074580) (lf 15369674949) (lf 15369674949)) (node (lf 61030076801099) (lf 8781623053369664536624) (lf 61030076801099) (lf 61030076801099)) (lf 3473791)) (node (node (lf 106113677910173) (lf 1008923974744932438) (lf 106113677910173) (lf 106113677910173)) (node (lf 7449731147) (lf 1117019159479009382) (lf 7449731147) (lf 7449731147)) (lf 2040053) (lf 112155286634507))) (node (node (node (lf 1597575) (lf 1026943867054456843) (lf 1597575) (lf 1597575)) (node (lf 1062946280693858444) (lf 116559775957046) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136903762043093) (lf 101164465651724) (lf 136903762043093) (lf 136903762043093)) (lf 3277089)) (node (node (lf 1187979) (lf 13690830902) (lf 1187979) (lf 1187979)) (node (lf 11946770586) (lf 1080987063388209206) (lf 11946770586) (lf 11946770586)) (node (lf 7181459491) (lf 999900283352629284) (lf 7181459491) (lf 7181459491)) (lf 3490139)) (node (node (lf 1269787) (lf 11544002600) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 1035944469642133588) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929871) (lf 972888582535184458) (lf 62129856929871) (lf 62129856929871)) (lf 1572999)) (node (node (lf 11208532131) (lf 1080989265364385892) (lf 11208532131) (lf 11208532131)) (node (lf 12396716465226540220432) (lf 16443179088) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16577781975) (lf 11543461895))) (node (node (node (lf 4630814725) (lf 1080990363735162982) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 112161729495116) (lf 12819226795) (lf 12819226795)) (node (lf 15101304989) (lf 6125057705276382412822) (lf 15101304989) (lf 15101304989)) (lf 3473717)) (node (node (lf 1140957193) (lf 15436611686) (lf 1140957193) (lf 1140957193)) (node (lf 106115624206496) (lf 12885770330) (lf 106115624206496) (lf 106115624206496)) (node (lf 1099004218327990436) (lf 855785095410728998) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211625)) (node (node (lf 121506572181645) (lf 116559776546900) (lf 121506572181645) (lf 121506572181645)) (node (lf 927853687049044106) (lf 8855464093750886432854) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 8781650089261079969866) (lf 131407076245678) (lf 131407076245678)) (lf 15301640203)) (node (node (lf 94569074278532) (lf 131952938975272) (lf 94569074278532) (lf 94569074278532)) (node (lf 46734814781461) (lf 6125057697579801018376) (lf 46734814781461) (lf 46734814781461)) (lf 210014640652382) (lf 6040240135))) (node (node (node (lf 1237127) (lf 1278042) (lf 1237127) (lf 1237127)) (node (lf 132503030833297) (lf 1117010366875762774) (lf 132503030833297) (lf 132503030833297)) (node (lf 123160269340878) (lf 1071939182069088278) (lf 123160269340878) (lf 123160269340878)) (lf 3211591)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (node (lf 55531042021443) (lf 963882477557563468) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071983720075411622) (lf 999890383721447462) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424627)) (node (node (lf 6375858207) (lf 125357211746404) (lf 6375858207) (lf 6375858207)) (node (lf 130305886871693) (lf 8486529217773582450784) (lf 130305886871693) (lf 130305886871693)) (lf 974931) (lf 11544002699)) (node (node (lf 22542605918217) (lf 1026932871938015272) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 8191102041038283653128) (lf 1761367) (lf 1761367)) (lf 3260681) (lf 136352327852152)))) (node (node (node (node (lf 155659) (lf 117656804737110) (lf 155659) (lf 155659)) (node (lf 130304007577771) (lf 1117015860944044072) (lf 130304007577771) (lf 130304007577771)) (node (lf 9076770979996205891734) (lf 1071931485487693832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211543)) (node (node (lf 1207006482650996746) (lf 1573036) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1573049) (lf 116561118134326) (lf 1573049) (lf 1573049)) (node (lf 1013431976714764448) (lf 747687703466000420) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424597)) (node (node (lf 116558702747794) (lf 131956428636256) (lf 116558702747794) (lf 116558702747794)) (node (lf 117111747289221) (lf 1026937269984641108) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545428901930) (lf 999903583229689918) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1278091)) (node (node (lf 123708011454621) (lf 123155772080218) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893198023) (lf 134702523580428) (lf 13893198023) (lf 13893198023)) (lf 991351) (lf 123151745089543))) (node (node (node (lf 1335443) (lf 123152416636935) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 11543593014) (lf 4228259887) (lf 4228259887)) (node (lf 15101272277) (lf 1071957875780075532) (lf 15101272277) (lf 15101272277)) (lf 3260711)) (node (node (lf 1695889) (lf 15033172022) (lf 1695889) (lf 1695889)) (node (lf 4228309023) (lf 963882483328925772) (lf 4228309023) (lf 4228309023)) (node (lf 15504007363) (lf 909817291662245924) (lf 15504007363) (lf 15504007363)) (lf 3440993)) (node (node (lf 10671595675) (lf 116558702215208) (lf 10671595675) (lf 10671595675)) (node (lf 14564237449) (lf 9150666041026793046100) (lf 14564237449) (lf 14564237449)) (node (lf 7449960551) (lf 12348883024) (lf 7449960551) (lf 7449960551)) (lf 14227767303)) (node (node (lf 11476983971) (lf 136349911810154) (lf 11476983971) (lf 11476983971)) (node (lf 5839167571) (lf 134706147819630) (lf 5839167571) (lf 5839167571)) (lf 206716307161192) (lf 123156845821959))) (node (node (node (lf 13221568645) (lf 131950724382826) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 1117004869317623884) (lf 16040583343) (lf 16040583343)) (node (lf 1008927826794610844) (lf 8191102048734865047574) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3408183)) (node (node (lf 3288473609) (lf 116561923440716) (lf 3288473609) (lf 3288473609)) (node (lf 5033730115) (lf 123158188081248) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616163) (lf 101166210482214) (lf 61029942616163) (lf 61029942616163)) (lf 3441003)) (node (node (lf 990878240020267148) (lf 125355869569124) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1679437) (lf 1035951066443415642) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 122052770775120) (lf 62129856716849) (lf 62129856716849)) (lf 868363)) (node (node (lf 1368103) (lf 123151745204264) (lf 1368103) (lf 1368103)) (node (lf 1531270608053633044) (lf 738665111048454152) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162371) (lf 7113981963))) (node (node (node (lf 9740061023700435124228) (lf 1278058) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1080961229026328720) (lf 11543593050) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1008928926440472734) (lf 738678306798600224) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342663)) (node (node (lf 10134659219) (lf 136353669906516) (lf 10134659219) (lf 10134659219)) (node (lf 11953868503918561476612) (lf 8412724216084984234060) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129454243941) (lf 1071957877793341482) (lf 62129454243941) (lf 62129454243941)) (lf 3408249)) (node (node (lf 14966595743) (lf 963882480913006668) (lf 14966595743) (lf 14966595743)) (node (lf 990904631520952460) (lf 1035951066711900256) (lf 990904631520952460) (lf 990904631520952460)) (lf 1666396739890462770) (lf 125354795688036)) (node (node (lf 57727112241161) (lf 963886874261880872) (lf 57727112241161) (lf 57727112241161)) (node (lf 48934106488855) (lf 7305703361494888349704) (lf 48934106488855) (lf 48934106488855)) (lf 3195149) (lf 1026932874555457612)))) (node (node (node (node (lf 1106053) (lf 125351037190155) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 126450951569448) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 6494001588452941152268) (lf 53332287348821) (lf 53332287348821)) (lf 3162395)) (node (node (lf 6346382602072256233604) (lf 1409114) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16644571321) (lf 1035944469373550646) (lf 16644571321) (lf 16644571321)) (node (lf 1859683) (lf 8781397866791225835556) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 1237015) (lf 131956697071716) (lf 1237015) (lf 1237015)) (node (lf 12027664488512300269574) (lf 8412724220483030745172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177901) (lf 107764488208452) (lf 16175177901) (lf 16175177901)) (lf 1138728)) (node (node (lf 1008911880453079196) (lf 131951865233498) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16040714439) (lf 134702523744288) (lf 16040714439) (lf 16040714439)) (lf 974951) (lf 136347495235595))) (node (node (node (lf 1089541) (lf 1117015860944044043) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 116561118855252) (lf 7449468971) (lf 7449468971)) (node (lf 1117015867454570708) (lf 1071933684510949388) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162411)) (node (node (lf 1302663) (lf 16107044918) (lf 1302663) (lf 1302663)) (node (lf 105565935485086) (lf 1026937276158738516) (lf 105565935485086) (lf 105565935485086)) (node (lf 1603338648727339076) (lf 1071946878650482724) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391845)) (node (node (lf 88521223397517) (lf 125354795368488) (lf 88521223397517) (lf 88521223397517)) (node (lf 14497136776) (lf 1080981565830021206) (lf 14497136776) (lf 14497136776)) (node (lf 110620845065368920025317422) (lf 122058139566174) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 14362402902)) (node (node (lf 8338730055520019054755) (lf 112161729380392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107619411) (lf 630578721601978376) (lf 6107619411) (lf 6107619411)) (lf 136905708437720) (lf 11543592971))) (node (node (node (lf 11074183301) (lf 1117024658312331376) (lf 11074183301) (lf 11074183301)) (node (lf 1369121227842846736) (lf 1026937274816561236) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53332690034719) (lf 972878684648833046) (lf 53332690034719) (lf 53332690034719)) (lf 3350935)) (node (node (lf 5436219409) (lf 125358016593996) (lf 5436219409) (lf 5436219409)) (node (lf 14161584323) (lf 1080990367291932774) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1071957877524906022) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 2214846487) (lf 136350985846904) (lf 2214846487) (lf 2214846487)) (node (lf 44535388872717) (lf 125351439925338) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792661942320) (lf 1071978764487688286) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 16107044875)) (node (node (lf 88858040197222780681601030) (lf 12885639208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510599237781) (lf 8781388844198808289288) (lf 121510599237781) (lf 121510599237781)) (lf 3318163) (lf 116561118134283))) (node (node (node (lf 106507) (lf 442408) (lf 106507) (lf 106507)) (node (lf 450611) (lf 1035951071141085280) (lf 450611) (lf 450611)) (node (lf 53332690018337) (lf 792721502327144480) (lf 53332690018337) (lf 53332690018337)) (lf 3375437)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (node (lf 14295802051) (lf 1026932872340865100) (lf 14295802051) (lf 14295802051)) (node (lf 62129454243881) (lf 972878686393663536) (lf 62129454243881) (lf 62129454243881)) (lf 3506553)) (node (node (lf 12819095703) (lf 112160655884364) (lf 12819095703) (lf 12819095703)) (node (lf 1062970472097415308) (lf 1117015860944126048) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007219) (lf 131951865454704)) (node (node (lf 57727649128457) (lf 1035944469373550632) (lf 57727649128457) (lf 57727649128457)) (node (lf 103367511432038939215151126) (lf 8781442887394336833544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326221) (lf 1080976068271767563)))) (node (node (node (node (lf 1597573) (lf 131948912263179) (lf 1597573) (lf 1597573)) (node (lf 792728653582860428) (lf 136347495776296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1549291054346977364) (lf 7453250294686092181516) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3326235)) (node (node (lf 647185) (lf 1409130) (lf 647185) (lf 647185)) (node (lf 12013887643) (lf 1117010363385823286) (lf 12013887643) (lf 12013887643)) (node (lf 6778806307) (lf 7969786163542802956324) (lf 6778806307) (lf 6778806307)) (lf 3359067)) (node (node (lf 86871553228934) (lf 136354877866086) (lf 86871553228934) (lf 86871553228934)) (node (lf 14430101703) (lf 8486529211176512684116) (lf 14430101703) (lf 14430101703)) (node (lf 1080994217999302828) (lf 999907981276201030) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1105974)) (node (node (lf 1335331) (lf 123155772162144) (lf 1335331) (lf 1335331)) (node (lf 62128917192781) (lf 134702926594110) (lf 62128917192781) (lf 62128917192781)) (lf 7986798647) (lf 116559776374868))) (node (node (node (lf 4630585349) (lf 1080989262411497483) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 12886311018) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224209946) (lf 972878684514615316) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244337)) (node (node (lf 1695903) (lf 14362869846) (lf 1695903) (lf 1695903)) (node (lf 106115288670369) (lf 1117009268706312276) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603338648727093284) (lf 7969786164642314584102) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359079)) (node (node (lf 121506572230797) (lf 136349911810088) (lf 121506572230797) (lf 121506572230797)) (node (lf 99739700883462732043010058) (lf 1008923971389489238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436235950) (lf 8191327255104513048646) (lf 131957436235950) (lf 131957436235950)) (lf 15033171975)) (node (node (lf 6778331173) (lf 123156845821992) (lf 6778331173) (lf 6778331173)) (node (lf 14430134467) (lf 8191029983444245594120) (lf 14430134467) (lf 14430134467)) (lf 2007277) (lf 136350985707640))) (node (node (node (lf 188423) (lf 1573020) (lf 188423) (lf 188423)) (node (lf 132503030849709) (lf 1117009267364134996) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376087639) (lf 7305766419586253045782) (lf 6376087639) (lf 6376087639)) (lf 3227973)) (node (node (lf 10805715081) (lf 136353133035596) (lf 10805715081) (lf 10805715081)) (node (lf 15235342531) (lf 8486457149184428113996) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 972868784883367974) (lf 131407143526599) (lf 131407143526599)) (lf 3457393)) (node (node (lf 4228112411) (lf 131951865233462) (lf 4228112411) (lf 4228112411)) (node (lf 1495239061920055308) (lf 1080990361923141722) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 132507124990128) (lf 16644137080)) (node (node (lf 126455045701766) (lf 131954281152552) (lf 126455045701766) (lf 126455045701766)) (node (lf 9003002018649834406036) (lf 7305658325498614562824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3383707) (lf 125357211287563))) (node (node (node (lf 1155211) (lf 14362001448) (lf 1155211) (lf 1155211)) (node (lf 417829) (lf 1117018063457157220) (lf 417829) (lf 417829)) (node (lf 1585320401457315872) (lf 87967910199328) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490125)) (node (node (lf 1220629) (lf 15033172058) (lf 1220629) (lf 1220629)) (node (lf 125908377182403) (lf 1117004865827848268) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738601) (lf 7969903263730184568880) (lf 66527500738601) (lf 66527500738601)) (lf 3359103)) (node (node (lf 158331889238032) (lf 1035944472997576788) (lf 158331889238032) (lf 158331889238032)) (node (lf 6376005711) (lf 1080989262411546724) (lf 6376005711) (lf 6376005711)) (lf 1859795) (lf 11543052299)) (node (node (lf 1342097980609806346) (lf 1008923970718318632) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 122609976631495) (lf 1071957875511640072) (lf 122609976631495) (lf 122609976631495)) (lf 3260687) (lf 1026937272333533268))))) (node (node (node (node (node (lf 155653) (lf 1117009264881107028) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 1026943867054456872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9076798002144061571270) (lf 74773770665992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277077)) (node (node (lf 1206973497100812292) (lf 868392) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11437512784544503578662) (lf 136350985551978) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025179297) (lf 6494001601647080685604) (lf 123710025179297) (lf 123710025179297)) (lf 3342673)) (node (node (lf 117108525670533) (lf 125359358771296) (lf 117108525670533) (lf 117108525670533)) (node (lf 14295801989) (lf 8855401042256591503444) (lf 14295801989) (lf 14295801989)) (node (lf 61030076604459) (lf 1071953475720249392) (lf 61030076604459) (lf 61030076604459)) (lf 3506559)) (node (node (lf 123705863954589) (lf 117658214023254) (lf 123705863954589) (lf 123705863954589)) (node (lf 6375989319) (lf 9150666050922397696102) (lf 6375989319) (lf 6375989319)) (lf 2007269) (lf 116553870016519))) (node (node (node (lf 1204363) (lf 1026943869671735392) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 117659287601206) (lf 1433647) (lf 1433647)) (node (lf 15101272279) (lf 972878683977744396) (lf 15101272279) (lf 15101272279)) (lf 3326241)) (node (node (lf 1187975) (lf 14227767350) (lf 1187975) (lf 1187975)) (node (lf 104465551409306) (lf 125351439925302) (lf 104465551409306) (lf 104465551409306)) (node (lf 15504023779) (lf 101166076461092) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 1270031589404983306) (lf 10469425192) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14564253893) (lf 8855473099850629562452) (lf 14564253893) (lf 14564253893)) (node (lf 7584211047) (lf 999910180299456586) (lf 7584211047) (lf 7584211047)) (lf 1572875)) (node (node (lf 11476967587) (lf 1080990364876013670) (lf 11476967587) (lf 11476967587)) (node (lf 12396716473473078771728) (lf 134704671424600) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 136356019618006) (lf 11543830618))) (node (node (node (lf 9463472261) (lf 1117019160754192486) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 1008918478260535372) (lf 16040452267) (lf 16040452267)) (node (lf 14832804045) (lf 6493992586751244533782) (lf 14832804045) (lf 14832804045)) (lf 3506485)) (node (node (lf 2214731789) (lf 1572970) (lf 2214731789) (lf 2214731789)) (node (lf 106115221553312) (lf 131954281152602) (lf 106115221553312) (lf 106115221553312)) (node (lf 9003074083391570215076) (lf 882806693175001126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309929)) (node (node (lf 720662262378037388) (lf 117659288174678) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 113263389532298) (lf 1080981565830152278) (lf 113263389532298) (lf 113263389532298)) (node (lf 1974385) (lf 1071967769371410506) (lf 1974385) (lf 1974385)) (lf 15436144742)) (node (node (lf 125355869642914) (lf 136350985551912) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933972254741) (lf 6493992579054663139336) (lf 48933972254741) (lf 48933972254741)) (lf 210014640652350) (lf 9060433974))) (node (node (node (lf 1368199) (lf 15033663584) (lf 1368199) (lf 1368199)) (node (lf 132504104607889) (lf 123156845822042) (lf 132504104607889) (lf 132504104607889)) (node (lf 1008928926440472734) (lf 828753601236353050) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227975)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (node (lf 55531042086981) (lf 1026932871938129996) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108012517094375590) (lf 8781650069469870669862) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506547)) (node (node (lf 10805829787) (lf 126456723374182) (lf 10805829787) (lf 10805829787)) (node (lf 121509793800333) (lf 1026943867457142880) (lf 121509793800333) (lf 121509793800333)) (lf 811091) (lf 10469425163)) (node (node (lf 57727112241189) (lf 112157300195368) (lf 57727112241189) (lf 57727112241189)) (node (lf 48934106587207) (lf 747672311913824264) (lf 48934106587207) (lf 48934106587207)) (lf 3293449) (lf 136352327884920)))) (node (node (node (node (lf 286739) (lf 1080981567373705302) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 1035953265466703912) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061472918) (lf 828744804203675660) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227927)) (node (node (lf 112710479126669) (lf 13691617356) (lf 112710479126669) (lf 112710479126669)) (node (lf 16644571321) (lf 112157300195382) (lf 16644571321) (lf 16644571321)) (node (lf 123709958095008) (lf 7969741127546529169444) (lf 123709958095008) (lf 123709958095008)) (lf 3473749)) (node (node (lf 116558232961156) (lf 136354475212896) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377182341) (lf 1035944469373599828) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630361895557480490) (lf 104465953521726) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 327687)) (node (node (lf 123708011454609) (lf 125354795368538) (lf 123708011454609) (lf 123708011454609)) (node (lf 14966972619) (lf 134702523645972) (lf 14966972619) (lf 14966972619)) (lf 8121147495) (lf 123151745089547))) (node (node (node (lf 1597587) (lf 123152416636939) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 131952938975286) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930389) (lf 8191264172823892541452) (lf 136904298930389) (lf 136904298930389)) (lf 3309863)) (node (node (lf 1302667) (lf 15301640246) (lf 1302667) (lf 1302667)) (node (lf 1432179319744348190) (lf 112163071672396) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15504007331) (lf 90166933454884) (lf 15504007331) (lf 15504007331)) (lf 3490145)) (node (node (lf 10537361555) (lf 117658213859368) (lf 10537361555) (lf 10537361555)) (node (lf 14497136836) (lf 1026938369496268886) (lf 14497136836) (lf 14497136836)) (node (lf 7449960527) (lf 130854232637520) (lf 7449960527) (lf 7449960527)) (lf 14228185172)) (node (node (lf 12013854883) (lf 1117024659453182064) (lf 12013854883) (lf 12013854883)) (node (lf 6107603027) (lf 1103512765488545886) (lf 6107603027) (lf 6107603027)) (lf 206716307161176) (lf 123156845821963))) (node (node (node (lf 10000375941) (lf 136347495776267) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 963886880033259604) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 7305703369191469744150) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 5435957257) (lf 117661435084876) (lf 5435957257) (lf 5435957257)) (node (lf 5033746499) (lf 1117015865776078944) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 972878685722574886) (lf 61029942616135) (lf 61029942616135)) (lf 3457387)) (node (node (lf 990879889489035404) (lf 126455381196902) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 44535388921925) (lf 123152416637018) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454063665) (lf 1071978764487606352) (lf 62129454063665) (lf 62129454063665)) (lf 1138794)) (node (node (lf 30239321546787) (lf 112163071557672) (lf 30239321546787) (lf 30239321546787)) (node (lf 1531272257522401300) (lf 7969732104954111623176) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195139) (lf 136348502523958))) (node (node (node (lf 1188959098322862084) (lf 16107405424) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1080969475564880016) (lf 131952938975322) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122609909481630) (lf 828753601639006240) (lf 122609909481630) (lf 122609909481630)) (lf 3162443)) (node (node (lf 10403094675) (lf 14362034262) (lf 10403094675) (lf 10403094675)) (node (lf 11953940561512599404548) (lf 8486511192379956658252) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500755045) (lf 909820590197129258) (lf 66527500755045) (lf 66527500755045)) (lf 3424633)) (node (node (lf 10671579287) (lf 1008918477186793548) (lf 10671579287) (lf 10671579287)) (node (lf 1062962225558880396) (lf 8855473106447699329120) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023669) (lf 126454307315814)) (node (node (lf 26940786647049) (lf 116554273030184) (lf 26940786647049) (lf 26940786647049)) (node (lf 47834326425623) (lf 7969786148149640167432) (lf 47834326425623) (lf 47834326425623)) (lf 3244301) (lf 1035940073810214988)))) (node (node (node (node (lf 1138821) (lf 125353654517850) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 1080990361923141672) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426882133) (lf 828753600296828940) (lf 66526426882133) (lf 66526426882133)) (lf 3195163)) (node (node (lf 7526974222789667537028) (lf 15033794656) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16644571321) (lf 116555346772022) (lf 16644571321) (lf 16644571321)) (node (lf 6913040483) (lf 7453250307880231714852) (lf 6913040483) (lf 6913040483)) (lf 3178841)) (node (node (lf 10256632915856606773254) (lf 136354743648356) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12027736546106338197510) (lf 1008922871877861460) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676941) (lf 999906881764573252) (lf 15906676941) (lf 15906676941)) (lf 1409159)) (node (node (lf 8265006124671624773776) (lf 136349911810138) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 16040845519) (lf 134702523777060) (lf 16040845519) (lf 16040845519)) (lf 974935) (lf 136348770959400))) (node (node (node (lf 872488965) (lf 1117015862219309152) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 12886311002) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 738671709728833556) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 1433735) (lf 16643981366) (lf 1433735) (lf 1433735)) (node (lf 106115691389105) (lf 1035944475413495892) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603338648727339044) (lf 828755801064947750) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424613)) (node (node (lf 121506840682651) (lf 126454307012648) (lf 121506840682651) (lf 121506840682651)) (node (lf 14497120392) (lf 1117010363385856086) (lf 14497120392) (lf 14497120392)) (node (lf 132507192058063) (lf 130854232637544) (lf 132507192058063) (lf 132507192058063)) (lf 14362001419)) (node (node (lf 1351717) (lf 116559775957032) (lf 1351717) (lf 1351717)) (node (lf 14430150867) (lf 6051207670890045292552) (lf 14430150867) (lf 14430150867)) (lf 136905708437688) (lf 131952938975243))) (node (node (node (lf 13221666949) (lf 1277992) (lf 13221666949) (lf 13221666949)) (node (lf 11216124826914795094032) (lf 1035944474071318612) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510338135) (lf 999900282413105174) (lf 6510338135) (lf 6510338135)) (lf 3547567)) (node (node (lf 9731940489) (lf 126457528238156) (lf 9731940489) (lf 9731940489)) (node (lf 15235326147) (lf 136352327729258) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 8191246172719034187814) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309935)) (node (node (lf 4228128799) (lf 112160655638582) (lf 4228128799) (lf 4228128799)) (node (lf 1495239061920104516) (lf 1080989262411497562) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1657386792259289136) (lf 16107266160)) (node (node (lf 88859811120685952419553286) (lf 123158187999272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311307415701) (lf 6272640657369000624136) (lf 119311307415701) (lf 119311307415701)) (lf 3326211) (lf 117660630179926))) (node (node (node (lf 221195) (lf 1572904) (lf 221195) (lf 221195)) (node (lf 417827) (lf 123156845903968) (lf 417827) (lf 417827)) (node (lf 53332689952801) (lf 8781442900588476366880) (lf 53332689952801) (lf 53332689952801)) (lf 3391821)) (node (node (lf 12013723795) (lf 14362165334) (lf 12013723795) (lf 12013723795)) (node (lf 15369543875) (lf 8855464088253328293964) (lf 15369543875) (lf 15369543875)) (node (lf 66527500754985) (lf 101166881767472) (lf 66527500754985) (lf 66527500754985)) (lf 3187075)) (node (node (lf 14966579351) (lf 963886878959517780) (lf 14966579351) (lf 14966579351)) (node (lf 1695823) (lf 9150666047623862812768) (lf 1695823) (lf 1695823)) (lf 2023651) (lf 136349911810059)) (node (node (lf 10920940892388331929636) (lf 116555346772008) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 122610110881991) (lf 101164197216264) (lf 122610110881991) (lf 122610110881991)) (lf 3162383) (lf 1080976070084001868)))) (node (node (node (node (lf 1138823) (lf 131950724382810) (lf 1138823) (lf 1138823)) (node (lf 1062946280693907620) (lf 1117024657037197352) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1549304248956297302) (lf 792710507210866700) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3178785)) (node (node (lf 647199) (lf 16107536496) (lf 647199) (lf 647199)) (node (lf 12752142506) (lf 131948912263222) (lf 12752142506) (lf 12752142506)) (node (lf 7181492323) (lf 792723701350400036) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 963857191810515078) (lf 16107044970) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15503843527) (lf 1026937270387376212) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 108864000032838) (lf 1957999) (lf 1957999)) (lf 442379)) (node (node (lf 2617548835) (lf 1080987066341130336) (lf 2617548835) (lf 2617548835)) (node (lf 62127843418129) (lf 134703329247300) (lf 62127843418129) (lf 62127843418129)) (lf 7986667575) (lf 116559775957003))) (node (node (node (lf 1409392645) (lf 1117018059967332363) (lf 1409392645) (lf 1409392645)) (node (lf 12819243183) (lf 131954281644144) (lf 12819243183) (lf 12819243183)) (node (lf 1558295504352788506) (lf 101165002719252) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 1695919) (lf 1572954) (lf 1695919) (lf 1695919)) (node (lf 869299194036617376) (lf 117660629942358) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 130307497435301) (lf 8191147093527231856678) (lf 130307497435301) (lf 130307497435301)) (lf 3408231)) (node (node (lf 88521223348365) (lf 11544002614) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291179273090748661770) (lf 8855446079352376918102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317645164718) (lf 999907975907491910) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 15033491552)) (node (node (lf 10773348921001831055364) (lf 125355869110312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14430134419) (lf 6051252706886319079432) (lf 14430134419) (lf 14430134419)) (lf 2007261) (lf 12886007862))) (node (node (node (lf 319495) (lf 13691486284) (lf 319495) (lf 319495)) (node (lf 132504104607919) (lf 117659287634006) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087631) (lf 82470352060438) (lf 6376087631) (lf 6376087631)) (lf 3260741)) (node (node (lf 11879456905) (lf 117661971955796) (lf 11879456905) (lf 11879456905)) (node (lf 14161633475) (lf 954875278302806092) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 999890383050244134) (lf 135805726941383) (lf 135805726941383)) (lf 3482023)) (node (node (lf 6375596059) (lf 116561118724180) (lf 6375596059) (lf 6375596059)) (node (lf 121509793849541) (lf 131948912394330) (lf 121509793849541) (lf 121509793849541)) (lf 16175186096) (lf 10469310471)) (node (node (lf 126455515504774) (lf 136352327729192) (lf 126455515504774) (lf 126455515504774)) (node (lf 9002984002601856041108) (lf 7453232278088559411208) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178761) (lf 125357211607140))) (node (node (node (lf 1269899) (lf 737320) (lf 1269899) (lf 1269899)) (node (lf 417813) (lf 126455380787302) (lf 417813) (lf 417813)) (node (lf 1585320401457250336) (lf 1071944679627030560) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178833)) (node (node (lf 5704425491) (lf 15301640282) (lf 5704425491) (lf 5704425491)) (node (lf 14295867589) (lf 963886874530332756) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642281) (lf 972874282441506864) (lf 66528037642281) (lf 66528037642281)) (lf 3383707)) (node (node (lf 1297089471455674384) (lf 116558702395476) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 7449747535) (lf 1117018059967381604) (lf 7449747535) (lf 7449747535)) (lf 1859763) (lf 12886007848)) (node (node (lf 10994736874783047434250) (lf 123151745499176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 122609976631447) (lf 8191246156226359771144) (lf 122609976631447) (lf 122609976631447)) (lf 3293455) (lf 1026937269984591883))))) (node (node (node (node (node (lf 548869) (lf 1117009265149542484) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 123152416636968) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191327264458147414166) (lf 8191327221019652587528) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326229)) (node (node (lf 9887797105876965343236) (lf 16107044904) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512784544503578646) (lf 1117024660526923888) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709890961569) (lf 828753601907441700) (lf 123709890961569) (lf 123709890961569)) (lf 3375445)) (node (node (lf 85771907383428) (lf 126458870415456) (lf 85771907383428) (lf 85771907383428)) (node (lf 15369543813) (lf 9150548947436481200212) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545429098570) (lf 891817192172601406) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1278087)) (node (node (lf 106113677893777) (lf 1080981568782991446) (lf 106113677893777) (lf 106113677893777)) (node (lf 7449731143) (lf 1117024657037197418) (lf 7449731143) (lf 7449731143)) (lf 2007253) (lf 116557292929064))) (node (node (node (lf 1335435) (lf 1035951066443415559) (lf 1335435) (lf 1335435)) (node (lf 3288719403) (lf 11543461942) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930391) (lf 999900281742016524) (lf 136904298930391) (lf 136904298930391)) (lf 3309861)) (node (node (lf 1302673) (lf 14362001462) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 131948912394294) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 882795693897973796) (lf 15369789635) (lf 15369789635)) (lf 3375457)) (node (node (lf 10404368998033136959498) (lf 12886179880) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13356277897) (lf 9150621005030519259220) (lf 13356277897) (lf 13356277897)) (node (lf 62129856897071) (lf 111063023288394) (lf 62129856897071) (lf 62129856897071)) (lf 13691314252)) (node (node (lf 12013838499) (lf 1117019161895043174) (lf 12013838499) (lf 12013838499)) (node (lf 12396716473473078755344) (lf 134705074077790) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 2039929) (lf 11543461899))) (node (node (node (lf 10000343173) (lf 131948912394247) (lf 10000343173) (lf 10000343173)) (node (lf 12819226791) (lf 112161729626188) (lf 12819226791) (lf 12819226791)) (node (lf 14832803997) (lf 6494001593950499291158) (lf 14832803997) (lf 14832803997)) (lf 3522869)) (node (node (lf 5435957261) (lf 16107700336) (lf 5435957261) (lf 5435957261)) (node (lf 1597507) (lf 136352327729242) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 891813892429758502) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359083)) (node (node (lf 990879889489084564) (lf 11544002650) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112163810721930) (lf 1117010363385987158) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856913489) (lf 118754235842640) (lf 62129856913489) (lf 62129856913489)) (lf 15435874315)) (node (node (lf 125355399856260) (lf 116553870131240) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531272257522516036) (lf 828752500516749320) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 210014640521278) (lf 126452897726518))) (node (node (node (lf 1630343) (lf 15302099044) (lf 1630343) (lf 1630343)) (node (lf 864788446912544912) (lf 125355869110362) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123160269340830) (lf 972878684917268506) (lf 123160269340830) (lf 123160269340830)) (lf 3260743)) (node (node (lf 1812111379) (lf 14227947604) (lf 1812111379) (lf 1812111379)) (node (lf 46734412128261) (lf 1035940071327088716) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108016365720617126) (lf 1071947978162110502) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619)) (node (node (lf 10805829783) (lf 131954281513072) (lf 10805829783) (lf 10805829783)) (node (lf 130305886822541) (lf 8855464099248444571744) (lf 130305886822541) (lf 130305886822541)) (lf 811059) (lf 12886179979)) (node (node (lf 26940786663433) (lf 1080976068271767592) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232775721031) (lf 8781397851398063046664) (lf 52232775721031) (lf 52232775721031)) (lf 3326217) (lf 112159514902604)))) (node (node (node (node (lf 548883) (lf 123151745499147) (lf 548883) (lf 548883)) (node (lf 130303739125925) (lf 1080989262411497512) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798001593970114710) (lf 6272631652368769122316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079)) (node (node (lf 112711552868493) (lf 14228488276) (lf 112711552868493) (lf 112711552868493)) (node (lf 16644571321) (lf 1080976068271767606) (lf 16644571321) (lf 16644571321)) (node (lf 123709958062240) (lf 8191102056431446442020) (lf 123709958062240) (lf 123709958062240)) (lf 3490133)) (node (node (lf 954848892909928580) (lf 126459138850916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8412670172895966150788) (lf 1080980466318393428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177957) (lf 1071961177267748926) (lf 16175177957) (lf 16175177957)) (lf 1105960)) (node (node (lf 864779649745649808) (lf 126454307012698) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 16040714443) (lf 134702523662358) (lf 16040714443) (lf 16040714443)) (lf 8121147479) (lf 125353654517800))) (node (node (node (lf 1597603) (lf 1080987063388209163) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 136350985551926) (lf 3154468903) (lf 3154468903)) (node (lf 16711885013) (lf 909804097522712588) (lf 16711885013) (lf 16711885013)) (lf 3408169)) (node (node (lf 1433739) (lf 15435874358) (lf 1433739) (lf 1433739)) (node (lf 12953575599) (lf 1117004870659801164) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 972867686445547556) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 711654513434574986) (lf 10469720104) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 118760544960648) (lf 1035945568885227606) (lf 118760544960648) (lf 118760544960648)) (node (lf 7449927759) (lf 999917876880851032) (lf 7449927759) (lf 7449927759)) (lf 14227767307)) (node (node (lf 15235080355) (lf 11543167016) (lf 15235080355) (lf 15235080355)) (node (lf 5704933443) (lf 6124949611188743929864) (lf 5704933443) (lf 5704933443)) (lf 206716307046488) (lf 125355869110283))) (node (node (node (lf 11074117765) (lf 136348770959466) (lf 11074117765) (lf 11074117765)) (node (lf 62125695688745) (lf 116559776006228) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332690034775) (lf 8191147084731138834454) (lf 53332690034775) (lf 53332690034775)) (lf 3277119)) (node (node (lf 3288604689) (lf 13690945612) (lf 3288604689) (lf 3288604689)) (node (lf 13356277955) (lf 1035953271506518116) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 999900283486847014) (lf 61029942616103) (lf 61029942616103)) (lf 3506539)) (node (node (lf 1302559) (lf 11544002666) (lf 1302559) (lf 1302559)) (node (lf 44535388921869) (lf 1080987063388209242) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138960) (lf 999917871512141912) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 16107044871)) (node (node (lf 30239724216359) (lf 116561118134312) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311307530437) (lf 8191093033839028895752) (lf 119311307530437) (lf 119311307530437)) (lf 3227907) (lf 136347495350283))) (node (node (node (lf 1188972292932182022) (lf 16644276344) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1080969475564863632) (lf 136350985551962) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1843297) (lf 747685506053357600) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 12013707411) (lf 123159664394326) (lf 12013707411) (lf 12013707411)) (node (lf 11953940565911115702276) (lf 1008918473831350348) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 57731273498665) (lf 999892582744703018) (lf 57731273498665) (lf 57731273498665)) (lf 3449251)) (node (node (lf 12819095707) (lf 1026932875696308300) (lf 12819095707) (lf 12819095707)) (node (lf 1062970472097464460) (lf 9150621011627589025888) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2007267) (lf 10469851147)) (node (node (lf 57727649128485) (lf 1008922871206674472) (lf 57727649128485) (lf 57727649128485)) (node (lf 52232641372183) (lf 8191147077034557440008) (lf 52232641372183) (lf 52232641372183)) (lf 3260685) (lf 112157300195335)))) (node (node (node (node (lf 1204357) (lf 126453166162010) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 1117019159478976552) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769431) (lf 8191102043237306908684) (lf 66526963769431) (lf 66526963769431)) (lf 3244315)) (node (node (lf 7527046280383705464964) (lf 15302230116) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819259547) (lf 1080980466318344246) (lf 12819259547) (lf 12819259547)) (node (lf 7181475939) (lf 828759099465662500) (lf 7181475939) (lf 7181475939)) (lf 3227993)) (node (node (lf 10256777031044682629126) (lf 15435907174) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12027736550504854511622) (lf 8855446078252865290324) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906676909) (lf 107764488405060) (lf 15906676909) (lf 15906676909)) (lf 1409163)) (node (node (lf 1008911880453079184) (lf 1026943870812586080) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 62127843434573) (lf 134702523793446) (lf 62127843434573) (lf 62127843434573)) (lf 974903) (lf 12886310923))) (node (node (node (lf 1409359877) (lf 125351439925259) (lf 1409359877) (lf 1409359877)) (node (lf 7449600047) (lf 125357211877476) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275530) (lf 828753600833699860) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309867)) (node (node (lf 1695879) (lf 13691781196) (lf 1695879) (lf 1695879)) (node (lf 106115691389089) (lf 116561118314580) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134550210374361710628) (lf 828759099599880230) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3457381)) (node (node (lf 86322065875085) (lf 10469851176) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 8412724221582542372950) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 1071964470836527172) (lf 132507192058031) (lf 132507192058031)) (lf 1106010)) (node (node (lf 2751766563) (lf 117659287601192) (lf 2751766563) (lf 2751766563)) (node (lf 14295916739) (lf 6124994647185017716744) (lf 14295916739) (lf 14295916739)) (lf 1121531563521802424) (lf 136350985674872))) (node (node (node (lf 13221798021) (lf 1409180) (lf 13221798021) (lf 13221798021)) (node (lf 11216124826914795094032) (lf 116559776137300) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510338127) (lf 101165136936982) (lf 6510338127) (lf 6510338127)) (lf 3178821)) (node (node (lf 10805715085) (lf 13691076684) (lf 10805715085) (lf 10805715085)) (node (lf 13624729795) (lf 1117024661869101168) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 7969903258232626429990) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375473)) (node (node (lf 6375612447) (lf 126454307012662) (lf 6375612447) (lf 6375612447)) (node (lf 1495239061920104460) (lf 1117018059967332442) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175186156) (lf 16644104312)) (node (node (lf 95668720124038) (lf 125357211287592) (lf 95668720124038) (lf 95668720124038)) (node (lf 121510330671253) (lf 6494001586253917896712) (lf 121510330671253) (lf 121510330671253)) (lf 3482023) (lf 12885639179))) (node (node (node (lf 352267) (lf 13690830888) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 1080987067414872160) (lf 1466531) (lf 1466531)) (node (lf 53332287299617) (lf 101165808025632) (lf 53332287299617) (lf 53332287299617)) (lf 3440973)) (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (node (lf 117111747289283) (lf 9150611993433217990732) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642341) (lf 1071957878195994672) (lf 66528037642341) (lf 66528037642341)) (lf 3219847)) (node (node (lf 14966841503) (lf 116558702264404) (lf 14966841503) (lf 14966841503)) (node (lf 5436465227) (lf 8855473108646722584676) (lf 5436465227) (lf 5436465227)) (lf 2023635) (lf 136349911965816)) (node (node (lf 10920940888539839889416) (lf 1080980466318344232) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 122610110881943) (lf 972878683709308936) (lf 122610110881943) (lf 122610110881943)) (lf 3211535) (lf 1117004867103031372)))) (node (node (node (node (lf 1204359) (lf 136347495645195) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907596) (lf 12886310966) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709622509781) (lf 882806691430170636) (lf 123709622509781) (lf 123709622509781)) (lf 3211553)) (node (node (lf 647215) (lf 16644407416) (lf 647215) (lf 647215)) (node (lf 12752142490) (lf 1035951066443415606) (lf 12752142490) (lf 12752142490)) (node (lf 6913024067) (lf 8781442902787499622436) (lf 6913024067) (lf 6913024067)) (lf 3440987)) (node (node (lf 117657878806662) (lf 16643981418) (lf 117657878806662) (lf 117657878806662)) (node (lf 15503909063) (lf 8855464092651374805076) (lf 15503909063) (lf 15503909063)) (node (lf 62129856929895) (lf 1071965575314260038) (lf 62129856929895) (lf 62129856929895)) (lf 1138742)) (node (node (lf 2885984291) (lf 1117015863360159840) (lf 2885984291) (lf 2885984291)) (node (lf 62128917192721) (lf 134703463465030) (lf 62128917192721) (lf 62128917192721)) (lf 16712130791) (lf 116559776407636))) (node (node (node (lf 4630618117) (lf 126450951569415) (lf 4630618117) (lf 4630618117)) (node (lf 16040468655) (lf 136352328155256) (lf 16040468655) (lf 16040468655)) (node (lf 15101305045) (lf 8191264177221939052564) (lf 15101305045) (lf 15101305045)) (lf 3375413)) (node (node (lf 7600842271574581133446) (lf 15033958496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115624272048) (lf 1080981571198910550) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099008066820260036) (lf 792724800862027814) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424615)) (node (node (lf 121506840682645) (lf 12886311068) (lf 121506840682645) (lf 121506840682645)) (node (lf 113813212455107) (lf 9150593984532266614870) (lf 113813212455107) (lf 113813212455107)) (node (lf 131957436039342) (lf 8781650087062056714310) (lf 131957436039342) (lf 131957436039342)) (lf 15033171979)) (node (node (lf 125905692565667) (lf 126455380754472) (lf 125905692565667) (lf 125905692565667)) (node (lf 1744981) (lf 6125039683181291503624) (lf 1744981) (lf 1744981)) (lf 1941725) (lf 112155286749191))) (node (node (node (lf 581639) (lf 14228357204) (lf 581639) (lf 581639)) (node (lf 106114751766673) (lf 1008923975818674262) (lf 106114751766673) (lf 106114751766673)) (node (lf 123710025162959) (lf 8191327228716233981974) (lf 123710025162959) (lf 123710025162959)) (lf 3342661)) (node (node (lf 11879587985) (lf 14227816532) (lf 11879587985) (lf 11879587985)) (node (lf 15235375299) (lf 8855392030659290234956) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 91266445082662) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359091)) (node (node (lf 4228112407) (lf 12886179930) (lf 4228112407) (lf 4228112407)) (node (lf 112713566560397) (lf 136347495776346) (lf 112713566560397) (lf 112713566560397)) (lf 16175169712) (lf 10470121512)) (node (node (lf 1035923583015338118) (lf 954875276826345512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002017000365523092) (lf 747672310303211528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211529) (lf 126456723202150))) (node (node (node (lf 1400971) (lf 15033172008) (lf 1400971) (lf 1400971)) (node (lf 303125) (lf 1080990365949755494) (lf 303125) (lf 303125)) (node (lf 12986944728738332016672) (lf 972865487422292000) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211601)) (node (node (lf 5704425477) (lf 868442) (lf 5704425477) (lf 5704425477)) (node (lf 15369609413) (lf 8265105231896812109908) (lf 15369609413) (lf 15369609413)) (node (lf 13282196226605860044900) (lf 8191327243009885143088) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408255)) (node (node (lf 1297089471455674384) (lf 1080980469271363668) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 5302214727) (lf 9150666049822886068324) (lf 5302214727) (lf 5302214727)) (lf 1728691) (lf 12886040616)) (node (node (lf 11745468587) (lf 126450683035688) (lf 11745468587) (lf 11745468587)) (node (lf 135804653068487) (lf 8781541966586139164680) (lf 135804653068487) (lf 135804653068487)) (lf 3178773) (lf 1026937272601968724))))))
set_option maxRecDepth 524288 in
private def p24553 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194c32f46a58d4a1b52362c6a50d89189e35286268c471b4c31146598dee19622b5c6e50ad5175636f856a8023175400845d18ba200422e7c5cf0021172e2e580109be301746f84e8382a23a0a0ebc06503ad3a1e2cf85b29b7b01fc6de4da3890a368a04bc07b012d13062c284c0868702041a1434781020d1a0edc06503b5076603281d883bb01940ee420580fe08121edc58707b5046e031811a8243018c090409580f60252049c07b0125047e031811e823b018c08e44bf8b0a12fa263c585098d130e2c284c2898b161426243e18b0e0f821eec58707b90f662c383d887bf161c1ef45b58b0616d22dbc5830b6d03de03e80f6825f01f40974e858b3e37220efc06503bd379603180451bc918ae0b380630c553a0e03a80e702493a0628a85c09cff0f144524e6f80c6059c7374e3982b601741418e389cfb01340834e7b82d612140c8432380ce0c8a328c6a50ca1184e37a86129cf306ec6b94e7782ce02fa2fdc2450a8502862fd80a09bff01140308dfe9ceb01246c24e7388da395e21284909b4f01246d34e138022395c2f640899c260222737ce6f023539c6031811d1cdf005c6f246058da61812736c6610bb939ae26a8e698dc21af2598cb4d08aa2cc26f8c22f1be119be37b866e9ccf01fc11c80be868b02041a24e6584c602fa731c0df0321383e0508e0f022d0d2604083489cc328542958a189cbf38740c046c98d921be437f85c29cbb00d40444e5b86ee016416683149cb3016418a45f5814217d437a867d074501b602c800700d9395e37385ce9cab016408b446788ea119a729c5e10d0139462fa80a08dc31be4370856a9c9f0324037c05900dd39362f0863a9c9701640364e4980b200ec0364e4788ea0e92327c6d30c9d380e0508e030301382630686168b9b00440508e090b9918de35286369c8b08fc2a14e4380c605d41fb811c8cb71b9c32d466b8ca619aa709ce13014117de2fb80a09c170284705812488cf02841d284670be9390611f85569c7f169c1484e3d80b2030c042806d1c7717842f64e3981d2045271bc3b3089e10e236dc0650db538d61d683c683f701dc0fd4e338c1a1882718c061008e37926d2c061008e3692717c261038538b634286530be517c631b86a50be138ae06c821304cd385e03d80d90426385a0ebc23b03ad18c636e86308db708ec36d4e298b1616aa713c6ff0d3b1be434e4db388f636cc2d646ed8dde1bb22fec5fd01411a2637c86889c4b062c1614e238b2a11542e34e2189da35ca6f6c0d71bd91bee37e86fb1bb9387e0d181c28c671bd43194e1d8c42178637385e08bd71bdc2f54e1b9ac21ac270cc4b51bf315ac6fc86b09c2f013c04946358dee18d270ac18b0589384e2fa86f50bd119a60228047029517e62fc80a08ccb1b9c332462d8c5a1a943344e11869e236231ec0e90c7901c602380708c7b18f4050460d8dce1832707c60d0dce17e231ec5fb1b2e04522e9c5d30c7937b603d813d1bd9182637a86089c1b01ac6f7c0a11bde17726fec06503ad186636986188c5337f431446158dee1852330c6f50cc1382e30a8e098dee17da703c0cf1c0b05ec0508e039bde1872700c0a704cd37fe06a80708c5703ac08d460f8c1e1b4c3154dfd8dea17726fdc61f0c031bdc3004df98dfa1b7a6fbc0cf0c71364e0408d929beb1bfc6f9c6f90d910726068817a838b071400c81c89be306840e9463984a6028431c8def8dea17d26f6c04d012537ae03282470db7068c0eb45d78bae1b6a6f4c58b0b8a358e6b185a89bcf006c01781c29bcb036c0384de3872211b26b3c58b1acd37862c382fd088a0f626efc1ad035e16022d9c583085e16ca2ecc68f0b5a176437945db8bb61bea6eec58b0b8d190637c86408bb7176c37485ac9bb7162c2d64dd9835200c26ebc5970b8d192637e86489bab10642d64dd3875a0f226e8c5a10b0610a42d94dcf84e6074414246e38dc615aa345c6ef0d153736343869b8dfa1a6a6e5c69b0dfa1ba26e4c5830b65371e0c584909b8b0fc434386938dfa1a4a6e1c29f054209dc1024dc184ca097405f4dbf8ade35da6dec241040936ee222851506120da26dcc5c30a9e1bec37e86d69b6f16a46dac4791b671bb437786aa9b63161425f85bf07b136be1d583c69b5b069c0d282a29b570a7c1518da980fe069412182049b470e446d14da780c2369606e807086830b5c1a04da387ea361a6d0c08107160b5c1a44d9f820e00ac0e34d9d872205d420084649b3702ac05d81908003001c002800106f20fac18981171b33199c6cbc6d30c1d365605880b7006106a60d381a90b01364e1c683489b2316842314d8f80ce16cc2cf85a1064536362ab855f047e362e1ca80be9b1311041b74d8782d611926c2c0db1b0701840384d8181d604220ccc44106e5064e0cc80a7032516e621885b89aff14642e04d7d8b0616e26bdc3a10cc2119e37a867c881b08fc2a0434181020e2c1a04407881a15dc203446388ce02ec2314d798ae235de22485c09aeb0ce42854d738b5612d46b8c6eb0d671be43594d6f8ae235b628c8d6b888217026b4c3390879359e2d58d658b8a358e3748d618dfa1bea07bc0f7025d357e2bd857709ca137c12481d69abb357458b84151679357620b84191609356e2c885ac9ab30edc1dc803083bf06ac12081de9aaf113c6aac3b3086d) (q (ReplayFast.packedGroup 6 0x3fa615b829c9fcf035c09980929fcb16041c782df06853f8e7778fd49fc31b1c3504fdf8dd61acc2594fdd8b1a16a27edc42f1bc13f662b382809faf125c2594fd5888612327e9c4511fa615942b186c90a0d3f4e2288f431f913f460dd82810c86191435b868f096a15941e44fcf8b1616a225cc565078612e27e6c4a5097d3f2e2908f27892e3c9c2834fc988a210da7e3c4970d621aec2834fc58a3e12742834fc38a32024410f4fc185ea0c1c0184e698a3e12747344fbf83a233423cac84509e61e527dec0fb05013eee34983f29f7310a42db4fb7845e19b27dac59f0b693c2e1708f0a9f67009c6fe4fb18ad63ebe34783c69f5b11241b74fab86a60d346104fa980f6005403f8027038e08827d3c4fb1ae53e9603d807f043e086c28b8f889f4710ac1ec4f8d80f601fc1308f8c9f4316fc10f4f9980f601f47cc4f9f887e107c7844f9d892e12d27cdc4fd0b553e66221818b02913e5e27c84b49f2b0ce421b4f9386721432316c07b004a005403e862d02893e462df81489f1f113421c4ec79d8e08827c6c513043d3e2e1108f89802a009c0e34f8788a210e2755c0351d553e1603d807d0b7e0524315814a8b6f16842db4f838d7e1c027bfc23b1efd3e0602880968bfb01dc11385fc9eff068c0ec4f7d890a11aa707c0e91c1d3dee0f98cd09ef3036410480969eef164c2e24f7581be3dce0b480be9ee3037c7b7c16b017d3db611c82049ed730a401e8c3c8df71bec3744f69875a10e27b3cd710b553d660318f589ecb125c25c4f639dba14227b0c5511ebf175c3784e6d9cda0c4a7aece2708713d6e14585b69eb3019c2034f57806a0d3c0434f55886a0cea704c0e71c113d4e029810c9ea3056407481249e9f394c1d14e59808239627a6c07f048602fa707c05b1c1d38260ac81251c12045a7a5c08f043d3d261c384cd06293d1e0b680f302393d1615381f905393d0e35187050d421b1c29085070ac2170a296c21704df036404b426984de02a4134445d88ba14b42e14f41889202440a64f3f8826338279ec34d08f13cee24a84b49e730eac20983c89e6f135c79ac6990d61386624a8e189e671ab43824111887e0f62085c111002e042a798c5210b893cbe17e83e09e5b12fc17083c69e5715ec25f4f2984860aca793c4b31e4b1abc3654f238a1e157a77fceff06b13c866e4857509813c7e33c83589e3b114423d4f1b8d121acc2598565078d3c661d58f178d120f1a78ac5850b813c4e04883729e2314742e14f0f876a0f72786c30307c13c2e34583c69e130ed41ed4f0786121312782c41109113c0e290850a9e03062c1604eff8d7619ca77ec6a908f136c61818db09df7114421d4ef98dd616b277bc10507bd3bd625484a700613bce20c83c705c20dca778c07900ee142a732c25b1cc93bbe0c48185017d3bb621584889dd709841614ee98cf21a82773c2610ab53b961228ee3834a0812770c07900e60d5a76fc07900ee3b5276ec6ed0d950d5e1cd83569db738dc76cc69f1daf1bb42d64ed5892e1432769c3ad08793b4603c83830cd93b3e03d80d7017d3b3600b81c29cd339a426b4ecb80a202520ccc34506920b440cc4ec98bd6198a763c585038d3b1601d80cb03e601aa328c5fd0ca20ab2761c443029939b67368e4a9d83011404a43718a320dc275fc0ab015214fa748c0851d2205f275ec16d02353a36063803f1d193aee01680ef01e20c8c26dc4db09ba16026f6c0df1bda04f40268217012a044475cc4451d6f161c2e04e3980f6052a705c4470b810b6616d82d90b0137c603b82311c15183e220836883a70a0c71c860f03a5045614180e51be2183c08a4eb58d7e3ace34f84369d630eb421b4eaf86f619b2756c03506a63aae7258e3b9c76021a754c17502353a9e1a983a29d4b005c6c14ea3847e099a73bc0631ced3a8610a85c09d3f08cc2fc4e9d8a22170274dc2b1017d362e0bb8d8a9d3310841da8de09d2f11dc1d04e9585920c4a749c17d010e3a462f5861e9b17092c6c545f1806a030c2f84e8f8bd60212746c353010d3a2e23b817c9d13045c6cb85d09cbb160c2e04e3388e60fa40be8e33022d39661e281009cab36b40e14e51859e0c8a723c2190b8118a63148df09c7b17840354dbf8092360a6cfc2c90629363e24a8d728dfb0bfc28a8dbf097d17c604285f103f90b560a085c085a70b5416985808df3013c10c8367012d1bde0ae866c8deb011c6c146ef8d5a11e2316c10d088e05220eac1d50c5a0c52044c07301111b9e06683a08dcb0dec72342578456095a371c0731c791b7e2c18d8e8dbb014c6cf46d582a63952369c3791cb11b360398e5c8b73160c2dc406b80b201aa092c0750249074e02e81d2824f01d4093431580be0c52042c07301090cf603c833c8627017c189431780be0c5a0eac05d03a9045e02d8116822b016c08a433b80f20cea043c073010d022e039808a86ab0e6c1aa41fd80ee07f2038c06300e11afe37786e28d6b1bbc35f464d8dde1932357c6ef0d6919d637c86748b9f1b9c2e746978dce1a5a301c6e70c0519b637a8e508b971bd42e546558dea19b2323c6550c8d1ab635786ac8d471abc351468f8d5e1a3a33dc6af0cf51b1e36e86cc8d831b7436046798dba19e235bc6dd0d6d175637e85d48d771bf436346998dfa1aea329c6530d311a1632986848cbf) (ReplayFast.packedGroup 6 0x1b9212bc0cf04ad1b8e01a86e28fb710fc7d141ad835a076a3ebc37720311f4e0b890268f5f00f480b47ad889233523d3c16702391e660798ff68ef713ac79d474b81e63af2366c0c30d9908460b880f6841f1d2c3e982110f4e1dec3da807300ee01e460d87990a2e083c41d8c111dbe1b3c33d8359096230ba3bdc2110f4e01cc03c85130a1e1dec0e28c108ef7143c289877a8f4f1d2c3ed88030f6a143c3a587db100608443cc834b00e601dc3d38345017a081401783468f4f07143bd8c0e8f3b127428642118e961f6c407879d0b7e035c24687d304221f5c3d684510f4d1e763e982110f6a1e641a58097009a3e042df807500f2143c3d78edf0f4e1b3c351843d1da60ea41ef879c84231e642df85bb00f201cc03b85170a26391c108883b192a3b7c367867b06b212c4676480f8e961f6c3cc834b101e02ac1a2480f8f320d2c401880f012d1dee3bd81bb0f5d200e3e9879900f201cc28b851310763b7c367867b06b20b9440187f9105e1f5c228881a901f006c1a347f98b7e3bb23edc74b089a1f5a3ecc395048a02fa3ebc7d300ea01e43eb87b50a1e1ebc76f86cf0d4610ec3d347d780ea01e428b851310763b7c36786a30876206a3e9c8490a261eca3cbc39b08f11d9620983c68e971d943a5478d8f66145c41b47658f3216fc03a807900e61e5c28b90490d961b3c376867b0d463b841ac82e10eca1f6c172878d0fae1fe43e983d9075210f440747d3882241643e988328faf16fc24684890316104421887750fa713dc7e7478d8b7e1f6477687d28ecb412436786a300ea01e4226876508761f5a3b2c44d0f321e5c28b807500f201cc36586cf0d8e1abc33d86a30e063b841ac843b0a421d9441184971f2e1e323b2c44d0b7e170c69f8597103e4164248818b0ec9418621584908f2f16fc03c80770ec21e5c2908f030d9e1b1c33d87031dc21eb40c58491091a10c42268d3f0f71417e37685aa8fb71da43ed882320bb062c7ea505b834637f282cc43110460b9421787f88f33416428b85150f31416682c87e90a321eba82cd05920b6417428887b4a0bb1e6482dc5130a321fca82cd0590a321fc476f84970d961abc7cb8782a0b31ecc76f84970d961abc3bd8f9783763e5a82bc42107b141561ec90538aee3722828cf030d96413e3768e28a09b062c825c4310921412603c80771e05411e6f986d90aa1411611d81dc8c5f07dc79d86b30c5d410e0158017038d41060d181da9dbb3b742d6503f8afa139270fc0491c3d40f6122853ca0770e540bb8468a0730b947b25037887e0f6a81ac0df091d40ce15182071b55378e1fd8de2a06311dc1d24ec181aa3b02817c0471b0140b64a0894b05ca250a815c58105a612b625680309ac7162c6b185c2a0330b2c1a6833a9b7b06ac6de4c899912079c80c5029808612c41765027871a11a2812c9230376252a811c0df031e065c133826d2043110c789453b82e60aca29cc539017a14ea326c5250b8a1c0432686b5050a159c26b4f37892a3cec2928f36a03f08ec0ec4fdf8b1a12547ef85aa9c9b39342d5501d8e7a019c031841308321ccc3ab8407089a11fa78bc13301293a4e1d68f168bb7176c2e14637807a3a4a2fec1c3098907ee0fd86370bf9406e0b083ef022d40660f18c98a02f03140434e9d88823a72008c6850021405603380650b461392809cf5f0a9d40462c785aca0031bec7144f138a2617020c0c153030139362ea86e88c87190c31881f697e312942604be58af615d420544e797e22f92271c4e70aea138a707c5a3200134fe2c585c299ab14647894c8b82b2383a2d8c4491d3911fe69f841108fe019c0308023002616c439e871b04e610a421783310e661cb417083ab0b3a0f1c34386890d523354393830f07361d44287855f1916130424985d499ab007c009810d0e0e11ec38a81791e8116c62da859f19aa1d142d880651c9a333a807c34b061d403628784bea01700ec72582ed0cb2177a804c4950965401e13082c49d933b240434e4d89a234ca6ebc5170b8134fe0338061066532e61398d3e98870fac6214c89991207b465c4bed83c2078c5f642559c9a095269fc4951e76166c6fc4d3d80ce018c1da840a99ab02dc05985a108d511fe23f8bfd816e02cc234447f88fe019469f8bbb17fa338438781eb1a9d312e32c82ea97fb01940318bfd189611fc7428c078e1e401c38d4bfd9a7e0fac23f8bbb0e1e01940338cd503d634f25ddc06700c601846038bbb07d62ff269fc47f00c6019c203873299cb34fc6718cd5099a339269fcdd71a7a133c69f4dd789a2134c6a945b180ce346a23fc4110e7a16c438d87230b6a15e42d0873308fe0a9c6eb447f8e7a0a7c160812302f211fc35487370d3a38da6ebc6ef1bad16c639e85b108221c6c2cb90090b861bbe3778704a013019c032851d09ce1d14295874897e307845f8500783a21d12717c20704cd322e00980211c5e0a2a5e5cc8b03d62f2a802c1e703c6325a801c517098d30160f18c04a003019c0328fff894a13927fec0130042071a7fdcd83003237f2036c5e30cce01b41894ff98af615fc0d94ff782da0fe408e4ff5888e0f6271ece3d0d013fce00d8023005200bc6ac83dc9fe302ec05581969fdf02ac05485429fdb0d7c6efc2d106851a966ef8dfc8ce30cf429986a50ce13fae0498d77012d))) (q (ReplayFast.packedGroup 6 0x2acc0e3495f8d922d844af848d0b8225842b982a31576063a4afc6c916c2257c4ae443b824610ea4afc6c91cba2d8419b895e92c305940b482a092bf257c4b04dd5875a267a4afc9692142257a5b0c261043a087c83683611c8e0d242b9802d05462cb614e816f025d2c667328f4b017d2c5e1a482df097d2c4684383489577029c55d4b0b810235641ec83db05a2040c0184ac581760aca55dc12f015600b41a44ab588aa2cb2559c017003604bc05d8348861711141858ef693ff03b4083492f8d3a3bf23ced01915951b2649781f9066e42c485b8abb0d921e744ff8ab91e061b2c3768e2909e235bc55a49ff957242a4559479d8d922aec85b81f920a20cdc3ce90ab1e060cdc76a89128f3b2b148548ac08d932aec85b8da103f20cdc82e879d13fe2c44364858b105e3c0c58589ee8d932c5c6b786c896232c3c4f6858b1e062c2e36586ed1f3527fe048844913fe2c2c41790a916252c2e0fc8b1f162e3b5436486cf0d463f2477d8d570752048c582814b216a05224ffcb0f21522c2a3ced05d066e2c444ff90ab1e06024480c879d1ade2db24ffc3371632162c78186cb0dda27fc20c8f9b13f927fe7e78fdd09fa35bc4ff4b1981220cdc5a7858b08323bcc2d64b1181220cdc58890ab1daa3c0c80c8b6696232c442c58f030d961bb48548dd516912c465aa8b4f0b163b7255dd0b708922d845888e5d15752c4622483371cba41745958b11105e2c625b0d0b703f242e42248e5d066e2d84855850d092e3c0c5bf4b618892397419b8b5716c2125c78186cb0d5e3e5c50150bb84e60a0285cc2ff0f5942de85788c511ce024482e833711fe40644845077804641da85ac5a30c56103a859c449211a10442448904a11b0eb48464edd8832125c76e850ca163372c49750af8892397448f4f7d852a2e52779c6eb1de637cc7be50a989ee42a236bc6bb0dad42b62248e5ca1570eb40488449066e1b2c367868b0d463b4c091814b01f639341e550a99c9a3f2a6e5cdcb0aad4296016801b021942362d686eb0d121a741e48ed301f6048c0a55077816e0d22779c4490dd61a24779505188923c5280cc3ad0892420c34f868b1de5393617087ac9b970e3c1a482d10f5935ae2208488933f12742c68e4c931f168420249898d1e1ae20d8c1b1034a1302497cda103f20cdc0ff9077125e26242c28dcb131e35ac828897c931f1614846899f214a35ac78185210b161b2c36386ed0e06170c4c7882f0f3a35bc4cc498f9316106422a8fdd130240644c750a78b1a3b747e250a5932242846b5899aa143162c20c90939db2420a4cfc9ab214a35ac4cf508d9352264c3ce8d6f134942162789095209f413c3804fdd89e23f7280cc4a51e0b168c26f479d8b2614ac3ce8f050d8e0a9c80c4f05875a12742c9879d0d961b3c35f86a304e2424c7694d6f85fe3f325d6c16d01e604ba4cac2e11f9926362b483c8931324bc83b81ff1b420cdc6e581f9131a11046b785c110d642144c489951e06162c76e499588823c124c4c56d132a14845d6845b131210942025085935a25fc0fc89a31326162c24b83ad0a1a1b2c35f827312b5372e1c7853e931b372c4c69051a11a25e24c6c98d133e265c828899c931b42148528419105e42844c650a5905e2652842d0851345372e4be8dcb1335428e37585aa9b9726a44c889ab1b962682828c4f720a1417e82f86caa143125c27b850d0d961bb47e74dcb8b16106427b8dcaa1370a9c849c123053d423e2529092925f160c2e0835d211e0e3c05590771b42426c49746c9a1122c9458785930f3a1144364509f9be6427636c854ea1370cc4263804920e942562c985250b8524be2c185c1088208040ff8da103f20cdc4359095213624bc846509ba116142c3658997126226743579099892e3e5a497d0991e0620bc36586af131a24bc4c781bb0ef542668428b5516ee420c7f0879ca10b125c28686cf210a264a84bc77b0aa2078426b5091a1222ca284acdfd09c5423e83b85830b820d8484750938b3e137a847d08f0692006c16882df040207fc6d084bf038e088c13680dd066142462928b22a11f0d2400d82d11b42423c12f9074a11f0d2416882df0036080411184bf038d42364bb882f12fd422e290852b16d94226290852b16492bf6228845515f941de83b9087871e155a6e5c5a9075a372a842c6a321070eb47e45081806209e483fc3bd0b0141ee1d6907b1da541f64b184fb124d41ee6e683c69673116c59c507988a2400283bc80f06920b44131801b1b4241d66c183309b97372c7e45073892e39e627d8e78a0e3006c0e3506f84c2157a836c38f0ab541ae1218fe2a0d31bec2d650678a4213dc6b1506588aa11ea831c1a50989416621884889bd314846f450279e06148436390198e06171280bc1c109893fee2928f769fef059405f4fdf84c2203a7e9c4d11ac53efe2c58d729f471bac2d44f7d8aca14327bac2450ab13cde14882c09d8f03b40874ebd882e23720cac16503293aee1468ba48ce30e0c3384e91818a3a42719c1571c6537c60ad8df09d5b13ac79b4cd589da3f7a31bc0c50c6d32562dd8ec680db03340364c1b89ea3efa608c0c902f904560af811483a708d40e94c0f87263aea419c23b1ff520be2908fd2904708f47ba481f82d63df240dc03d0109203e288855e9007031c75646e581a2) (q (ReplayFast.packedGroup 6 0x131a22eca6905be29dc6dd8a4506721eac514845d09fa26ea6b7cf611c5135361da842307b129ce29284f10a9d29a622387d38a1e3c5216fc08105be0e343e98469131f02e40bb8dc28d5f14546b742df9136091419b8da114e60b7c4c78e81068a0e3c8478a6114ba1abc5344a6188a220bc53d8a7e85bf29cc83b8447113609145308a6d0a420b7c1a2834714860e3c017801b07362c2c6a684550842297216fc51506120b7c25f4a61a0ee3684223833708a220bc543858b14f629fc2528f11068a0d1c05d802f005a006c16e8b0b082216b408d86eb0dda1a742fe8d570af2103c5304f118a2a0c2425f4e81888e16147404efd88aa105c6b14a739b42226c12283371452299453b8a7314f2263c70fca5f0766116c7a1843694e729943d58da1066e11742788a73060612947e684c30a2a0d141c783311c3e138a22ec5210b2e38a46b386eb0de21ba415482ab1be6175c6b08f030a0e15442a7845d0946034c0fd4ef988b6170a16fc57b05bd10f6091843c9dcf0b441a3498f876a263a185c5ad0de61ab4228847885bf111418483df0a2a41dc2be84a905be090c1a480ed01760c2c0974edd809a024a713c5111cb92ad62288ab4931f108c4c746af88aa29ea122c2450d5d37d609182a70b8e389c77d4b3f88b6114459f430b888a0204185803105a20dcc09b83de84870a8c14f8243040909161228d798a223ae259bc45b166d2d861708aca962339e44d74a2f8a1e3f324aec38f0ab91b2e36586b509ad17f6228869f0e023bec1aed09b1bb909161ae824514ae0d7412286af1fbe2ada158c50f0bf9091651786af0a2241dc6d08081048a1abc28882b10b0635dc1ae895c945f1abc28882b10b0628bc2e04aad8a1e155a158cd790562143c2748fdf1621288e556820489d3143c1a28347071e3b9c2fe42b19af213a42888fdf20ee368404082458c960e3c1a4802f005a0b7c15880b9055e091414e82a10ae635dc09742b18a22150c2af826503ae0ac42bc84e4856302fc10282b10539192e288855689d335e41ae8da1068a0d1c05e838f005e0b7c6e5820509d2372c52d44e9871e372c511859104e60e3c6e580bd066e2d8427485790b460a7415182a70246192c34e8a4f087a0ecc526464b8c960a140e584e296c3372c5298b6114a9372e2898ee69af30d746bc851112ba372c5194d79868a0e3c5198b738a26155a5b0c58b09da417c7ee4acd9b6a3f3a565cf671fad29ee7ee8df514f52b0e7d786b8935706ec4d8479d85ca41ea364c13b04410d761ae85110d5f0d1c1a28da105a2006c055907489d337f4274435d8d5e0d742c186c9129e35dc86246c986ba160c5b0435d8d5e1b241ae879d20ba253a3cec79d088212347a58acc8f3b3d2c1a2435d8d5e1b243ce835d1356417456a435d866e162c561844106ba0244244841121192b0e1a2838f1dce23123cec99120ba2b0a364c6af0d921e72556c4a920c51e7619b8a6b155a1e745b94aad94ea162c556479da1422a12364c6af15961b24130879c95970d141c78ee715951e7619b86af1af20244561879d215d2b2e19b8ac31596428456a4d799336264485089aa8d5f1abc6d085571c820e3c2a183490b3e00bc16f8dfd09c92d862e090c5145f11241ae46af945e1abc8628441091a421c566d07701020d240cc801b01ae3fac7f380930ae60a8c835829e9583125c0dd84b4945f43146e5835c8d5f1abc5178b1094f714ac2c985c2945f1abc517905106b928be83b8347005e00b45b046af866e1abc5608a7b14de0eb486384970d4628bc13985970ad52b066d083370b162b3476e83ad158243144a48d79089217042b68ef9082210542028a5e9df3125c5148ef384e61b8477c4edd94ca0cdc20c84970b1616b43758df31de539361728f1a959b299c8508a7095830eb424b858b2106114434f86a10d461afc363870504e23b547a28ddc955b420c22886a30e0a274e78885568d5f1abc130906d068a1b261ae86c91f851abe35789d3159a0cdc1ae86c9012208840da8ad1158e393484149d393a6162c19b835d0d92024411081b5155a125c7d389d4955b162c8598b4893a7162c19b835d0d9202441109019036a2b0486689d28d5f0cdc5568acd15a22b1c841869f0d5e2abc77e9038955b22fc2c5841921262b0424b8aad05ca3b7427d89d29c9b1a7c3578e4d1ec9433624b8fa6a197006c6c150c982460a82863ca6f210629e2588c5fd162143168438344906703744194df983f23b5225cc2e5092e09fc25c9039078237e2861c4550b85430634c86e89c4312542c68e20a17f09cc2cd85d49c8339042af4e459c8a157a85ec57d1b5542de24981b5098142d62d08dc89de73bcc28350b188623722855cbf109c61b6c2ae50a9882a106459b45fd805e006c2fe4f4b817a02ac7a54fdd893a14ac2834f4b84ce41b22fec2df05a217f277ec1bb13b93bde126821c9de714742ab4edd896635c47e74b6181023f0425f84c705be07040184b199f8212fa58bc1bb1e7512e62d686eb0d661a2425c83c6957714742ac4ab38376249a4b0c2e51b5d257e196804b06650d764b0895f06ba2acc05d8b1695671b244b0895f06ba2aec83b8ab30aad2aee14e857d097d2ace040838f04962c624b0c6c916c2257c1b0821f0442096c4b082b3017605bc1a48dad20e1258614e82a104ee) (ReplayFast.packedGroup 6 0x13dc29090670b9237a46b7854f08ae11643d182a9218d28862108a20944b125c2c58b10943f40e450f84970b2239e44d84a2187b60f6408286bf85e600c2256d0390e2a09c425690c521a6125c2c5845120ce39e453a8a2d144a35e41d98a210d7e0ce434f8d5694eb3bcc1d989b6895b40e424b90b30b1639e44d789b7217a26d2255c5a30b0212ac25643698a220bf41b447158e2a29d424b90390e2a162c73c89ba9e13116c1ae4a5d85ee0f7a38ad03914ba1064208871521a5335627b904f1a491c567a290130e2a223c2c38447076a3c241ec810505c2335444c85a32055434e20b889094bb297481c90d308a2162c2d6835d0aca39e44e050d3a072125c2c58e7910e143462d6847b88a211ea867c3ad06bb1bac374869d1ac20d7421c4f3783f237cc7f345f581a217d223dc6e90de635843568ddd08f60a9c0bc8f369db341a4153829f02463b62834c58b20d14336153829f024628ca52eca6b14ba40e2864c22b218f034c31c44b98b5a1bac34482e509720f32862ca6b14bb162c24b8e791371289e5278a2714ba42f61d58ef2a167105c20c8a4c9f773eec3744a33882e28ca856c4211e1140e613d889e9fa338b41d04f69892e0eb47794ed99db23da20fdc22703f53bce2c88ef29daf3e1434f4d718b5235c47ce4eb3882a23ba53bc6930dd129962ce82730ad5297e74080be948b07e42864a29931240e213dc13904f629c413d8a751ba209ec53b8a6514be125c22d83b3148a28a419c8f851d6529de13d84491c4e125c5328a5f14523b5c53b4f4580563d1276bc5950766116c76b4f8584e6167435f4f838246051a788c4f91fa13b5e1398f8299533e1476b427b9ba204e444b813908c6224c13d889b216609148578451038a3c4465450839e8e047c0158279048509ee44d889308a2125c2248e27215a06ec13d89c3136e26bc2ca90829f073e0c6e050ad8892389c85650b3a15a42be0dd8870a15b114444e90ad136e28942cb909aa15b1654438909b8a4213e42e190939c363e724b0c41312c1387e2248e268b93114424b85210b92387c2e1508d88a2115459950839b820ecc7c1506d88a211544764fe7892e14227f0c49d0b36147c7dcc1d109ad3d9e1c684649e7b3f842834df986720b9471a907b0d1a048c3638df905453c7e1458fb89e0b157c6d3833085b30b641914edb85ca38d44c484ba9daf1024205839108d1370e00c802b1dad359678f86a098f301340864c3f84921a92616c4bf00ae070a53dc3ab1f6128e66b285ac9467163c76d49d3872a11923d5c44f11ed1b0e19b836889ff1bfc4e944e9871a0d1216fc5211add06c630086628273226c51981b105be22546e8846311260ce4228882f14f6227437e85a7095e13a46e187ab1a8204ec09c813509fe30b461f8c790d8603142f5881a93a7165422a89d294671bf44464a3188aa425216fc89503620b7c5198a3b146a11447828a310672420c4178a7b0d3e28f451c868b1d0a28bc2088f2985c238d2782c51521593b5e086906c9d270a8c794829e9beb0c1c26147ab9fce143c3d584c100ae39526e0c5210b2e170a528c38d068529062528a4083631bf40d88a5114dd2a067828a79849237f2528ca3f14f229445254a69863e0cca528ca8506721eec3db8a6908a2143c53d8a811f9a2fc418382f51ece36b42af8557025614d46e041b18362224a281c1a51ed906c637e81b10a062252355c5cb0cae0bb2281c5030832162c76b85ad0d561bac5288e9294ab12942614a518832114479e90a094830c7c782479f8a1e2fc23cdc50f098d06c65208a5105be295c19c858b08a220bc53d8a5914aa1e6c3cf850f145e2fc418382f51ece36ec0d88dad1bea0a72520c2df1481294616f8a50a0ef19e43464503875a10645108a4704e6164485084511dae16b438086eb0b86140c3705075824a18642e84db59b6a16b2836c1470296035c04b506b875a35a2831c39b20bf14842a75057867242827c3c3ad1f0d3d8e7b185aaa0ab09dc14e464d8b2e1932828c2730b220a127f3c57d0952090a4c7c0ad131d353e03e801d1fbd06c60d88fe698ff351c63f84751a9d40666dd829c9fcf3f9c7b3501380fa009c1214feb893a147c2844fe7816a08126a1c4510a560ce46a14fdf853e0a8403f8dba9f5f01f403f82a09f4f028c05681970c593d9e6dd80311e8b04b41214e39815611926ddc27704f200c26dcc07d1c71353605e80ab04d51c1619c87049a4b148469f42df86060b7a534c339105e2a1a16fc2df08c629861da844720ad24be19c882e8e0b113c4978d568c7b016c31e42df86060b7a22ed0131f9d0b7e692845d088e0b7c5358a6f1cba35346e18a270a2a297453685971486115429085c307361c1435684790822415216fcd2508ba0b7c223845114d236e46dd8f4514922a1c19c8e8714c136e65418a851cba28ac28a8597148e0e6c7438a7d0a4a36e427989c09c3f158c1538509087207e48644d2585be117453484471c3e34945358a6d148614841cd8f651e9629727b2c455082e1bbc69f4f4b876a415a692c89b1a4a3d164178f1186722232692c45114920ce471f8d24984f349468a8351184d3a060c382c29c3f0b7c6dd4dc38a1e397222ec45d14c90f3e2bb83cf1b9111761818a7508ba29a422386fd14ee29e45228d4d0672387a3d5c4bf217a)))) (q (q (ReplayFast.packedGroup 6 0x206e062881a96a3145c5a8436d81d61e9a1b5c36d0b7e0daa67dc15315111b560368d970daa003c0028e6c991701d46454cd78f6204e265ec25f04b202fa633c6b3097530ee11f8f70985b39142ab46fb8df63f3a600c0b9017614fa5fec5770af203e25fbc0ad015e0acc6a742fb894e0bec25f4bef8c2a177a5f4c18b1d852d7e1d683ca96a312a40df84c0967f05340a480ed1ea5293e59f8a4f16a12d1e2548b0a966b00c40968fde9667168c83f4b1180fa01fc1514b0b8a1e1302584cfef0ab92c1e0bb829e95ff0ac41a14ab1817a2ac257ec2a71acd2bee02b84be957b02e47004ab79fde3a8a558c0ab04cd2aae2be81a718592aa60158ecc9537335c60081e719f52a2e1a384a705a21312544c0e5022d2a1e130822283fb14140fe4a8597ee33cc0f38ccc8e2b029c38a4a7597fa3d62537c24703b1298e1258542825304a40a3816701f1293601b8e4a944f289c5e39005190d289e5268a2694b7150c2ae4a5394a632f40f98be294a707a40f58bee9473162c51c45db8b16176a527c455166928ee57e8a3a949b07b40f08bd88d7f1afc4644a4b97f233d40f38cd0948f111c6ac803102060f6a521c0911f5928ee57f845b161128d683688fb08b623ba513ccb7200a2fa2512c055021903c62218e5c81df03bc0788580943f287c65b81eb17d10dc62248370944303b40a44a1f83d207cc5ec498fa09e34fa3fcc2af1d351ec622185c08d7f22e420a88ba8ce3237c20a88ec8c5704e422180110822371c445461b9cf227da19fc39106650b8e473841511e906666c48199067e364a046c88f082a2242008c139011a0044215828f827209de2218dc68023023417180110272110c2bf87b107b20f6c2d3828f04ee041417e827905e636541a18d230ce215142488d29026204f4315837718ce30946298f51018e0d3c30d8685074519c62c384430d7d146e2058ea908090616199895f1b0500463d8808d0272263c1718443143e04e42c385b1088617042a28f450b4e11bc33881850a360a3c8418e93206e0f8461d87f918a604cc1db8de3060a03942368d2900b630941a38d951a320dd403980c7007a348c0cd82cd00220e9250fcf9f0a3612424c7c08d0b0e04e422186bf0f62023409c87b788860bf46f083e1076e110c2488489027a364c1b547b1811a10ac09c47a988b6349225cc1f90f510b8e04685870272110c17184b90b621ec42bf857904ee0f6c0828f5b051e1edc5258b0b1a462a1419c8a6e8f6328fc09c82e3011a110c3d89037079e0f823d8c1390a3619c609c8443092112e625c8a3e8a3706140988e9289730b8c25c85791eb512e609c808d08863974171851b0ce212e424847a9866e14323d2c0a9014e0aca338c1391d26263c0c28fd4897304c4797442d892e141a171c139011a10b451f408d91161e942a284b9027202342c58a5714d6417422687a904e21ec41d685a91ac61bac374869d1e361b846b0843705ca0b8c24a8ddd046e19c23d8c4fb13811ea62c58ed914d51e9625c81391116023452b858b150613dc2d486eb0d121a7453585c9875a0f2407d818b0886051c0918f8f1fa915ae1d683ab166512e624b81391116062c04684430b1612e42b58f69162115ae24b8e57144d12e62c584970b9110e62908f611f9d023604687a90272110c25c8439147d12e61388a3f14b62a1409c818b0886125c3d28a6f097217542b586870d460f2407d814702463e3c82e47a9827215e4858474d851616d238bc18b0886412a35fc51b0b8110e60c58e56811b023421c8a3f0272062c2218e568d3f1acc84e44398272109e2d084271b910236046869f0d7e1d345a38afb16be0eac172845b078e1a1c34d843902461c5a3a6c8db1bf229ba35fc08d14b61a7e09c8443209a1c5c09186bf14d62adc55e83ad08b610e434f868b1c6a0b9452346bf946a1afc5588df915551afe24b871702460ecc22d86bf1bf210e434f8f8515111afe1d986be8e2f04e42218dc304850236809813908861c5c51f818b0e9a144424687a908da02dc1c6836f02721444221818b091a1ea40468d8c8f5304ac4c7474d950a29bc53185950e9a148454347a58b2a165c54d47a38b3e42c238bc1390886413438b87a302721e9455b47a382721c5c3d187a5875a110c82c904b089a05ac749846d024604cc1c6843906d63c2c34f47a38272110c7138ab90f4616242908a4d0e9b116c3a685c302461bfc79b82a28f4742c409c474d8b2a116c1d98f5d0b851c5e09c8443209a28d238ac0ab08d91afe5548ab715162ac46b484971dad12e61d683b3160d09ee22383da827304e413d8896895b105c478449b8832294a174c417160109ee44a87150afe12b4174844704f610441ed83d9020a0bcc3a4874d1b7509ee256849b04f6162c51d90d114d5126e256827b15090ba6256903905d2106452b42e9a07212b42c58a6b0f661ec452b8a2b075a114477985ad0932126c37586e90d121a746b08e3507923e1c6ee82e901fa056c83a44ad8e2a09e413b85790afe09ec81c84ad143e12e422387a3082234f41ed83d9020a1c5c35f47a38b1616b423d84470f4a1ea451044b9a072125c25c84190b16172673c89b4897340e438a857304e2289424b858b1cf23bcc2e489b5075a293c53684b90b62290a2e4c58b0b5a1bac6f98edf0dd2358437885d70d3a) (q (ReplayFast.packedGroup 6 0x236c0488a4302960cdc21d8902830f160c07d84110ff6161c47583c510de27cc4868585122a22240dd87570ada15c42b7891b092a12dc3588b1b100e2c9c2028187052a3fc446e4187830e0e546e58138830f061c2b988dd017e2eec7f44b278ae6160c18d8ba9052a3fa40c38bbb017d23762c28587173a2e540e2904300ae071c0178c5f061d0f063c384110ada161c2b88e49078221e446e81bb164e23a46c788e5063e10142268ec894bf32f452f4ec98b0e33544734b278b0e21e40dd8b271b1e2392593c4110add0f063c383c507822c9c724c787082216142b9858711c60f0420c89051c522cac226835d11f92cae2de8488964f162c1e590a296371a6c2c18b7702463e1c48149f38b0616f4248818b119127c60638693069e3b224d6c15f1511257e0668e48900f15b42b8816b02ce10223fdc0fb0b7a1fea402c41912151ffe4d384eb13591e265e885568f0f1e1c43d85850b0623e427d88f08f0f10442c287870f12220427b84ed110e15bc44147898f0e160c44447878822160c3c384ef09f613e43c489210adf15b42b7831f09be15c42028395081605d42dd8537200a1ffa3c4c58312351e1e2c28583122a10443c384190f1213d42c2831f121d1e2620887888fff018c07d85bd017e1fee6dc870a8f1316f42c2833312be361424889048f0f16142b7856d0b06161c2dd85710f0e1e243ff8b210ff613d427e8b1b1ff6404c58f47898ade15b42c185870b7615c427784fb09f22c9c402880720522caa3c3c5850ade15b42c185870b7615c43c389f10f1227e427b84ed13ee27cc814c31f2027102c26f840502ea0e5429b80bf200b157c06e83329ff716142c3831f16353fbe24a858d1cf13f4e8498f309f73166c7dc4e6d9cda41142ac4f63893a147c2788f629cc705947314fcf849a34ea705c5871c150b7616e83489e373c6c7d14fbb84020a8a65fc5170445327628b84c09877036c0c84309888a0c241ec4bd1872a30ea583c171160d0d9e2c282d506ce145c7c044e7993a139c5e84c9d997e079c0f18c9c997f32440f68cbe998308cc1178227198105fe23a817e9a7f114469f4db78b1e113c6db4e0d888e38327d9c05507b137166d783ab1b893eb61d98f949c0316447cd4c978a2a131a5bcc44707bd2dde2de814683ab0b24268823503a9285e061806a942b28546528cf503c2334250aca1503de079465b4a15992e07a46434a11888a0f82506ca0d16f2284450e84eb142d283e7008554941b2ddc50a8a0f09e2283250ac4ed09ee28525bbc4f509f613f45bb4b799f5a2dfc2798b789f5b13bc27c8b849f1f3ecc05f4c1983ce30627c2c1f300dd3da601c8e4a81d303a408b4f5f89f624e2077c0ef020d3ade21f8eb69ebb08d43364f5b859a0dfc18a4f53806a392a7a2c1750241341e66382831a0d197e32f85f29e6f145c25f4f2f81a23a2a120d043023906ae0d582411bf93c2e82d80490152360a783c167028d3bb6023810c9daf0e2c16b83229d9b0b445284ead87120df423c4e9b80b6017414445c38a260872294c52908ae170a749c0eb023d39b612481dc9caf05cc0904d8f8b1a363a71fc0cb04aa01aa711c3770745108e2d084231b91386e21f8eec8d3f148434f8f9c8d6b359c35a8d6e885b1484565842d069a153a35ac2a70d6938366ac83d89b8f0dec0b190c89b6714746e543bd877a102a3bdcffb1c361dea0d0c5210b1612747148d67131e1bac37881631be61b042eb84d500be06826abc0d306f618e269dc4970d6e1b1c6e384b499c3148457e82c3049a35ba62fc5111cca3f0c3d680910602088c0d2803097df427c2834701882a1c02269c4d3099e34721e5c6b30d1212ec13f83ca977707fc09c40438596010c2e84a3380b23832406c12717de392a405c34d20512026191802f03b51f1e0b083e915111e861c28e948e470de41f58e948d270dfc16683128bb711cc0ab8c1088ff0f1417543ed819601aa059c3ed1cae11fc71f80b287e70c0c28b8fcc8167104439e90110dd2358405b80b308d60fcc208873d016e02cc235806700ca11542ed8d1b199e147475684e30f8d0fce032845507e6388a23fce5707da10443ea8ddb0dd235843d088090bb614746e5880d1a4a202a1f6c3ed0e650fce7498cce87db202405b80b308d60fb423f875687db165439e841700ca33840318c5f00ce34ec1f68e9b17761a4c06481530e6e105c2ca9069046a0fca349c73d082e16546d9463d8e7a1f8c23f85a108aa1f521f9c5ad0de61ab437486930dd61a741d98a331aae11e41f9807506ee18f223dc7231dae11ec766873d1cda1ccc2bc8737219a41a276bc47b1cda3b5c39e4ed9854e41a276bc4170e653b3623d88089d5b134c7e94e9ba0d20a0c7dd90109d27018c1418c549c3b03240bd8e1d1c952026404873c9cdb11ec72bc73d0eae11fc404c45508a22022722c3032019389e20c8db288f702dc059847b08d23d6223dc5a10eae1624208873d0b5a168423d87369a7b108469e4e019ebe16aa6fcc06700ca331c1f78cce9bc70fbc36a4dc79fce06d40fc821c8e03376c78c86ea8d6b093415f44d7892a1bfc38087030d661ad42eb9096834314942c68fc5093a14245398d6f0702135c0d080d303f5370e2878d8986063f326b1c5931d5901b61bc806c86e302441b84369888a0da26a7c5151e0d) (ReplayFast.packedGroup 6 0x8bc0c983c102662e945c8843307c63822117c545102e11bc01c85bd1746033411784890fd63dc41bc8067173d205e23780390a8a0dd43f58ba2831f2e6403d80591cee059c1ba818f02662e8c5c882b3019a039c40b482380320252117c059090a2e9c1bd8831174e058407280770c1219b4544901b046208bc1198df9173e2e6c5d58393104520e609e810e906b20d42de849100862e4c0e9883508de16f42468e43171e054c0648e5f1ed120d623e81d30086161c13085451726032463c87ed07822e945d18f69106a179c304868510721b945d348398b06161c2198e4307c633ec5c74835819220c62ee8f68903b0324725478f84fe2e3223ec81d019a074c01c858304c20a5441280850bda178403581f11751074e0e9826108fa20922b8c057061d11f640e81d308fa081c3c782610ae220c41a988218b062082418c0cd1d5515c606685850b0e015c2b8482981863aaa412c583052a2e2a40ec2611039208614a8b9c903b160c14a8ba2821f013408747f7869a04a4282867f0cde0cf22b8d00f1d5511f6130816e83a70984109816f8b063df2094c34d1c4503e62c282630a263994733807b1f15010e2c18261052a010c07c80eb01da2e4423e858520862e54015825b04c20acc0944043817603e40758b8f01da2e440ac858520862e5423e805901c600b400b801f004a00ac2c3825b025205dc4118ba702162e4403a85bd0b0a161c0a4820901222e641878343033e2e745d08043086a18640934129971e2e6c6fe8b9703c606740e940f9803e009401585bd0ae6160c2b8826304b6098414a881d01f22e3c3fb80bf025205bc5cd8dfd10b20a0c5cb47f788fa09842c182950b0a410c5ca8ba3019a1fda40ec58304c20a542c29043172a03cc4108167103920862c28b7710ce06ec42a481d803e0094732837504c2160c14a8b9108fa2e8c066805901c616f4131825b031e052c1048b990566205e6f88b9a8fef11f401c837500d200b400b85850b0e144c2a287f71c96179c34283a3069627ca3fbc3930aad1fd62c18eba8fdb160c14a8b8c8fd703341d28e531c951f965ca8b8d07830f040c3447d802e098c13087e4878316142c1847d078210545b481bb141511f62c285830b0e104c20b847c8fcb360c3ee47e19c5a0e8a3eec583052a2e221adc58306b51e3e017801b19291dfe00783128eef1ddc6528cd103c62fe23bbc77703d607945e34777990e07c45ec4773854605bc14e476d8eda1dcc5d881e9175d1dce0f581f318251db660e8c1917651dae50f8a4a8ecf07940f58bd28ec731a40f58bbc8ebf07c40f28bbe89cf139c3b187ed0ebe139c3b187ed17891d8e27381ef03e207945eb475f83d22f0a38fc0550c5b03ac086453f8a263ea2152c39b0901065e1d584150791007600e819700f601f415281450a7d0a960cb8025002a0a9229fc7671f1a1d8a142c3031e561f6a00ec01d050a13f438942a58c5a041a142c1970c5a1dca0cbc75f0eaa065c00e84f709fa0a943c74197832e1d7c14287e089c30c0c7a54285803a13f43bf4197832e062c38541cb887e10ac78641978ed602b4051819703221d7c00e80b1015e01ec03f8b111f5e09c42bc857d054e0ae42348fa104361fd46dc81b50a7e1fac07d84e103960a042c5863f0c920a1438f476b815a028c09c81908ebf02b4051875f032e06447c681388ebf1db43af877f003a13ec3ee475f83161db400e875f09f61daa3b6c50f0eda3ebc15c855e8edb143c2c280ad01461ec40c7401d803a208400e87e5003a1ddc3b68835102e18b47c6885300fe3ebc15c8fc3109e24bc3fb4817803a1eea21bc3391e7a10da152c08100f60bfc1b5401d854a02c4014801d1ba20c8a00ec01d00f600a4012801500fa205c7da8e871fbe043415b81450e15205e2cf874c8edb0a9405880290eda109c3d18322902b15fc58847958a3235da3b6c7e51f321dda26fc5790afa137a152c76d0f2a0a9440a828a854b02b4057881500fe01f415985b50af20a9240ac01d015a02c405180af1f1e005403f802700fa3ebc15185790b6a0ad415b862d1f4a070c3af87ed83d607cc0f88c848f2b02c405780ad003a028c03f807d0eee1f947cc813905463e347c787ed0f2a214a3b6cb21102e3ebc05780ad00fe01f415982a3102a15e442285b5056e18b43b64817815e009c6fe807f00fa1fb41514815815e02c42a1802703b223742688b1a8feb01ec03f8517043d1fb62bc903e8fd714e43f688150fd613ac3fa481581022054418884b1a86207240ac4eb104a20e449788148fdb210c4148841102e24bc3f64b21814600546c14b1b815e02c42a180af004e07640408bdd00fe2c6c5f384cd10812c6e5ea850517cd27e605880ad08d927ce187833091bb2ffc2678bda8c87190c14048078a2a12fa3fdc5131cb90dbe1b9836f05c20cdc7e5430d8a2e0c3480b47878b0a375a21dc585087516ee6d382c48adf24341cd88da896f03940b0811688fb2c840dd89f88877084c0e243c18b0a161c58981bb13dd0d6e14a8ba8830f1e1c2c183c111f2160c2c388eb10de0f142c28915111206ec3fd841101f616f44f9890d030e248425d86b90cf6227c21d8f41029a236c041839b06b510ee2c18585122a243444481bb09761ae435686b10d361d5c2de856d0b7615c40bc8807164e1014226847d0736))) (q (q (ReplayFast.packedGroup 6 0x1aaa427cebd14ea3aec42787d494eb29d40594be183da2f8275ec2951b7301842188db89d770f8c0594c3f8afa15e42bf84e5187e137a759c2ff100d3abe6e48575098536c622383e0934f269c2a745778aea15dc2178db09d5712a40d184c093170d3c36648539a6634741c28d1d18ee34ac62b885317f1260e4c5845b1305340e2a3854d1a053a9e03e8ff69903320423b8d4a870f0e1c18b4e9586ee0d3c1d08e2d9c5a021a73bc42b087e0f8267ccd5907bd2dfe1f583e919f12da65b48b7f16fa20bc5ab4bc78b1e2f1a4fdc415083227ea739c0a31b0539c61be854b074939be248816b09112e9e3448ba68b1b16347b14e67809e071a40fc81f022d39468458b709c9310544744e3d871e0d0a3f2c0d30fc91f6603f87d88def01d437b4e2f87d203a24d3c34d0a0d24ee4d3893b09da24d24d3c4ef09f6269a711ce2318f611c463f4e2388e631fa704cd3509a6334245ac8a5116a10544534d499a92152467e4dd98a2e37645a88fc09bf70e3c6ef4309861215ec6a74df9873615526fac4930dc1378e24e8fb89bb312fc77a81c1098d2c665a88b189b73019c1994d9f876a044263ec525176531d66b08f7698e331d4638854918f931d62a6854718e929de10d81df09cd08c611a823119690fc62c783b3089e16a453b83f09927054464941d381a2074a6c7c595218535de0658f848c5712bc3154011895e00423dbc42b0f6d35c60f38f7a9a870de474a4a5d888a2972307c5110c1d338e0618f528b8709842e14a17806a285a3d0c3e70f412fde0148bf6950f144c5434bbb827a2eea5dec131177932f6208901c97ef00545fb4cb1838a071c0d28fa0995b035c7654c9781ae3c5a64ac0531bb1324e062817c81d3056407449e38426278a647c44109210b7601c81f105b932162878535063a42aa63cc24703b931be17284191e35262624a896109d626245d74c6b8a26382a634c7950271317e7ed85770b651aae24a84a10d5530760ec8f7f0952130260cc2651e45304e2cf908f1ffe2fc4124905a980b0cd4728833297ff0f8c23144d78a4a135c84a4be79ec216aa5f1c0fb1f052e1e21f9060880b0c7c2d183b508092e1653781df05392e0e5c18b850a562e1a5c1c5210a4a2e0a37dc15702aa1bea5efc2ff20191e263c4855e97bb11141ec4bd7881603ac28d4bd583ba091c14e4bcf89e63f825e5c3790745197e01f82eb0cbe021a5e3c4171ae11b561bc86d4978b05dc5e2903b072a39ca5e2c44320752f0e17f8c9686930d241b5469788361a5434b86610c420c4c04e809b02f921061a0832e8bb721042ed4bc19e5e37ec72c4bbf87023d52531c053009e052a2fdc5fb14c60a725dec0ed02ca04ba5ddc0d7012b013404a4bb38736153a3b3c6b30c823f6425a47638ec6339c65981e318151d8e3b38be703e2324a3afcbb30ebe1d8c5dd847517952eee64781eb179d1d7e3af81f103ca2f8c23a8bde97672ecc6358cb108ea32b25d9cbb31776078c637847519c52eee5e0847518112ece6028cde9763144c8374baf85ca12ca5d5c4a51be92e9e2b183c8974b0c7c7ff4ba38a32088a5d0c5130abd2e7e016801b020d2e76040838d1edd2cbe597845516952e6e8468b4e97272e4c48688eb082623e25ccc1711ecd2e4e5c98eb311c12e4e20c8ebc9723232c468841911b51b2e7ee849d0d952e3e13082be971b145c2624b8b8aea15dc6d84b8987663c225bbc60302012c9e09682a3041a0512590c4fb13f528e61538a388adb15b42e04b1b85c21c02525cda70abd04d60c1813502422ff2521c17708d527ce28c8a428497092c7b949e381b2013c04b8d771c2d25b61af8ee6908b033c42248dd81a23aba429c0c91bc520d62428834909f10a414a480b80760b720c7c03b031d08e611c880a8db708e4717462783561b6c11041bd83c6067401c82dd037a189c2f2484b8096360a422c22d0bf1210e1bc8d9e908318842f0881c906b0e346c34831872a11b2233c15708cd0fb60f383ec83fb08cc0fe48258c1a188479748218b7e157a40fcd970bc601ba40dc0cd06f628ca40bc5450819202e103826a81c3207c07047f587260c8a3f6c0df1ced1f962a681288fc30b2c405446786f6119a3eec06101ba02fa246c155045619b223ec077046217e221bc17502390f0601c82dc86e705a4811435b82ce39c216ec0cd00d50906069854d074908be1c682dc835f0d2c1a04193876610da0c7c0cd1c7a04a20c3c02f035e2c2c187416f8c4606020a7c0c7069e0ddc07cc7e10109010e130818f0fba053c2de85850b060984289828d1726010c3fa832b106639d46ff816f104a20841ad8b9717460dcc25881e506a6278a021c2610b060a340a78b931cde2e3c0218b8d00c2061c1f583e9173e2e9c0b5839101f1010e021822e829f063c021858704c21f7477682610b060a345c681931716206c2f78623031e1f740bc80430b7a16142898545174611f45c783c10fea12440c387e51e5e0f8c0a7824088fb206c2f986850bde188c0628583051a054c79787f506520cac5cf8b9d06f23a9a1e0c1790b7a390c1e08dff065620845d3848d17162e8c0a6837306a611d44b643c18b060a52117c5871dd9074e1bc90308327063c1308dff0fb9063e2c18261052a11f4104807b03a6010c2c1858704c6096c130883510721fb45cc818f171e) (ReplayFast.packedGroup 6 0x5cc3a5829e901f2f0c17f8bdf101e385c253834883132cbc2288b38811b02342c281890fa7143c66b4789875a3e52046c08d0c9606243c487c1a0ba09dc22684110b4e0a4476c8f008f1304e40c4c08d0312362c791850f0aae30b41c983950a3a16142d38291156e2f4420885c1090e35fa325cc2113ad144654f8419152506260c484f512450626046894c8127013c049408d9b1a02340eb84471b3e386c2158b871cde06242158185063a11b20ebc447030f168c18f8421076a2f5c856408d9b1a367c22187d31b1a367c2218187082212440c48411030a0c7c04641879b1a367c2d38291038a14440c38011146d061e00e8e151b560c7427181d7106600640c345119b1a169c148801d0a22192c3c4880f1c8214d421287c1157a36ae78082650e65061e0c383309b3f04e46c64d7f94720b02174c4111afe0ba26c6cd8b1b8628bc3cf82e1060e070c0d18ba512861c044a24ba58b462e926c5c94b09f6248a6bfc31f0309357e83b83589abb0a447804b1988c22c626acc5130e82087c12d82b2900f062c09c443781d610da17cc2f9100d2b4e06c809483b3077c0ec4053809e014c0a649d993b213f427a8ad29a7b145c3d8494d82722532402c80511d1348671a887c9a271a24796498d8b5a1bac3448641131a0a0253fc879082a344a4edc4f514fd12ae26184c70af612aa4ecc9d913b5346628b87cc9613220c278888693b313c44ec41d996120762689c8f709fa21ea603cd5d09fa27ee4fd8c069a2310945344d098b0a3a72683c12d0fa133e6637818499e730b42ab8cbd8726061265cc879083221fa64ac50f18592c2611d821c8127024c70b8b0898df1fd42ab4c5b99e607a46664aab8afa2aaa629c86909ea249a628c349210e0daa555caab0981238e47188f0988f239420a88f298470bcc3964acf803a2b3a610c4ed09f62762567c5130d7a157a4ebcacf09ea275a49dc94b0b4e24ea59bcb3716910c6e210831b0309307e0538e38981b36ac590c13901ed0f861828335008e0f8237fcf190dfd0ba65908c0709f60ba45894c0793d6105c4f74b21a152105420c8b2097a32f440c24abd957a11b25f2c21d1cce087a5eecfb307b52f4681a8baf904212223c4c01d0a2235ac3c48c8e8617162c185463d888618f424844e38a6a0c74271485390a602fa5d1c395047e02fa5cec90b082e23da471c41511c52cd64d184fd126512ae2df83d887770eec2554b1b8e661d0257ec51d15f92c6621f8b18883f107c6cf4b19883e1222059c521016502de22480b6823b0ecc08e4ac398d604e2542c6b10d763f9a53ac1670241291e5238a5f94be0d3c1a68c1e94bf34441a98c20948f308c69083511a25283e1488e1490a70634248484f827224fa009c01319f11f6600987d88ff3004c75347e3802632523e8c0131bb11f360098b188f13004c3c447c580262e723e0c0131fc512ae00984aa8497004c12547578026297a3a8c0131de91d2600990808e8b004c70647418026406239ec01317a11cde0098b348e67004c3fc472d8026291a393c0131b751c6e0098fde8e1f004c7b8470780263d3235ec0131cc919360098ece8c7b004c777462b8026362a2e3c0131b1902fe00980be8063004c01845bd802635622b1c0131abd12ce6f986bc88f74084008443d9afe18aa1b9c565175d0bde28c8e5c84db0b9463785610ac62b0c259414b9c9a3e8a08ec1bb09de32e205bc09106e2052c19b843c816b146404882208167175c7e78550814b0ce47934067802601ec08780311ab20bdc5ee406385720dca011c0eb0239004e0118db90025008e0098dd10165008616482ea80271c3c148802108f6004c2de85bf0e7a09b405b802300c634f4396875708321c1c224872706861cdc1d6806705820a9c38d8d5b1de61ba4249864920a2405460340678e6e1cf4383817905aa1c6c20c8d5b0dd61bcc34486ad1c6a3eac2404065882e36da009c013004211ec69e80b28027004c38340619b2e01b2009c021002601840bc873d0f821f343e2858b08a2389a031c02101650186009817900421cf42cb87570e5a389c2288736803f0744279864c8027008439e801f002604343ab872d0e3632f46ad86eb0d3a051c0918f870e6d0086136806317620194030801300420a440e1877680c71c6c14887510eae029427e826d00c6062c383406380ce018c0308852814b02943ab875109fa09b4226848520020a9c16040a58eae1d440528f59089a42143e88744814b1d4470086e91ac21644033806500c61ccc05280b50fc6314c6668d1905060fbc2e340b5887e1242052c7330ea213f4136806500c2062c53a87e30b0e10fc4278741014a3ff451340a58ea2164413680b5014a018c126826b057217045078519042e18f43a48727181a0d4c5654a7584da01940318061150a314c15c863c909f007c009810703951f8e39984150e59078e0f18c468fbf0de418947d58a2e382a3e8c06700c62f9480a47bd81222e8a04cc0991c951df61ea8a248c7b18f403380651a0e0a0c1f58ccc8c7b018c31e8c5107d6342231ec06700ca018c6838c5a84db18f442780b5014a0194030877d04da1daa31ec7bd0fbe1f8c31e80130042071c6e18e0f145e1f4458d87d48fc7213c03280610eee1df23dec63d0f7a213c0328c1b0ef918f63f1884f0b7218f42da46ab893e)) (q (ReplayFast.packedGroup 6 0x175c45f86cb0aaa153c12782510a4612046da81571c091b2e1cd90b9116d02d605a88c68c7b161469e43a987521f6a133c0b5006616442d486eb0d6621d44609099118d06f617e87ac816b18f405a850f0b4e0a4c01986cb050a157c6958e4102161c2c0de8ab104ce203c57f80d91a4e30a41a7885c837b34ac287855f08de16140de82130fa23a747b58c29005a031c74a83471a4d1b2e31e8033016a24fc2d38293124e34c40de86cb1b86023421946cb8b4e0a4c8208c1b12c918f605a850f0b0a1ec431e464b820a040c3a8463d909e02d43258fa70c79192e2d38033052602d40dec79f168e076c2578d310f363294668832b17f206f4695463d8fa204b413c90331e45065e55d8d3a816b02d44b18591016a00cc2d486eb0d662acc7ce40b5806616442d486eb0d6618f40cb88c10b2216a437586b30c7a37cc24b8f9d1fae06d417080b51fae0b8424b859114c239e44e7814b139918f651b89ab1f39065e2c8863d1182144c01985a90dd61a243598f9d1d6e06ec13f89cf032e274231ec0331176230445f887503762f1a21cc521087237a469286279b8e153a2ddc1211e8e3a4c783426d883209b221ec449087916b60698e7087e3105c1f844b98b2612e20e5c0d1039515ae068817e87a7032436a42f9894e0be21dbc3b714b904fe09f83d3021513d61bb87f6826b04fc09a44d78a561b2a25cc4f909ad08ee11d8c1c891b09e45934371819e12321b3c15711b90c76623891a85f7035c1b341cb86f23a5a0bfc15702fd068627a81a0830f3ebc3a040b5816a12e41b8410d8a2a1302077c5a3063e0ed4210851a80a70c7c2d183b517ae3c3a019c03300a60c7427e8b0880a70bec0c3851716a20434019801d0b4e12941f9808d1f9a2fc43e680ef05c20c1c17a8053180e04b413c8737206637ac148843318b6072c4e386271ab5061e08682fb0066169c07781870272014e27b829100a5072e690868f0de6072a1f0ce750b75061e1f084f109fa26fa086c2fb0066061c2b5851713b20a147e6808d05c2043455c8701157d04362c582fb09fa04342d686278dd61a2469088788ad700cc51e84fd1361061e17d80330ad6145c4ec83f3011a3f343138ab9030e2e7417085d90489189e17d85a7052615ac27e89d50d5e0fcc04689fb086627341cd8d288ad700cc09c896709fa248a29bcd031a9114d60c5844314422fa227bc42b04ed02de17080b685f700cc17d84f709fa2202296cdd31e3a3a0c7c344fb8e960a82256c4ad1209138e2908d8e89bf2e9453c8a40821b13f4278803314fe0434441440590923b7c41d410d884a290418f8ebf0309014e22186af031638540298bf1175614b4761814901da0432029cb3f00a609be109826e87c3276c4e142c18242395c0b382c086d7108420242fb910e13ec48941cba022356c4e440ef806603bc29a84de81df0bec019836b085610fc1f081cb01de2cd21b5c4c90066072c59a836b09fa248c04685170ad50dae0198951011a145c29b41cb89ee3d7a077c42b0b0e072c2528b8b01dd0c7648c84f5110d0c6672488f685f70bec27e84f1126a0c7417d84fd06d61abc1f98d890b7e1384446894907360c621b5c2fb09ee0daa18ec4e3063a0bec27b80330d5e2cd218ec4e305f613dc27e8033063a0dac491808d180d0dae0198b34863b0bec27e892504e616442d686eb0de21ba437986890bae358432486ad1d360dac18e85171f9a24ac04682e11b5e24b218ec761111a253c4a4839b0f2e0a940ab85291e62148418e436b85f613dc27e896f132e0e6c1b542fb85f6189c019895107e6137a313c2fb006625444bf899d12b610642c885ad0dd61a2427185171f9a02341708daf130d0c664a2894f063224c22b5c92b125a24d44ca87008a6f00cc4bf898712721c0427a82e11f9a2692271c4e30a6b13c427e893489c700cc26fc9a509ea24e21b5c2730b2216b437486491d361bcc3568d610de2175c4988769134236d429484811e62148422c831d855237dc2a943198a423d9217dc0331ebe268a122c56b078d061e2c78591153104ae21f8186811b0c7c5a884a515022e92019c08d176200cc289801d02561f4417d82e90abe096c7158207002e137c05d8d588257091409542f188423c3a174c3030f350916019808d0a260c742c387b1158500ce019836b011a1eb417889f302e7364c1224043956a2cda019c36b011a00745d880330fa22d4400b802d008602f405d82b30e6d00ce019812b8c960232021c8330067023400e80330fa232143cf84df104500ce1b5808d003a138c29a85371046098c01984110c7a0ba2019c08d1762169c1b585131046010c3d884e30a6a007435e8173068a04ac28e828d0a8a28e42d3801d053e0a8461f820906321c9c01984331a4634a40a78c2489c72dcc04644df84f22af20b9c31f02e50dae046836b014e02ac567436b965e02f4046862701762ec415989d717860bfc5ef857d053a2ec436d820d12ba0daa18ecb2f017602f40468bb1056614d418e84e309be06ac14e4627811a2cbc5d8862718a5208e5d0808c8c972ec43254627817a144c29a84e30aba37f44118626965f0234289801d13ae1f4413c8ba1185a2af43cf49d793ae41f255ec6bd040e1dca4ebcbb1011920ce0468513185905ce0b985638ae630fa0b9c5a3160e1dcc1008563081e) (ReplayFast.packedGroup 6 0x421429285d717ce153c1268471043a2a840fc858c855b06dc17389a5075e0ec428b80330b5e1bac37886e90de637cc2eb8d610d5a0f3416f8d251bd21484126822b02c63bc42a7821d055a034c1bd81f90c9e3c0c05087bf06721f0a1e6c7c90f962a3436d8aa087632a5c5538a8f1546415c54e43af832204e4173c1910b0a110c6eb84ab032202d40c581b7006628b46708a2a854b0c1c17a8736836f064417385171c160ebc0db82a50a8a13421d7c1b7054a0b9c05a8bb113ee28644f38a0120ae2822173c2a502720642152c1910b0a110c6eb84ab036e00cc05a89c3128227020dbc2a5032206dc3ea8138854b064405a84f7036f06dc4d281910b92145c2c282a50f6200cc5f885911f361bc42eb86eb1be622345f3854f049a25d410e895d03f22b6c6ba8b0c836f172428b8bf10322172428b85850f6206dc20c89a513610a964d281b70b92145c0c882730b2200cc2c287b1109e2fc41528b29161e2c9419c84d6854b10645b88b4f1baa2db20dbc5c913b22e342528493127a00cc2c885a90de21b043758df30a2e26940db89d1111a07e477b8be6836f00cc2c885a90dd609cc2e489d9171a124c37084a50b0a145c0c8893d0f620eb44ed81b715d2257457341b787620ebc2c88273006616a437486491d361bcc35686f10bae1bac34486750c82169c1e682e707860a040db82a51bf22ecc3cb8ee102ae3ab429149db969a25745a543cd879a09fc1488ca093b30b8449e81910b92145c2c28a8b006616443d889a517e22d4429c81db13b222345f38cb303c2339a4ecc5910b521bc436086eb0d120f3471a89d915ce2f3c57449d98b2209cc2d486e90c923a6c37986ad0de2175c13f8cab192201e40e886db169524f62e489a5006616442d486eb0a2e09cc4ec82e1171a124c25286e1006616442d486f10d82276c1d6893c93b72d743658b5a93b3145c01985910b521bac34486f10d8224f471a8b5d0d962fc45ad493d806616442d486f10d822ca43658bf1164917260c88139016a264c0c889a5016a04e40c584430b2200cc2d486eb0d121a7449e89d713b206442e480b4927b2a0c5248a59127a29b24ecc94114ad275e4a08a6a934b26944eacbb1016926962c287d3032112ae25581909327104413b493da0d62f8c6e944ab8a1e16143d841918322264c3cf8b4703b602d42d384ab04c22a1c76089d7124912ae49e81919326269405a8191132600cc2c885a90dd61a243cd8bb105c212aa4d2c0b508221e7c2878c1919e5264e4ea895b032227544c9897e89af074426b499393aa26a4139803312a2145c4c983ad133e2fc44d249d590d6251e01980b51283169c29086b585221ad2255c9431c6a251a0c8c3030322104425541918606400c01989d506060ba449e892314aa02d42d389410522064450a4941849a16442d486f10bae25244a88555073625024ebc291144d2756181842b09551af62d187488abb17ec35e855c93a322342848a9516463ee44fa420384062c6a4e7cf6d056a0a7208ac7770229273627c8888939338c4199492d925a227a4e3cdff1b4e087a4dfc04b1b0a1242204c9030672236a07bc0f7175a1022493c927111126c648489071216257445549ab99122f6c0f08bea933b221c1cd887693132bdc5ab833916f9261e5428f9c92ef2dbc2798b7484df4114161404f809e09ba4bacb1507362b724b3c9eb13ea277c7d689ec89670ce42594935926a25d41d9897692cb00cc5528a95154209b454644b39f8a12cc5e7495d9c0243045e7493f9cae04840b38eea926b0eb41d58980925b434c44a492790fe105c43d4191a08a07741238190822b33a461e8c5719a20454686419183220b0a46ec33915bd0cfe19f8c048d871b0c85348c5817208143b948c18822004245fc29d0ee60aca45cc91f0a422482457c8a7114a22cc45788a3115a262445548b7817a2b1225ac49509aa3cd425a488da1124242445c0a90156150242dc4eb124111b6236848e909f2bc420c8ade8ac7158c385484588c6293c697483b86820cb2419cb1f1ba62d522b1c563031213ac55a4563831213ac59b43218642158a411c1d110d10eee59983bb006113462688884901f23e422d890289a321fc43b8887125e21f2266c4cd099e134468f44cd998e133466947f79a56345c1a98c288fb7097415a820505391f363e68bed179a079c64d47cd99762f8464647bd818a380a3b4cd0b18aa0a0c6674191815202e40c84503840e140a3b0cfc71f3914166a98cef0a0a350229bc5371aa234042a58d468e174234385474193d20ce4501470b967a116c5cd47019a3e334c2688d3487971ef47e187ad13e6069403f805705a21cda1b9c37307951b6e1cd8bb3054a1e5c2aa8ead045a055c70340138382004a05bcdd31c6a03ec05b46d580fe01ec11046cb893a14ac7dc46bf819a392a291c5cf108902d646280b51141120617080fb1b6102d605a888a8753219420b8860816b02d442d42858a2e0a1205ac2730b2202d401985a7075222e435f88bd075a38a44cf86eb11861b8424b808d11810ea61398591016a00cc24087d507522302240c447117e105c45d84e114c22d8446043a98b561bac24b8acb0dc20b841d440b5918a228405a885a84cf241c1cd88d4816b222c13385850a2e1ec4392872110ea02d413380330b2216a437986ad0de2))))) (q (q (q (ReplayFast.packedGroup 6 0xfac5da45c9991207b40f38c4283c717241f58c4503c62ee230dc82310b1090e0d59045043504be462812f048517264d58c988b7b331c1c28cce8b6721b429288688af731c463d8c830a9631ca2bbc98916d115be2b789208ae70c0c1d784be8a6b114429a44c58a2e12a40df84c4861b15ec18685bc8ac3115423c8f332129155629089868a6721dc1728878876f2e7c1db44d18842075c082c105060a2de224cc6ff1b1d12067fc83d8850f01fc03d821e84db080482a40b9817202ec2a141d798461d120e7c0b5029700cc032814b039e169c1488ba90f29073e0e7813900c9073e032814b039e06660488519033241720e7c0650316052c4608c8e8297085c0da806503ae10440a58fbf0ac216ac37587670902319a0a5c1d7029609b426881ce84db075c4c9806483af085c0da814b00ca09b42d786eb0d663e743b380fb09760b84143844707be15fc1da81d70c4e2e2457141d783ae0192017c02f20e10a1e10b81b5029609b42d786eb0d663e7426888d684db12bc10b8065036a065c2d786eb0ece03ec5f482191c16169c0328217095e065c0c5844305222cfc1098e14839f169c5c841cd8de61ab437885d70dd619d477086da82970194257814b0b0e111c7898196829715142d3855504c2085c20a81b5054e15cc257858b1c52359c80086eb0dd20e2435986410c923e74136896504e6414485d8e211ae612ec74d8287039e073402080e5093214cc368860d0b9e1f1c400814b0fe115ce2d3855504c2283c0324555895e065e0e28216816710645504065816a00cc4358e290aaa1bc4032851901661f2428c81968aab38a437586b3095e40947ce894e8a6b11544c0445b88aa1e5a1b9cf3b18ea1ac2032c03300ca25542c88523036a35cc24b897280cb162c29181b5006638a46b986eb0aca125c35986410d3a256425d90bb06e60b8407d897d05e239dc4c88985133601941a68fc88327116c0c94523842e02d2288c79715e513d62bb85b2893715fc606431b81560c6a033c04d00cd119e068846688770b2c27a442d82722542031c23d00c50ec62268e2286bb10ec4f142178066085c3df842d1c521bac3598191093614441d881d79c521bc42eb86eb1be6162c0eb8497159639e4291888683af38a437986ad0de2175c1ae853517660e6c29281d70f2e0c2c2268b3106d62d620ebc64b03ae245a29ac4471c521bac3598a07037612ec3b382e101f62de4856857f16762e245a6435d9c521bac359858b143206ec73c84bb0ece159417080fb14c22de4385857f06ba2d72288ce290dd235842888aeb15ea2bcc2908d3f15c9144671486e91ac21bc42eb89111226418c6928a05089a06845b1836b0085105e5798b41082e1e5a24dc7bf042e38a437586b309360ec4268ce290de2175c37586b30b160dcc28884d11c521bac1b988e689a3125c831861a893706444698e290de2175c24d891109a2418c48244d196ce415c5aa449b96262c7c8318b1c842f10b427b87bf1c521bac35984d1042e0ec624d81bb1f3a235a10bc5a7085a283c12683b109a21efc71486f10bae1bac1b98573042e2fa429a829101f642945128767068e06ec52f855513ed15ce2b9820917d203ec3b381bb13ea02cc4fb44d183221efc1d8842d031638a437885d70dd61a242d384d1141e09342e485730522085c13b8be90a6a104407d90a5144a20cc1a38a5f0aa917262d385c88ae7110c2e082210ae60a8c14e8137056a1e3c5ca462795d22b044f04511962a2b044f7442d8f7e10b471486eb0d6614443e4862712e6426424d46279c521bc42eb86271c521bac359909910d514463df842d1c521bc42eb81910a2225ba313c93120c624da216c7bf1c521bac35981910f861f04216849b03763e744b9449b9c521ba46b086f10bae162c4f389e50f061e0479882df19aa1484313442d9c521bc42eb86eb1be6162c3e4849b085a24da3e4c58b127241cc4d447c39c521bac35987c30f9224a40dd87cb9f3a21aa3e4c7bf0f8638a437586b306e625fc495909912f90dce35983728f87064443347c1934225044d147bf8762169c1488b8f054e36cc6b3464f85323e42325c909082e23d2136ca0713ca09b44fa45c98886062c1048149053235722c6c2910589065e13081968a4714844d34511932e268c83189a089a32bcc6708af489371acc0dd8767097603ec25543b18066144426883b10936248c4dd89b303ae2b0c4db89c31372105c1cd830a8a230644288849b8322134424d85a7052206ec65245119c521bac4de86b3136626d41b9c2e506e5134626884f710ad13460c887c11c521bac359894b204a40b425d43b180660ec426884d78272248a268c3b10322126c71486eb0d6606ec7108f9d14f9126e09c894a87630ec424d84f71245126e1d884f70936162c839894e89570b8473b449b832213dc4a5441585220afa1d8c4ab032204e449d84150936248c4a18fef076110562c585a90dd61acc20a894b12860b948128f3b12e112ae2d3829110ae00cc156cf01054e0ab2123c1dd048e0afa20ac93b0b521bac20a894a8937126c53844158d66409425d43cd818e3a521d8c41913310ebe2bd864b16f10ab6156905c85cf16143e942ad889a40020dbc8cb082a23320c8c191036e1f541d741b7836e26941d7851705ce00cc1d882ad17e238a42c585110de2) (q (ReplayFast.packedGroup 6 0x35460a808b199a01ac665808f198a08bc665837901b631b406a8c150116333405381cb0d0219fc33285eb0f5e30dc06f800706260f8c1f5802281bf03541068c14811f036c63680d5182a332c0608353007e38b40e5408b999603040458cc701c2305404780dd196e037c6628353007e33442a68bcb0cfe17ac10640df8656023e0708c151996022c663837900d602ac05480a317b2037c636870f196e0cec04743cd87c6350a19dc34b00d6038460a8ccb04af0d3c66483531d9a331206fcc1517b2332c1bc80c10782063c3408803198a037c1d0822f86960d3c113cecd19910836060808681c3035406c8bd9196e03846bb8cd081c3332c035808b198e03545ec80d718da063c06c8cb706f2030405585e50bce174c34280e1074a11bc3b582571486330a0c7c3e307ee0f4c62440e181b232dc16e8cca811701ac665832507ea3314668808b182a035406c8bd90ed632dc762854d0bca063c3628cc91dae13240198500811702ac0358cd1064a33141fa8ccb01820d4c0458cb701ba2f6437b811b19a6038476b8cc9102e04a208dc37d0f9103866628ccb06a601ac0608b9709b608bc66483770742037e2378c1e811701ac04180ab07ea093419480e080d7332c05580a70152333c1bd806b08ea31b406d864d01be2f6460a8cb70116023e66580c119a223142a68f4e811701ac0458cc7014e02a40558ccb199e11d4636864d182a11c46668353064a3312045c0a7015202ac6658ccf08ea31b43268c150116332408d80a7015202ac665847518da193460a80db17b2037c65b86cd0bda1784462408b999611d463680a7015202ac3268c1501b62f641bd82cd069e262c2f685e90cca1954349844f067501ae667806b198e023c60a808b18da036c10683cd1991083606d8bd919960dec060864b199602ac08dc34b06a6377c662408b80e6017c665837b0182055c04584670bf20f045ec80dd05ba32da045c11b19960dec3f68bd901ba32dc1158227198632d439d867f0cde17ac0458cc9059a0d3c5df89308117332c060808b06960d4c10647ed8236332c1bd80c107821a041d0834b069e0d4c664820d9bf6331208dcccb06f60304669811b196e03745ec820d19920d3c325c6f707410836669811b196e03745ec80df18da017c665820d0c961b9437bc3c10d01192e08d8cb701ba2f64665837b018202ac293864b198a0f0434086d3874216b61a58dde87831784671420d98da334c0398ccb08ce151c668411b80e6017c665837b0182029c11685ad0cfa19b437b816118ca3124079811a811f01ac663805f199e332c06c80d7196e31b40478cc900f20834669822d0a96119a106cccf199201e406b8c6d01b232dc02f8ccb041a32d4113846705bb1534668420d9992036406a8bd9199602a416e83c1041a3b8a1e0cbd9144e0f0464342dd99960dec06080ab015217742f386610d0a396c1d284c90a8a14f2047c0d9196e332c1bd80c1011e17742f386610d0a0b741d085ad058e0d2c120ce3d19a5023e06c8cb719960dec047824085bb332c06c8cb70b5a334c1bd80c1074a151406a8bd90da61324445408f81ae31b406a8bd91996030434086650fda036465b80d517b2332c055822d19a6023c1a182c70da613242fd408f81b232dc1138cb5045a334c06a8bd91996023c1af8ee5198a289c405406b999e01ac16e8da119910b76665837b11821a0433f85e10cde0b7465b80d901ba30546718bd885bb332c1158227198632d416e8c1512723314462893b864e2f6249cc7d7086a24c614c8c64918b35c450b42dd996a332c06a8bd919a20b74643820d1b51230666580c107420d3c60a80d9048232da035cccb199e0dec0358c1501aa036406b8cb70e762f646368ccb01821fb602c86810cfa17841b380031c951cee1208cca80d7332c667837b018201cc0358c4900b60584460406b9996333c1bd80c1015602a4051873b18da036c3f68bd9196e00d4462806b0bce24a6342824184823342462cbd91ae232da1e6cbd9006a0f34665473b999e055c0398ccb06f6030439d88c18cda19f41d0834b069e213a39dc17900b22f64194848f0e75213e1a08cc88047008c624436f8c3a032c745409181220dba419c58318d1200629c8d348ff307fc10f47cd941a34d22cac5950a423be20f3ccdb19fa079c60141e383c61f32031c4890b7e157c2448d6b0886018c400832d1046148c81a83351b06006c3fc482387260cb2400c801015632f2400c4890b7e157c6b584890886018c2919035030a0b3c3fcc6df10dd018e2478b2b175e40d440080571b4e0ccc167823f07261fe4031871a90032ebc6d383348ddf11543778d8e8fab22ac451839b11651f4e03b8e9e8f93151c1d147c38c4218345ff80e887773914219432180520c841dd47c19c521bac6f9869d08a20ce48008fc91df60a9c2b28123148a0a823dfcfcd0f1f0c9460945678ace3e5a086c10d03210b7e01982de8f070f9c1f78c608eff39145c94767838206fc018449990ca218424c885e8e8b017c03c837f0bf10b4e07582d30fc51bfe0a6814901da3bb2368cc6f06611366277849509b1192e1a98d7b1085189e1bb834d0dcd0e1603b8fb68243182433083ef070a1dfc80d411f823e048400b80a71b05172667f8b7f189e0f9c62641e383c6172431381e113560fac5db46279792) (ReplayFast.packedGroup 6 0xc1678327072233445ec801d019a02fc1128c8b18ca03b40988195040600c214dc061199a332c00081170bba0a6c35f8bd8853738c4089c35d198a01846668ccb000631b40688113044f0c9c0388cc718920fac1bc8153022e18740c041178cc21824189800f022d044e4328bd9199631b40028ccf06ba33140308ccd044e305409b8c6502a23cbc08987c31891089e068803519c6177c2f580871eae0d2c1134113800a333c0308d9d066500160108005189203ac1ae829a800b332c0308ccd02c20fa40898bd9074e18241e0811718da00142ed411380c233341f48113199611c4226835d198a0c9c20388ee874f0fa41d38cd0878318247178bbd18c90e9e066837b08e2177433e869500de0e9427e841c86bb0d741b88bd886bb018417080690669063e1c8817108c904265ec80030bc20d72030cccb000601841778109074d05e6001834b06a6025460a4109821233140348c6d1006305409b8c6502a2063a084cc6d021205e46244109864a331c195810917b10d76671806f182a1dac19dc7770df20d72084c3d307c60fbc2318cce80c3332c01080030676331402a832b064a2f6466383c11cf604246c08ccf01c631241f7806120350f066658bd9019a331c09e8c15006a338c2ee85df0bd6021c7ab834b199205e462481211d9a333a19dc33b1c622f6219dc021021604f419d43a78042042a19dc8031829063e5ec803b1c39025e1c88d8680430af401085b7012e0cec1818cd1199a332c0c7833314d20dbc1a08cc9069e30545dd8c6d08ee241448384ed1219063e0108097031e0cea1b7c8d311b613b446a433b999a332c6628335065a0d04664834d11a211dc2388c6d199e05ac1c8846514c230ea04bce990579008666583bf00060f541e88cc50842025c1a5802105df1bd45ec42d389da216a010cb97019a00ec4af85df0bce1964342802105d60bbc66382c70596332466880811dae046c2588cd3190e303c26e87e2812f0b4c1ea8cc51996000c21088cd11de0d4c1cd8c1511ee2eec0268097200e22ea169c3d5198a332c1df833b198e0b241b7837117b200ec169895e86e3000c37a436f87aa33140018353182a2eec026809518da04dc632836f1b062f621b7c15101a20f8c4af85dd0bc6184c311817d08ea333c21b8f5118910cee21783d5198a334419d834d109d0cee01988da85bb257c1a682cb05a7312c2ef42bd88c628d4667429b944a331214bce3118d9095e215810a841b08c440d418f8006212a0bcc0eb0ef905be4028d7d124103e606380f881eb1e9c62440df86fa0dec669873d199d03660018d8281ab0d4c32f409d80063a941958cc51c86333c1948ccb0b7a034423a806b011f37fc60a408b86a6332a036c2090409000e0458c1501b232dc0018ccf00da31b4665847506f6023c4948624811f000c667806d18da15ac665408b8006333c0368c6d199611d41bd80c101160e8434186230ad5022e6658353198a332c055834b069e377c664406d80da17b405380a90156193460a80db17b200d466580c11d1a262c0438cc50b5a3322036c0a7015202ac3268c1501b60f045ec406b86a63f44746400380061c52003c329198d000e66583e3000633140038bd912be17742f186610c12188c6a18cc707ea10046668c4902f203a46618c65135a057c61b806b177a31b2035c4771821001e0018cc51996030406a80db000e30546368cc707ea10046668c4908ee023c0b785ee800f000c66280d5182a00fc665835307c6350c33185eb01bd000e6658003013e02741bc8cc7064a33341938cd1199602ac05380a901462f640038c6d0c9a1c3c60a8cb70ed600d42a68e3e800f2f646658477000e00e62f186231821001e5ec8ce31c9e305406c876a80070f8c0038ccb000600e466683f507ee331c624832b17b201b46cb808a807300e420880070af215fc0358327081501ae00385790afe03d4200851a8073000c0038bd900d600e4624406b999601ac6368153104a05e61f1808b000d01ae1f180070156029c054864d182a338c2ee860900d63124045c0e9052e3192035c007007303d47544003815602a40518cc30006305401c8c6d01b61c3c65b822b00d6056c0af8c650e963122035cbd9006a32dc03980c11ae228ca01cccc302f200e45ec80dd057a01ac1958ccc80d700e45ec80dd196e08ac0aa8003182a332c23b80730e421ef201cc1550006305403980071996030402c803500d6333423b881d0bba178c33686230462324c14d8c648007332c06080d501b2035c5ec8cb718da05540358ccd0072000c1b7406b87ea063c663403988ee397c40e4007999601ac1068c1504ae331419d8007172e0df41bc837719a6331c66483fb07fe0d7c7f24007841a30540458ccd000e2f6406b8c6d199611dc06c8cb700720b743f5403986760f8c12b8cc5041a305406b8c6d000e2f640358ccb01462e5c0028037007230dc6438371198e0f4c624840307fa0b4a1b8c33b07c6083460a80d718da03640038bd900d603042008c490ed6054c40f436f80b205541b8836e86771c5403542578116001c1708334841b0834003882917b108be1bb8cc8841b01ac665834b04ad03865cb85c0811f3a34665400781aa30546658007198a0d4c0458ccd01b631b423b80dd196e030474685f30d0a0b741d34007800e008e1938cc6800f))) (q (q (ReplayFast.packedGroup 6 0x861b1836101c1002e6658ccd001e30540058ccf071a3fb46628005186e008462480e51cb217fc33087230097368466340218016333c0798ea88017332c0078c15199a0cdc0028c3708e201f40998c6d02ae012c068817d0c421874312860d0d0a1f1c624816d001633141af86e500aa0d0a005c0d108e2055c0be86250d0a1884301861d01020cdc0028c3700063964372800900160154010836680fb003c60a8337199600f46668471089a001461b8ec106be0d846628a11078a12244bc403d97b2033401e404b88e6001461b82c705a20b5c6628cc7078a0f9c34b403d999a33240028c3717b200dc665847106f6392c3f585dd0bce198434283a106960154025803c80ab1984664838b071e331c66983e70a4a0e1a025cccd199611c45ec837b000a30dc01b8e4b0bce1a14369403d998a1e841a08cc6801f332c0638005186e00f404285ed0cca334404f808b009601540738c6500fa003c0018d8506560c9c6368ccd198e11dc7488379062a05540ab84cd198618ac6674055818a021c1998005186e00f402a8087019e2f62043c09f064e332c04f80c5199a01540028c37007a331c043834b0136040430386531d9a333c1f384710835026e665809b018a015404f82d1010e0d2c06a8cd101b2151c12040d99996331c1bc80c7000a30dc01e83a51d1e19fa06ac3bf199a11bc1cd816e810f332c6638379018a333402a80c7000a30dc01e8003010e03e42f685f30cca180c34281010742072c238841318da333c18b87c519a21534266823f196d01560628ccb018e001461b803d19920d3c04385ed0c06040404f8005186e00f46658ccd19920d3c02a8bd9018e021c2f9868506ee0e8420989f100450316045832b013f332c6628e8d0bda19944018bd9000a30dc01e80c5199a03541e180d9000e3a342f6865b0cca17a41a9807300be027c1648d4310860bb42e58599037213ac13a8e1881b3001461b80e501ce312463287991e8e0f3466340d59d1a17b430180c7007a03540078100818b3a342f68603018e0f1472c800f01a9026e66580c7000a30dc01e809b199a031466283c51d1a03542f6800f16ed03162a28ccb000a30dc01e80c5029e3322062c0c51276001461b803d019f06bc02a40c5813615146658005186e00f4663837901f20d2c1a78cc905a229446658cc706f233342a28003199e11c43f5884b17b1027e1bc809e8137022c00385451996001461b803d06f2026c662809f86a603e204dc32b011502560028c3707c60fe425b8c4881171b8c5ec406f819e05ea033c7a103623962023c17502d631240c08c6c807f257c7298626800b001401f809f00de33140238c4901d6332c0bc8067205e2f6441480d880cf10fc20f836d0921011e665837117b2011c0768c650136331c0378cc5172e022c4af837d0bba334c3048c0f07c603a2023c03f018a3194033809517b2011c083409598da01bc662803f000a11bc01d85e30c46324c73e8c1480cf01bc662809f007e00140018b9701be333c0b58483199605e47188bd91052022c60a837d1dba02546698e470fb220e4240806681bf0314632809f199a0014237800307d238bc3088d970ca6178c20d83bf05de00fc67180d9821e3052062cbbd018a027c2478004818b01bc04f803f000a0844088810a807700ec40e409b8006027c03783110dea0cba037c06f013e0dc4199406f807e001423780030136305404a8ccb00060c9c5ec8cd1019a018434085e100de0cec50f409b800a11bc193809b17b1027e002803f04ad022e01f800508de05e44af8e530dcd00fe002846f007e3054026813d026e31b463281510116331466580d102fa18842f0895f01b22f62045c03f182a04f4636813718ca054403a800508de332c068817d0c4218942f08685013e331c02f83791c06022c5ec8e4f1ed201841d2824f190e013c65b408b9996027c6638379007e305409e8c6d000a11bc06880030656022c666409f927600fc60a813d18da04dc6328151000a11bc66580d102fa18842f08003172e3da464386f90f6101861a5835f045e0e8201fc061007e33140028bd908de026e6658cd1006a030c02a8ce306960d3c2f38cc90d0a377c6fd837519a6151c1d24061852e332c002803f198a0184001832b199a11bc113408b80d601c4624406b82a606041f581170c3901860638cca807f00fc06180c5052e2f6201fc00508de00fc66680610652332c663837900d501865ec8803199500fe0308c49011600fc001805500e22f62030c03f000a11bc03083eb198e027c0988c6d0302187c2f5809b010d027e632803f0116021c2f480978c263d42030c03f012e199c2f78061010e331c04dc34b06a2213a04bc00508de365c31180e9030231940988c6c80c31c8c665405599c6030c71d4021844a02fa002c02106ba331402a862d000a007466840059892018466680051996025c23b89c918d90016665835d198a025c0308ccd08ee31b404d8005199e0e440ca83e31b0d026e04f809b06f20e6406f8cc7196e0c9c668876b17b209546bb409786ba33140308ccb0042044c38f8c49012e0de41bb8cc719920c9c0408cd101be1dac6be80331415025e0028ccf02260184666820307c60fac04b8cc68407044c1ae8cc500aa00840ca8cc70536056463281311d8d06560028ccf02d60d7466280551996) (ReplayFast.packedGroup 6 0x1b2005c003199a001461b808b17b200dc0038cc9078a0b746654003800a30dc0458bd9006e00040048c6d000e332403c8003064a332c6688cc5019a257c01f834d003a0b2c80585dd0bce12c432a8685190e1f5c09487e5023613e465b8cd30a06368c1c9824b199e330c229820c80030024636800f182a332c000800b019a0032005c0071992002c66386930cd6179c0048c6d001e30540008005186e2934006cde517b1002e1f1800918da00040038cc9000a30dc0058bd9006e003404a803d18ca0af42428ccf1996057421a80cd10190036199800b87c60024636835b0003022c6248cc7000e33240028c3717b200dc000800b0d2500065ec80011892331c1f183ef07d6333c666800918da12140b58005186e00dc0038cc9198e0b341bf8ccb019a392c2ee85e70cc219543428f5b067a0e8c28f89d319a5000662480011995002e333866b1b2e179c04c8a8880030d2c0028c3701ca001c6648cc7059a017c0048c6d00f2000c1a7834d182a33140288f81192e31940ac800b019a034c5ec8cb7065608241098ccd196a321c1f58001033e3a22005c159000a30dc0728cc7001231b40038cc90016182c30686150e8a049c1128435199e05ac326839519a608b41198cb7041232d2005c159000a30dc6638a8907d633341958bd9006e392c04b85dc80130024665847501a2001c6648381000a30dc0068cc70016331402082cb069a00fc1d08bd90d020ca432d847f1999002e0068cc70012332c23a8157000a30dc193800b17b100360048ccb02ae001c66482cd001a33140108ccd07ce1f7c33386231e5d00360038cc9059a0024665847501a20e041a6803f07422f64340800d0cca1f7a010c009199611d4068815706560424310817c802f0d4431b400d80120f9c1f7804b1999002e01b8039103900260038cc900120ddc6654009801a334c00b8cc302aa002c6668ccf000e332403c8005186e000c0048bd9006e032440e80450bc608c431187d900aa011a004c005186e333c0068cd30006005c66180210012013c11887d902e231940738175189205540058ccd199611dc5e0806b00463312004c00b199a001c6648005186e002402f8cc719960c9c66283c5069a00ea027c0171986002c0278ccc80ab11dc665404f82aa001c66480790cda18747978cca808b0164022400d802e330c11b8155000e332403c8005186e00345ec8059006e0324022cdef103900360068cc5002e330c11b800b199a0c9c663805f199605540038cc900f2034423b8e02801b002c66680071992001461b83c5001a002401d834d199500ee0038cc90596001461b804105d619743028100801b002c666801719860034010c0d1199500360038cc900f2055411b802117b20b2c0028c37078a01042fc85f71da2180c32d86350c3a0bac1a58351182a01140378e59196e00347bc81fd1969008602c80c91bde00ea00bc00b199a333c0038cc9000a30dc0018ccb001e034423b8c1500f618ac669801717b200dc01f881d0fd633142ee85e70a9601443198685196e01847bc804f196a321c0cf81fc802f002c6668ccb0006333c0078c1500f618ac66980d1002e331c0038cc9059a33442a38f490cca1a040e94017800601ec3158cd302ee001c6648391017e1c1c11e8cb5196e152c21d80548017333c0108cc7000e33240028c37002e01f403383e307ee1a4c0058c4880fb001461b8017198a01040038cc90042331c166837f08de10c466580d1069a0e8434086650cb6334442182ed099212bc169860f06dd005e0038cc90042331c166837f00be001461b80030656332c5ec8cd101a200dc725801d0212177430b8661062a13343158cc302aa11f465a87d902e2005a033c021198a001c6648ccb069a03446638cd100ce31940b8806d17961a04332884313a61332036c01d000615342a38cb71746334a033c01d000e3324665834d01a2001461b8041059a0dfc02f80790006039c0078c1500fa1f9408d8067196e334c643823f0c561f8466186571be2172c65a819b00d901f60a886830c460722033c00719920d340018bcb0fca046c2a28cb719a608fc109826a8043001c6648005186e0c941fa8cc519960ca45ec803f12be11bc2ee8613031e005e7418c64800f01f4010801718da332c0688345071a333c003817e8017366467d4007810e331400586210bc2257c5ec80070c3a021c66286210bc2257c5ec8ccf002e31b400581210097027462440179996012c0438cc501162f644af85e70d0a177433085e1019a0164047800f182a002c421809b18921e9c01e8167002e319403a808102ba019a040c3790102000c2fc8225017e0e3c66987d30a4e08b465a8bcb196e0d2c7bc409b86f2002c0478095010e33140458bd912be177430485e1019a0164001901b199e12145cc87c518ca089403a81590bf102560028c3701c6039407a408f810e331404785dd12be022c5ec408f87c6021c662800b0cc218246a18cc707ea0254667408b801e023a043c96d00fb003c60a4067906a333a01ec0f30f4d002e01e8067001601561938cc4801700f40058c6500aa333c0ae8005186e039c0078c15199a39642ff86090f8e31246658bc100f9019e02a8ccf199a331c0028c3700163194073800f182a019c4b68cc4807b01546678337007a332a03ecde518d90156274800f182a)) (q (ReplayFast.packedGroup 6 0xcc067888717be003c1988493110a0c4429584d4819f4214228887c812f222443f83e3124e1c44386809706961abc44180330b1e16a437986ad0dd235848328efd1462115437d85310a5e17d423c409790fe2224067858f07c6249c06a82e10bb2025a06ac88910ee0f8c43f80cf0866163c49380330b521bac3448097066a37fc61883531a8d033e0098303006621f41f883110659025e43f887907561d92036c06d10f6221c275834b092a147c213887f133a2fbc19c887c80db221c1a58495110a147c0364095910e025c44184110b3213d404a850f07c6115427f869d12ce1a241d58daf10e60b841398df52019033619c8eb48193410412140c784c21f6a029c42100a5031625285850a2e2d4402c83210d7902fe103855e80df22dc2fd8b1100dd02ee153841481733d0c7d6403b8d121a7401d40959ba202545e140b79e6a1b2a04fc2f51f9902761da84d08137096c3fc40999d0a025e287878f145d025617f86af007d02468228246811714942788d6e810f1484377404b810e2452009c42f002621bc2158ac30095021e0dd888880971044215842f00262484043804b11b6108448688f9123e1e5c3538d6109c5012e217804b002606f444f4087802610bc215890d084223e422789028097004c217886e8027021c02588b30096021c208842111ee163c0458913006616a4375864106061d54139886d088e0ebc04881b50502227407d84c5002502466a781908117012c043814b118d021e019808b010e108443382e91b860c0c01f408f8a1e15ca043c08706d2023c1db8172811f021c17e842b0f5a04e2043c411010e022e2158ac2810f16bc37586b30a4606d43e5404b8856012c4848411084223bc80886e91ac21ea447d404b8822162c02580330b521ba46b080870116138c51888d70d5e245a045c3030842104446688f5088a145435786c311e5021e0e784110b1600cc2d486e91ac2108447884e31221012e208839b084200cc566804b08aa23d2040c90511e2234c22d891280fb29d472b82c280f71ccc05a406f957a1562036c87710fa064c442406b8812247a02ccafb0981001e2a2806b1a12001c791850f0aae08fc0368fd500de10c443781910066140c6d38d2b17f233a463b8d3301a21b9402c837b02ae19f41c2905b000101b6003850f00de10c4148400780da001c287807b00fa143c05d817102ee3c8c616879f040e0a8203ecaad00da1c54003850f106218ac0b880b90f3e017c150407b8e2a171a036c45f000e3254230850f0b8e157c06e8d10800f27e42878557000e3444036406f80c6155a035c50f0aae01ac78a406d815e02c42a1406b890e120c0314017851a005a033c4cd1c11017e0d2805e80c342bc44b405f840a3db47ba4017802e000202ac4490a320242027c31f0b4603bc21083bc809b07fc15782a08097148422e4047809a03b409b8106808b074400040418272215a01fcf231b4e143c8068f0505b61b4201ec42f0ae100ee1d680b68073256c29289568017002c730402382d230ea00bc017123500363148a16800b001c011800d161612a43cf81db000a1dda011cbc3032237444e2800d17622772006cdd117860644011800d1389008e01185850b462e9452082490d4a00346de8007180234442bf8b210545008e5e181911ba22e0c00380390a72008a01cc00d000e353420690450ec5008e0118039181607b4659403983e607bc5e940239a0a2fcc0f88c9e801b37445e18191000e2d448018c9d0a2e0b8418382f50926129448d81d9001a020c01c8a1b143a27a43a0851f1dfe141a006c51716a2327425281d90322246c2ba857d0926008c65f8221049a07e401c8a1b143a27a401d8feb0a3e1b1c6f987030db2154c84a85930b8a0e6c22682a7001a0a7c39b8425091e059407b403b943a286c48d851f208e142201ccb830a721d8a011c07f00f61eec28b8220800f00140038bc30322374401180390986295480184a9203e29bc15f8a3e807337fc0038bc30322374442580dd01b632fc1628a3e804737fc0078007178606446e88ba50046212c26390030b7e138443786ff007228544e24039900e09a2011c91b015202ac06e853d142a00844f483270682291a007c0070f360c1c0118d82800f0124739800f0092001c60c8d82806f0ec46408c7e800f003c003802381ba3c8a003c00f000e01243a88d1900463a8c7914023955a003e00380491b06028c3a8800f097e16fc2708d191cea37fc37f8856801f001c0248d8301461d4468c8f0b174a3744193832b001e008c14788688047360c44582910041003e6e880491b060a541938f0b174a222c0108036800f3c2c5d280491ba2001c193800f004600dc6c182931116008201bc0b51235008e6e88da71cea1632010c08b002f134c380400f800e12f4525400d92ee282a005c5250a42284a003cf0b000a00b45d280491ba237fc6c180ab06920d0c6d38e751e160b146ff80b51236022c52389e903a22a42002cdd10521000e6208d4518c634dc6a98c83186635440b08473002d00060048c6d00060d2c0058cc50002332c0038cc9069e305465682cf00a2022c5ec8005186e00dc0668e4b0bbe180464b8c6501ce04041df82fb061d000e0458bd9000a30dc01b8ccb019a392c2f38685000e33241bb8cd1000633340048c6d07420e8c2388ccf02d6) (ReplayFast.packedGroup 6 0xcfc29c83e3068e0424021850519de302466085f080870f8c38581890f06010c29284b48213158c52940e181d2111c2c181c5005e012402b8e851b9231ac29c83cf04f603ec2b682151c8e071c0d181b500060f8c2dd801b001e01a473a8dbf064e0b0c0558c1f054e0d0c07085630b9233940f48c1719b233741a788d481c337242c4801b001e00dc45580e104e6074432140f9834e06945968dac81e312f472e40e9801e000c74284f510ce218c434811d10b1035674280e8819f08445ee89ff07b5006e00d85bf01e23c8406a806908861e8c00780cf0376219a078c0d500060f8c73a8dbf014e02ac23640d58f46000c1f1833f091e03543d1800307c6063407880e9030903c66be82bb09ce003a06acd7d003610fc22185bf0f460124007800307c6410407882bb031a0cd40c280f50abe0bd43fa885910d216cc06a886c81e3000c1f1848f0f460cfa00dc01b092103266df8eae80371e8c007800307c635f415d801b0f0e042406480f101d2379c27340c99afa006c0848dc90ada0aec00183e301921e8c07c4109937e39d475740f9801e000c19a84bd0182078a00dc01b031a061200dcd7d05761e8c007800307c603a4078801b005e361427340f181ee1222074c1dd017a2022067c85910d2219c0e880de8093012422082f710ae1c5c02440c994ea3d142454049809220cc42b404981e2146417b80e9009235f46e480cf0aea3acc19a8f8920860d9418080311962069415a81868093000c1f18dff1cea369c02480c91b9103a628c883301d23c8407c41018356411410e40f9801e000c6e4859f10ce03e4277886881f30f8c433885910d606ec2ce8273092e3e7435889350ba903de1c886de81e303a4419810a81d3414c6f040e7a0a63fd2071c21905a9000e001800e81bf13bc31740dd800e112a06ac4f303a2339a064c5170aea047c4e38da700fe0b0c68c829917f9000e6e8800310c1017602e8f5c8183077c0d68bd4800742d40018dc90b3e23ca05bcc7904dd01f66a68c0480070a3c07384c91afa160c03e8dff1ba2047c6e485750f2a03045f480df01920aec06e8da7029a05144258c9d08c6035441d80e3016e13cc292800281c7208c81e40c9899237fc06482c31cea327405b853909e614946738cb303c2341206fc2b7056a05340a282991f41030608f84c91bfe032407386f51c62369405580c11d02222c1538277183e037c0748e0b214a3bb419180e319ca1c2c279857b0a6e14947198c6281d306d407384c90a2e00bc1918ce50e161dec02140df8446193c10d407d81ce374403e8517016e229c06f88f0816f2a645a18b4509de06ec05b8f3a80fb37246e880e71afa03c46c8807d057623dc279803711dd01f66e480f10b06397470587950aea374407384c900fa0a1c0748a7701ea346409a82c3054e23dc00f88a681eb00bc2b8833481d315d409d814317fa346447b88f1146a12e2073c4c91b9237442ba80e70b7e39b407580e904c23e3449f8dcb0a3a03cc27381b501ea04ec0a1814117fa0b0c68c88f1054e13bc1b940f584c213242df8e6d01e6139c05f8fa081e737fc6df822281d702a4055826514b503a66e8889081cf1fec09c8807209501261118049196103865b68b631fa62daa06fc1bb03a2358a04bcff307ba15fc1dc8b110ece04bc24d81a50ee5023e04b81cf01be12b4208808f0606169c49683a9037e070422381d7102a0f6206fc0970066037c1428411060604442bf889111262e2471440df816a025c0e78b870316219a04bc097039e238a04bc2e30ce200cc2d38b93000e0c6445a85910b561ba46b086f10bae1b043758df3001e2f3c18e86af036e0ce42ca8731012d036629a898281ab16fc36440cf85f200ba04bc58b0a42349479885071e06153c2a8816309460e741cb81fa812b11bc04a813910ae02564ea858b006611bc04a8e290de21ba42eb8d61012e148416f90630b8a09341538041039e234c1e58866812f02542c58913092e39e40074095812a00cc71486e91ac21bc42eb858b0e321c74459852105be349429485c50a9e034c11584590ca102560198e290dd219246b086f10bae1b0404b80951be6162c23780cf04e614847788d2509c6418c2a885c51d36153c22c822b1aae010436580d510c2023443440d5a172233a067c901012f00cc2288e290dd23584692889d0f82236485c886c812b162c01990a2811f0c240c8406d944e003e442885510e2025443f808f10e609cc00788810b0610f443b849700da21e42998dd110f60eac2ce84131f6101b6007888118d63a1c0368882811f003c0478880812b215443a800f11021c5c047c1cf1111003e00788550c7a21c2007c00f0dfa2152007c08f10f2025c43d800f10ee151443f899d019e104404a84790d521a74442878910f9025643f844f10f9003e43f800f019e02546e8887a819f023c43c800f10fe033c443850f216a21ec6e483ab082615d468984fe819f215437e800f1d0a151443f899d011e21e404b887b0826158444140979ba2003a047c4f5001f003c04789270606298442a408f9112003c43f871310aa023c04b90b910e1025e4ce830b10f9003e007887910fe222443b888520ae21f2007c88910fe003c44386af019e220a007c0d5012e0bfc43d800f066903564448cb91bb61bc4360858b10fe10cc35782ff1106)))) (q (q (ReplayFast.packedGroup 6 0x373483540498022011c48a88db11d60b9407d88db120601ac6af8b5e8023247c48a88c90316110c02388db17d2051c041812300220134475890300d60122026c8c90886062c0a3812317d2020c0238025095623e448f88db120601ac1d983591dd235a2024c2e51aca41aa008c8c9122a264c0084047919221bc0cc889e808723e448f88db120601ac40780b88063293c672891a8057115c297898e804f009c01580310b16009a018c5ab0066009a015c0430dd637cc023802b080a1bac34e802700ea01e4024814b0062204a024c6eb0d3a37cc013814b00ea01dc40988371af21fa46b485651f2500ae3758df30cea00ac5d880270a1e0124026804f00be0642027c5850a1e17040138049009a00cc03c8073185e143c1b28a2304ba3dd2026c027006601e403b8cec80930ac40b9402b8f6a145c03c807300ee1dc485c87f310920d6428682e1093a00aa023c0430dd6011c013814b106e009c0a580490dd6011c3c68585009a1ec43b7404d8dd619d403c8073105a0d5c3b790b90fe1012637587b3008f37cc8244043816a009e013872480633b4c3fe4027804e00c401bc431000500c63ba884d0f7200c41538027031601e403b87cf0b2e409c428851304c23f545e2855a8063009c221818b00ee1ee4775878710a21e4c41e84f90376155442640278e7e1d6439c820f004e1cbc705870880573f343a3402780f201d476986a10cf2000c208907b05c21a8c1d6858300e61c24634871d0e521e741ab87430ea610a4806873509262992012c02506d604ac077804f02320c6c2344025804a42b4024830500a2041c0768423008e00c40a5891b0b260bcc17085871e261c6c5c182a7004e052c48d86b10ffe4022013cd610b890096012805100920c14179802b004e010a015c5bf0846011c018814b00a201241818e990056088c656858c805709840264027805601241818305038d00960288049060a0c0c0138025006d01466358423008e00c40a58049060601365c1853905221f32018c047176201241818421076a00c413d8866806314e4023842300920c0c74c858707ae00c41488a0d1a6a2e0c750821680630134211804906063a642bb804900a20134023830505e6108474c83b50b0e00c402b872d015a32a414340578352085a018c0510af2040c023842300920c141798b1100620a445de82c480a301242118303009a3a640288576809b0124023830508423e7c21f84891632117c02b8107019e0094026885280af13dc02340518dba148a023c0490606015c29f8513060a0bcc21083b500a209ec04e81030e4e080401888bf008e026a028c42300a1015e024830308460b8474c80b515aa246c56b8aaf15a22b1c28f84eb0149014e03289628093012478f8a6100a1012621090b500920a441f0833480a302d44b4404980c23c7c0298f4b0b7e3a641788a6100ae2b4c11081df00c210845cf8051068229441a188410092101a028cad30a460142030c05705e2108412f86f50669015e7a585bf14c23a640298421043a088c0ef8ec1216a0a440364051851a246c52389e9008a2a42024c0ab00e100c601887271f75010e07c8030806f041c85685bf038e1b5200dc26d027100660a082c480073a1400c8dff00d2010c007800301d61bd44258dbf016e2a1c0308897113213bc06f8caf194e30d40e88e7e80070064021801b0092003c00183e301461f5401b807d016e02a460f81dd00a2115402b891911d2074479f405789e6099a028c90b09e6241a01bc0490036028c3ea80190086003c00183e3006e02dc0288056806f02a406d8c1f1116077401b890b120e07442928ce6816f212c06440a38086000c1f18019023e006c00780a31a8e31741f483eb1a9634e407b8c1f2195028e051890711ca24642098087122d028e279890b116623a41d5841308aa1bbc23c84cb0d5a299203ec07d09de13cc489407d921e13e448c405180fa0144489839b11a501f6133891880a306ec2cc83e3115e014458b827303a21cbc465872b11d21ac435c86b30d321ab436c8e1909b20f9436d405791c2241c48280518b320eac1f181bb115e09cc70c40199afa000c1f180490036010c00c805700fa003c07a84e7057637242c48333067e0c443af805080af000c1f1805700fb0354199405780060f8c0248019014601f405b8043001e0f8c2738de7066a0ccc19f8c051dae1fd402b80ab08263e040f38537153638443b640b78146006c44a40a38086145c6e48575097e0bd417085890032006c007800307c60ccc19f83110fea014402b841308aa371202bc8e911ca223427984551aa5014647088ab1212242c48383ab04e6422c24e84f31cd5006600c8dc90aea4034287800307c60bd460c8cf880330cd400c82cf066500666be804900860cd407a8dc90af2003c187801900a2076c54389cf09cd010e02180e701d1010e02180e9088e37241e785790aea167c2b6827b17ba015c6ff884b1b4a38c417980a31d023e4405b872d053206ca02bc0e9079e09ec081844717ba0bcc07484471b9215b42cf85750af2010c00d800f00060f8c6028333017a02ac6ca80d50366139c1058ac304d5010e07484470086414c07883d8808703a4073802f0092015c74281c7034606940cd80e9088e160c0e281b500060f8c2dd801b001e37242c4856d18d6391c10a80e10eda) (q (ReplayFast.packedGroup 6 0x1cda032c019006638a437885d700c20e6c83180651662023c566406580c200640198e290de2175c831839b14e62d6440c80c480c300a400c8bb110c6145c5ae87b1012a2d3a02fc0290032218c02f84430316299c0198b5319c23c4c5aa405f9692006404a8b52808f38a43748d610de2175c2c58f3105be417c6e082ab0552011a02ec4190399016600c803313ad015e0148d6c80ab143c5e186af05fe0be40498c50807f145c018c7bf000500b6019898e805300b40148033175100b62c180188053160c14840179d6235545824015800a143c55580151e46005c5a38b0b0aea031c2da4017955a147400a8dd10132001c27a80030822001401f82e10272126200acf23000a143c00a823b1d563f343cf83070385005628780151f9a129402b40159e46001455b8aac800b2d445d880070b0a001400a805916a216140038bb1000a005400b80c5160e15741ca8aac802f16140038bb116a2001400a8517183e005c58385c6802f0014003858517622d4402c801580fe005401480af006202b4058846a800b005c002801700aa3e94062805d03fe017c01687d080bf3e940e08bb10a2e1c9c037818680bb005c02a8517017e3e945d888bf00b309e43e8405583822d445d8858504b6081c45f857f0af215f479b8031059e103c29d84fa806322fc2be85790e92061c05682b2802f145c00b80591e6e130417a80311bd606ac0c340318062005c0038e4517be16142258f128063005c79b803100aa015e2cf8e85064a139202ac5171e6e0bd402c8bb117ee1c9c3e8812d054607fc5a882a5190a001c02a80a700f60a343bf83bb108901565d882b28063005c79b82f50a2e01642608bb100622fdc3e88727025a02fc1514031802e3cdc17a8e4517be145c02c8b511762001c02b88b70f4a0c8c765809b056602b439380550061015e79b82f50a2e01642608187040e3c8a00bc5170afa005c14e80bf00ae27545d882e9178601544b440578afa005c14f8b111a0d005e5d888b70afa12942ba858505b2005a018c5fb1622029c03d8b850061005e252857d0bf62c442ba8bb10a2e1564131823b00f61d3400b405581ba1fea028c57f04e23ef41ef4027804e3a22027c0270871013601386da8097009c3554049804e1732023c0271aad00f601385d0806b009c050402f804e17e2011c0270b9d00860138638803b4104080400d94522582004cbb10b6a3ed42ba8009001a0b1400e8da7193a01f4007401d801e2ec47da8009001a0b1400e9045000207ac29c8bfb1232151c5fa401da08a0004267800f03d614e45fd400d80123ed45d88021012200343b588870a72011a006c5b5001200840118fb51762097c11c85390572024400080350b420b0400e84cf17f631646758d0f185607ac141800c803b16d400180090042008c10a85830b82121c6c885a1058215d47da8bb10572024401a801d005e346409f81351cc62ff2017c003090e160c01788690f2a158c1a3803d0ed2309c45140239f6a02443bb800e804300d400485b50aea16840018fb517620cac16080911cea32742dc8329004609640248d9b0a82008443440498572000400e81830fba118c2b183750ed2342c6518d151a3607940ea402381b6360c73a82bf01e6086c01185bf053219a2023c04719ee153469640478a8e152467840359bfe3ed4048800f0eee084c3b54009804e16d42d080031f6a0b0462b805b001201240488001006a035c0238e7b1a66012c0b082b90ed633d41148d571a55012e01a8fb50092024400485b50b420b0415f8ded0426082408a4047806a01247da80910012160c5d880e30eee002c4004035804e3ed402480910002011c5fc80090b6a16841608c5700b6000c5d88c29006a030c025825f04b20ae46868faf046a057c2dc804d030602143ab85e906ea0172026cc291cf6366c699854100ce34d419283890fee0222025cbf9018600d4000876b19ea08a4129863b0bc20fb2024c027000600241958d170b6a16841608c5700b63ed40488e751c6237fc0008ca5187a3dac61483291a5606740728d1d1d1a0b2470940099f6a0b148228c7700122ec4023800f03a222cc2928800808f3ed45d88919122e148440040438736021a00cc91f0032236c0238921008624344978902803300646bc8049009621ba024c049122a2734490404b809224544908043123e015409c4049808621bc85c8138803321bc44f8019066e27cc035801980322484023c89f1762232200cc019113e21bc48f81f9001e012448a90b9008d012676a8f252131011e007891f0a8a07e4021890d11b615bc023891b1172142c02486cf09f219ec48a83550a2e2652024c50b0dae2eca023c49d0a3e13cc5f740198032012c021890d1192227c00c81b50b86248448f88eb0eb6145c110808310de42e446d83570cee19cc34586bb1f8a09fc79c891b018a23e200cc89f008e21bc48f88c90086243400c8261124220bc481401991920a4428b8585043e00642e04047913e247c48a88c9001e21bc1488047124213e445c8760808f144c2e18261200e2f9410f81331b59010e43780119206010c475804700d6004400389211192236c48f905d089a3d0c3c4404380220c0c00880071242011c20f8042802323240c58b87002203ec48a88c90316110c02388db123e23ac172804901060524091890316be) (ReplayFast.packedGroup 6 0x6440da8303005a00e485d80fb0026025a00dc44700a22c4426283af061a01ba005c0070272005c008800500d2064418180070016015c287900d1556008200bc011000a01a40c880070066169c00f801701b2118c0324017800e004400283f302710016003801711c20044002801b0a2e00cc011808f0b5e1bac3448071132a0f1a011c0050022023400d40178022001c05a80050036008c0198e290dd2358403380330022001c05a8005003638a4375869d0d12008c28b8bb1011a1abc7e6808f05c201643858245002d008e011808d011d008e5d880330b1616ac37986ad0dd61a2404686af004623845948add14761e5a011c03b00b1006e00380550272004400284a5021a007c00d842c803f137c0d18ba4800b018c008804f217206440da8033000e001471486eb0c82014c0058035003e42ec0598060803f001c029801100c600140198e29009e42e40c881b5001600d402e86e90c921bc431886eb0b1609f407f80fd00e21b8424f84a1003e2a9c5b8884703a2373c01581f503ee0aac15480cb0091007e00380530022018c00280331c52013c85c8191036a002c01a805d0b1609f437580710dc2128424f80fd01fe1bc42eb804b15de2a84415801f14e6022c01182ab0552034c1cb802e809700cc71486eb0d1210641e3806b0fde012a035c6f10bae31f202ec03317022be45b5883f00b900d60198e290de21b042c5803500d610644c6827d00e2267c48c4071875a0162035cb6d1ca2378c55140359c521ba46b086f10bae1bac34e864100d6422c2a8854f04a2093c0d0858b104e2bb454f8d251e620e5c85d816301fa00d402c8619024a41aa035ce290dd23584033c0771a49013e0198e290de21b040274063800e002c09c805500af25344a781a112a1015600381390022143c02a844b00bd014e00380530272250a029c033000e38a437885d70d822384008800b000a223402b80532172018c5d98b291bc62c92031cadb1bc62b72029c00b00ae22340198e290de21b04029405795262a540d08a9680a725f46f1897a809f00cc005886910d61b2c42c4047976204e2010caa9095204ba003c021000e21aa01dc517011a3f340478f28800f00440038021128e21b2010c0110c7a226c01d8021006638a43748d610b160b7c798824d054e389405a403b8022145403340218022001c2218021085609dc51e402180b200cc00881911c521bac34e8a5914922a0c8358123008d005e46e8016803700cc71486e91ac225144a484e3129d004600d801100d5006e008801b039e268200dc011039e006c4d180330022169c29086b500a5006e00d8071006602d40318dcb15fa3baa00dc011039e265c008801b039e01dc016851d1b96258a00dc011003600cc71486e91ac2016469f8521039e268a00dc011039e265a008c0b50066169c00882910559004609c81cf006638a437986ad0dd6004400d8b7b16ca01642288021163a01a401284168043073c20c803b0a21006e02c80331c521ba46b0858b016a073c00885a700362d9c16f8f31049a02ea00dc1cf006638a43748d610dd602d40088d3f20f21484153801b009e085c57a8021038e415c2bf8105163d013e0e7803b00d22c7a008c011088601c403981cf032e28da008c139002202d41308059016a00cc2d380bb20f1008637681cf08a22e242fe90cf0042009457083391681008658e833915b1004609c8bb1039e2b22005c057002201ec0108033000a38a444386f10dd2175c6b0800b00fa2ecc03f905f08e2013c3c080690f0901fe4fa806913c901f603d8057000a221c010851700fd002e02b807b006638a43748d61000a221c0108517005a349403e800a80ff002c290807d9b1227d2010c05700fa004420c8ddb0de61ab437885d700f600cc002888700421e4402689e48043162c00884191bb61ba46b0807b00ae0014443852900fa00cc37885d720c6349482f8f3105be1e0422c839f0456008203ec05700f642e400884191bb61bcc35686e91ac21bac34e86890eba016422890a10a5a3e1c1858d3f1e3a37741c1861902b608dc068803480f7004423784d680af073c440404794c63952008c0b5039e011c5028933002226f2023c057124626bc3bc82e7110e00cc02389c080af02d45d8888700ae00443c589cb0066011c5034057816a2ec4443875d124a00cc02389368077106401d4011802200dc50740118886017c10a803700ae085c00840638906121c0318dca80f310a4001407788a20162014c02908f501d6014879480e700a42d8407180523c4a037c0290b0101a662f806880db00a46344069805201a463487b700d33ae428a851900d201ae0e7894a80d33ae428c895280cb0a446994061974e263202fc0290b81016602c8dd100b2017c45e88630dfa000c218841100b2005447d88ed1202233c1cd808711fd017e4548059117a000c21788fd11da0164001841111be00a42cb827310c610f446782e514f6125c47f4059803202d400c814b00be018443180590272001c536405980b2018643190b90a2e019c03089e100ca27f2030c51710c60184033c0290f61018600c80331c521ba46b0806110c642e40c881c1037e145c2c580690fce2ba40d08f3100ce2b9a034c019006638a43748d6100c2218c85c8191038206fc28b858b00ca20445a681a11e622d2c033c2a7013e))) (q (q (ReplayFast.packedGroup 5 0x16447284b311cd004e00486fd0002004442f400980020044004802b10bd002600080111196002400c801d0002004400988e10736001427c81bb0d3e000400880791605007600280190002004403c8b008033001400080110026238400184110032010c58e4019800a0004008801311c20e6c00480030822007400c8478803b0004008801308aa238200cc011000206ec27c86a90d663e744734009800a00440008079125627ac002800308220004008801311c201b44ef804313e90006009800f006200240128517005a0074000886510ba186c434839b09e6337a000c009004a00c400f80fb00b2006401982e1000100ce00288a30a2e00b446a859b04e60eb400184111f62127446b4019800a0024012851700b200c4016801f001e004c07d8003082200cc139800105c238d434686870d12175c32486a9003213cc2cd84b31d36013448440018a2e00045a884c7097e07042be84a716221d4439b82b7091900ce002803100261514001841111561f5403c88b10e0a229a012c0310066228c45682e5004900ce0198013120a00c44698059125e2442019c0050062003c0098003082206ec27c80350066234201ac005001e06ec27c8031000610440198079119a167422a909b11ad0096002800f037613e4001841109761ae4347802480673b6c02c40318062004c0368856806301d442c8059075a00c4433886b000a003c1d68273092e426435885d500f216744304031800a01d442c8273001e00fc435861b10d213cc2cd8e68805b00c4002401f800a00240018411001e004c01680750066007c1e4856907563c4403c88f0803f001400785450006104434686890d6e1aa400f8079010100ce0028009005a01d400980030822145c02c83ad1ba61a3434386910d12175c32386a900661efc00cc0050006104446a890700321e5a019c005001e000c20884f3005e1c64455804d114500be85d90b7217d00b6002800f00061044008810b10b209cc7888867007e030430d886909e630e2004c005006e0102000c00f00360024048861b000100260028009000a00dc09c402b800a00dc0364027800a000c20880259c6a0162011c05f004a008c4364025804a13e4433878710ad0096002802505ee215a012c00500be219403c802310da215c3c3886b10ce426435886b31ac21b64271906312d5008e28988568023004400240218f56242a00fc5671e21006e7da800480331144483401789263cda009c0370009004621780028017166c6e7400780b6009a002c019000a02d400380110066169c1818069032206d400b800b176200942d28e290dd6190400d80d9006638a4375864100d2) (ReplayFast.packedGroup 3 0xdc002800700ea387c000842c800f011c00280090006000400888e91216001c48981bb00f223dc006891c800f001c31f86450d1e04e400088b3002223a428b8059005a009c1d6891905c2005c85f4007800a000445982730e9e242c00888e90012227428b8059005a0eb448c859b000e1a1c01382e100f23cdc010891d09260332003c59b000607441d6851704e61a6c324802f217e002c14480fd01fe127c250815f007a001c30c8f511c6d0026000804711b1000e000888700062ec449140038002221c5d88139000a00044438015000610445d88923005226f2000c0050022000400988cb114a003c004888f007e)) (q (ReplayFast.packedGroup 1 0x4060804480030004461400580022282001c28b0003000c0028007000221b2002c00704c2215a001c005006e001c001800110da20840114007800a) (ReplayFast.packedGroup 0 0xc00d8005001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24553 : (runProg 6 (evenMask 217) (s24553,get4 s24553 0) p24553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h63 h64 h76 h84 h90 h91 h93 h100 h104 h109 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4575 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1054 93),(R (R Z5169 u84 84) u109 109),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2233,Z6870,Z2233,Z2233⟩,Z3413⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5305 u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7486 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3691⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R (R Z4880 u12 12) u76 76) u109 109),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u100 Z1751 100),Z5755,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2691 u36 36),(R Z7728 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3883⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5021 u14 14) u109 109),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u7 Z1992 7),(R Z5863 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u121 Z2964 121) u125 125),(R Z4145 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4644 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1127 u94 94),(R (R Z5211 u22 22) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2270 100),(R Z6995 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3471⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4800 u12 12) u32 32) u76 76) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5490 u91 91) u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u57 Z2522 57),(R Z7523 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3738⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4901 u12 12) u76 76),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1805,Z5777,Z1805,Z1805⟩,⟨(R u63 Z2827 63),(R (R Z7754 u28 28) u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R (R Z3997 u12 12) u32 32) u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z5043 u14 14) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2052 u36 36),(R Z6546 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z3047 121),(R Z4218 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4696 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),(R Z5258 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2388 126),(R Z7172 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3564⟩,⟨⟨Z334,(R (R (R Z4832 u12 12) u32 32) u76 76),Z334,Z334⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5626 u32 32) u109 109),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2608 u116 116),Z7587,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3789⟩,⟨⟨Z693,(R (R Z4926 u14 14) u22 22),Z693,Z693⟩,⟨(R Z1919 u109 109),(R Z5803 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2876 u127 127),(R Z7840 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z909,(R (R (R Z5069 u22 22) u84 84) u117 117),Z909,Z909⟩,⟨Z2140,(R Z6791 u116 116),Z2140,Z2140⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4742 u12 12) u14 14) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1223,(R Z5282 u22 22),Z1223,Z1223⟩,⟨Z2434,(R Z7288 u116 116),Z2434,Z2434⟩,Z3642⟩,⟨⟨(R Z386 u104 104),(R (R Z4861 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1712,Z5719,Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z7627,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3835⟩,⟨⟨(R u7 Z723 7),(R (R Z4984 u14 14) u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1959,(R Z5835 u109 109),Z1959,Z1959⟩,(R u57 Z2939 57),(R (R Z4055 u14 14) u22 22)⟩,⟨⟨Z971,(R (R Z5140 u84 84) u109 109),Z971,Z971⟩,⟨Z2188,Z6814,Z2188,Z2188⟩,Z3353,(R Z4460 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4590 u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1105,(R Z5175 u84 84),Z1105,Z1105⟩,⟨Z2238,(R Z6881 u116 116),Z2238,Z2238⟩,Z3422⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1365 u28 28),(R (R Z5432 u32 32) u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7494,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3708⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1755,(R Z5761 u109 109),Z1755,Z1755⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7737 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R (R Z3975 u12 12) u14 14) u76 76)⟩,⟨⟨Z799,(R Z5027 u14 14),Z799,Z799⟩,⟨(R u7 Z1997 7),(R Z5990 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1135 7),(R (R Z5215 u22 22) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2276 100),(R (R Z6999 u28 28) u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3498⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4805 u12 12) u76 76) u91 91) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u63 Z1571 63),(R Z5598 u32 32),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2542 121),Z7554,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3759⟩,⟨⟨Z626,(R (R Z4910 u14 14) u84 84),Z626,Z626⟩,⟨(R u100 Z1853 100),(R Z5783 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2833 63),(R (R Z7759 u28 28) u104 104),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4007 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5051 u14 14) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2083,(R (R Z6562 u28 28) u116 116),Z2083,Z2083⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4224 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4711 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1174 71),(R Z5265 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2394 126),(R Z7217 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3572⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4836 u12 12) u32 32) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1663 1),(R Z5632 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z7591 u28 28),Z2613,Z2613⟩,Z3803⟩,⟨⟨(R Z702 u94 94),(R (R Z4930 u14 14) u22 22),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5817 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2885,(R Z7845 u104 104),Z2885,Z2885⟩,(R (R (R Z4034 u12 12) u76 76) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5093 u84 84) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6799,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4353 u91 91) u117 117)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4746 u12 12) u14 14) u76 76),Z141,Z141⟩,⟨(R Z1230 u84 84),(R (R Z5287 u22 22) u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7398,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3649⟩,⟨⟨(R u1 Z398 1),(R (R Z4865 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1732,(R (R Z5728 u109 109) u117 117),Z1732,Z1732⟩,⟨Z2665,(R (R Z7650 u28 28) u116 116),Z2665,Z2665⟩,Z3858⟩,⟨⟨(R u71 Z739 71),(R (R Z4989 u14 14) u32 32),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1971 u104 104),Z5841,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 Z2947 57),(R Z4099 u14 14)⟩,⟨⟨Z977,(R Z5146 u84 84),Z977,Z977⟩,⟨Z2196,(R Z6829 u28 28),Z2196,Z2196⟩,Z3372,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4624 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,(R Z5181 u84 84),Z1112,Z1112⟩,⟨Z2242,Z6953,Z2242,Z2242⟩,Z3430⟩,⟨⟨Z293,(R (R (R Z4775 u12 12) u22 22) u76 76),Z293,Z293⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5462 u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7499 u116 116),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3715⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4890 u12 12) u76 76) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1765,(R Z5766 u109 109),Z1765,Z1765⟩,⟨(R u126 Z2812 126),(R Z7742 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5032 u14 14) u109 109) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2021 71),(R Z6254 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3022 57),(R (R Z4173 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4664,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1143 7),(R (R Z5236 u22 22) u32 32),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2285 100),(R Z7032 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3512⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1582 93),(R Z5608 u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2576,(R Z7564 u116 116),Z2576,Z2576⟩,Z3775⟩,⟨⟨Z679,(R (R Z4914 u14 14) u84 84),Z679,Z679⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5792 u109 109) u117 117),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u63 Z2843 63),(R (R Z7764 u28 28) u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z4013 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2093 57),Z6720,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3107,(R (R Z4237 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4723,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,(R Z5270 u22 22),Z1201,Z1201⟩,⟨(R u63 Z2404 63),(R Z7248 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3611⟩,⟨⟨(R u7 Z343 7),(R (R Z4852 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1692 65),(R Z5641 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R (R Z7595 u28 28) u116 116),Z2623,Z2623⟩,Z3821⟩,⟨⟨(R u7 Z707 7),(R (R Z4934 u14 14) u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1931,(R Z5821 u109 109),Z1931,Z1931⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7851 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨Z926,(R (R Z5118 u32 32) u84 84),Z926,Z926⟩,⟨Z2166,(R Z6804 u116 116),Z2166,Z2166⟩,Z3323,(R Z4430 u32 32)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z4751 u12 12) u22 22) u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,(R Z5292 u22 22),Z1235,Z1235⟩,⟨Z2459,(R Z7439 u104 104),Z2459,Z2459⟩,Z3668⟩,⟨⟨(R u65 Z422 65),(R (R Z4870 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1739 100),Z5735,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2671,(R (R Z7692 u28 28) u104 104),Z2671,Z2671⟩,Z3862⟩,⟨⟨(R u71 Z746 71),(R Z5007 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1975,(R Z5847 u117 117),Z1975,Z1975⟩,(R u121 Z2952 121),(R Z4111 u14 14)⟩,⟨⟨Z986,(R Z5151 u84 84),Z986,Z986⟩,⟨Z2210,(R Z6837 u116 116),Z2210,Z2210⟩,Z3378,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4636 u109 109) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R (R Z5187 u84 84) u117 117),Z1121,Z1121⟩,⟨Z2254,(R Z6969 u116 116),Z2254,Z2254⟩,Z3446⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4779 u12 12) u22 22) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1487 93),(R Z5478 u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2515 57),Z7515,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3732⟩,⟨⟨Z532,(R (R Z4895 u12 12) u76 76),Z532,Z532⟩,⟨(R u100 Z1794 100),Z5772,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2818 126),(R Z7750 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z3989 u12 12) u76 76) u91 91)⟩,⟨⟨(R Z810 u76 76),(R Z5037 u14 14),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2038,(R Z6454 u28 28),Z2038,Z2038⟩,(R u57 Z3032 57),(R Z4211 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4680 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1158 71),(R (R Z5242 u22 22) u32 32),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7105 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4828 u12 12) u32 32) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1640,(R Z5614 u32 32),Z1640,Z1640⟩,⟨(R (R Z2585 u54 54) u58 58),Z7581,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3782⟩,⟨⟨Z685,(R (R Z4918 u14 14) u84 84),Z685,Z685⟩,⟨Z1879,Z5797,Z1879,Z1879⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7825 u104 104) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R (R Z4019 u12 12) u76 76) u109 109)⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5065 u22 22) u84 84) u109 109),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u121 Z2119 121),Z6753,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3123 u116 116) u128 128),(R Z4247 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z4736 u12 12) u14 14) u76 76) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1210,(R Z5274 u22 22),Z1210,Z1210⟩,⟨(R u63 Z2411 63),(R Z7256 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3633⟩,⟨⟨(R u71 Z363 71),(R (R Z4856 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1700 65),Z5711,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,Z7620,Z2637,Z2637⟩,Z3827⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4962 u14 14) u91 91) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5828 u109 109) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4043 u12 12) u76 76)⟩,⟨⟨(R Z966 u84 84),(R (R Z5122 u32 32) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2183,(R Z6808 u28 28),Z2183,Z2183⟩,Z3337,(R Z4443 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5296 u22 22),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7476,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3675⟩,⟨⟨Z436,(R (R Z4874 u12 12) u76 76),Z436,Z436⟩,⟨Z1744,(R Z5743 u117 117),Z1744,Z1744⟩,⟨Z2679,Z7715,Z2679,Z2679⟩,Z3875⟩,⟨⟨Z758,(R Z5014 u14 14),Z758,Z758⟩,⟨(R u7 Z1984 7),Z5855,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2957 121),(R (R Z4121 u22 22) u84 84)⟩,⟨⟨Z1023,(R Z5155 u84 84),Z1023,Z1023⟩,⟨Z2224,(R (R Z6846 u28 28) u116 116),Z2224,Z2224⟩,Z3385,Z4563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4579,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1060 93),(R (R Z5170 u84 84) u109 109),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2234,(R Z6874 u104 104),Z2234,Z2234⟩,Z3415⟩,⟨⟨Z247,(R (R (R Z4763 u12 12) u76 76) u84 84),Z247,Z247⟩,⟨Z1358,(R (R Z5307 u22 22) u117 117),Z1358,Z1358⟩,⟨Z2484,(R Z7488 u116 116),Z2484,Z2484⟩,Z3692⟩,⟨⟨Z473,(R (R (R Z4881 u12 12) u76 76) u109 109),Z473,Z473⟩,⟨(R u100 Z1752 100),(R Z5757 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2731,Z7729,Z2731,Z2731⟩,Z3884⟩,⟨⟨Z787,(R Z5022 u14 14),Z787,Z787⟩,⟨(R u7 Z1993 7),(R Z5864 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1128 u94 94),(R (R Z5212 u22 22) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2271,(R (R Z6996 u28 28) u104 104),Z2271,Z2271⟩,Z3472⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5491 u91 91),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2525 57),(R Z7528 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3739⟩,⟨⟨Z599,(R (R (R Z4904 u14 14) u22 22) u84 84),Z599,Z599⟩,⟨Z1817,(R Z5779 u117 117),Z1817,Z1817⟩,⟨Z2828,(R Z7755 u28 28),Z2828,Z2828⟩,(R (R (R Z3998 u12 12) u32 32) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5044 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2053 u36 36),(R (R Z6550 u28 28) u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z3058 121),(R (R Z4221 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4700,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),(R (R Z5260 u22 22) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2390 126),Z7202,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3568⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4833 u12 12) u32 32) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5628 u32 32) u109 109) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2610 u116 116),(R Z7588 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3794⟩,⟨⟨Z696,(R (R Z4927 u14 14) u22 22),Z696,Z696⟩,⟨(R Z1920 u117 117),Z5804,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7841,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5070 u22 22) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2145,Z6793,Z2145,Z2145⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4337 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z4743 u12 12) u14 14) u76 76) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1224,(R Z5283 u22 22),Z1224,Z1224⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7292 u116 116),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3644⟩,⟨⟨Z387,(R (R Z4862 u12 12) u76 76),Z387,Z387⟩,⟨Z1720,(R Z5721 u117 117),Z1720,Z1720⟩,⟨(R Z2662 u116 116),(R Z7630 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3837⟩,⟨⟨(R u7 Z725 7),(R (R Z4985 u14 14) u32 32),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1960,Z5838,Z1960,Z1960⟩,(R u57 Z2940 57),(R (R Z4056 u14 14) u22 22)⟩,⟨⟨Z973,(R Z5142 u84 84),Z973,Z973⟩,⟨Z2189,Z6815,Z2189,Z2189⟩,Z3355,(R Z4462 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4606 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1106,(R Z5176 u84 84),Z1106,Z1106⟩,⟨Z2239,(R Z6883 u116 116),Z2239,Z2239⟩,Z3424⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R (R (R Z4771 u12 12) u22 22) u32 32) u76 76),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5433 u32 32) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2503 u128 128),(R Z7496 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3710⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4886 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1756,(R Z5762 u109 109),Z1756,Z1756⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7738 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R (R Z3976 u12 12) u14 14) u76 76)⟩,⟨⟨Z800,(R (R Z5029 u14 14) u109 109),Z800,Z800⟩,⟨(R u71 Z2016 71),(R Z6062 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4161 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4657 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5218 u22 22) u91 91) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2279 100),(R Z7000 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3503⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u63 Z1572 63),(R Z5599 u32 32),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 Z2547 121),(R Z7555 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3760⟩,⟨⟨(R u93 Z628 93),(R (R Z4911 u14 14) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u100 Z1859 100),Z5786,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2836 63),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4009 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5052 u14 14) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2086 57),(R Z6566 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4225 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4712 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),(R Z5266 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2396 u109 109),Z7224,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3574⟩,⟨⟨(R u7 Z340 7),(R (R Z4849 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1666 1),(R (R Z5634 u32 32) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2614,(R (R Z7592 u28 28) u104 104),Z2614,Z2614⟩,Z3805⟩,⟨⟨(R Z703 u94 94),(R (R Z4931 u14 14) u22 22),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1924,(R Z5818 u109 109),Z1924,Z1924⟩,⟨Z2888,(R (R Z7846 u104 104) u116 116),Z2888,Z2888⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩,⟨⟨Z917,(R (R Z5095 u84 84) u91 91),Z917,Z917⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6801 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3317,(R (R Z4355 u91 91) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R (R Z4747 u12 12) u14 14) u76 76) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1231 u84 84),(R (R (R Z5288 u22 22) u109 109) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2452 u127 127),(R Z7409 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3651⟩,⟨⟨(R u65 Z415 65),(R (R Z4866 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1734 u36 36),Z5732,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2667,(R Z7651 u28 28),Z2667,Z2667⟩,Z3859⟩,⟨⟨(R u71 Z740 71),(R Z5003 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1972 u104 104),(R Z5843 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4100 u14 14)⟩,⟨⟨Z980,(R Z5148 u84 84),Z980,Z980⟩,⟨Z2198,Z6832,Z2198,Z2198⟩,Z3373,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4627 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R (R Z5183 u84 84) u117 117),Z1114,Z1114⟩,⟨Z2243,Z6960,Z2243,Z2243⟩,Z3441⟩,⟨⟨Z294,(R (R (R (R Z4776 u12 12) u22 22) u76 76) u109 109),Z294,Z294⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5468 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2507,Z7500,Z2507,Z2507⟩,Z3716⟩,⟨⟨Z493,(R (R Z4891 u12 12) u76 76),Z493,Z493⟩,⟨(R Z1787 u36 36),Z5768,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2813 126),(R (R Z7743 u28 28) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z807 u76 76),(R (R Z5033 u14 14) u109 109),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2022 71),(R Z6310 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4183 u84 84)⟩⟩,⟨⟨⟨Z35,Z4667,Z35,Z35⟩,⟨(R u7 Z1145 7),(R (R Z5237 u22 22) u32 32),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2291 u76 76),(R Z7036 u116 116),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3517⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5611 u32 32),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7566 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3776⟩,⟨⟨Z680,(R (R Z4915 u14 14) u84 84),Z680,Z680⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5793 u109 109),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2848,(R (R Z7766 u28 28) u116 116),Z2848,Z2848⟩,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨Z859,(R (R Z5062 u22 22) u84 84),Z859,Z859⟩,⟨(R u57 Z2095 57),(R Z6729 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3118 u116 116) u128 128),(R (R Z4239 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4724,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5271 u22 22),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2405,(R Z7253 u28 28),Z2405,Z2405⟩,Z3613⟩,⟨⟨(R u7 Z344 7),(R (R Z4853 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1694 65),(R Z5644 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z7596 u28 28),Z2632,Z2632⟩,Z3823⟩,⟨⟨(R u7 Z710 7),(R (R Z4935 u14 14) u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1937,(R (R Z5824 u109 109) u117 117),Z1937,Z1937⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7852 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4039 u12 12) u76 76)⟩,⟨⟨Z938,(R (R (R Z5119 u32 32) u84 84) u109 109),Z938,Z938⟩,⟨Z2175,Z6805,Z2175,Z2175⟩,Z3326,(R Z4431 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4753 u12 12) u76 76) u84 84) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5293 u22 22),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2461,(R Z7442 u116 116),Z2461,Z2461⟩,Z3671⟩,⟨⟨(R u65 Z424 65),(R (R Z4871 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1740 100),(R Z5739 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2673,(R Z7693 u28 28),Z2673,Z2673⟩,Z3863⟩,⟨⟨(R u71 Z748 71),(R (R Z5008 u14 14) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1976 u104 104),(R Z5848 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2953 121),(R Z4112 u14 14)⟩,⟨⟨Z989,(R Z5152 u84 84),Z989,Z989⟩,⟨Z2212,Z6838,Z2212,Z2212⟩,Z3380,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4639 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1123 u94 94),(R (R Z5188 u84 84) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6976,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3449⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z4780 u12 12) u22 22) u76 76) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1490 93),(R Z5479 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u57 Z2516 57),Z7518,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3733⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4896 u12 12) u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u100 Z1796 100),Z5774,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2821 u117 117),(R Z7751 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨Z811,(R (R Z5038 u14 14) u117 117),Z811,Z811⟩,⟨Z2044,(R Z6534 u28 28),Z2044,Z2044⟩,(R u57 Z3033 57),(R Z4214 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4683,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1161 71),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7133 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4829 u12 12) u32 32) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1649,(R Z5615 u32 32),Z1649,Z1649⟩,⟨(R (R Z2586 u54 54) u58 58),Z7584,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3784⟩,⟨⟨Z687,(R (R Z4919 u14 14) u84 84),Z687,Z687⟩,⟨Z1893,(R Z5798 u117 117),Z1893,Z1893⟩,⟨(R (R Z2873 u117 117) u127 127),Z7827,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4021 u12 12) u76 76)⟩,⟨⟨(R u26 Z879 26),(R (R Z5066 u22 22) u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u121 Z2123 121),Z6761,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3204 126),(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4738 u12 12) u14 14) u32 32) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1212,(R Z5275 u22 22),Z1212,Z1212⟩,⟨(R u63 Z2413 63),Z7258,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3635⟩,⟨⟨(R u71 Z365 71),(R (R Z4857 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1701 65),Z5712,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z7623 u104 104),Z2651,Z2651⟩,Z3829⟩,⟨⟨(R u7 Z719 7),(R (R Z4963 u14 14) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5829 u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5124 u32 32) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2185,Z6811,Z2185,Z2185⟩,Z3341,(R Z4447 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5301 u22 22),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7481 u104 104) u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3677⟩,⟨⟨Z440,(R (R (R Z4876 u12 12) u76 76) u109 109),Z440,Z440⟩,⟨Z1746,(R Z5748 u117 117),Z1746,Z1746⟩,⟨Z2681,Z7719,Z2681,Z2681⟩,Z3880⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R Z5016 u14 14),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨(R u7 Z1986 7),(R Z5857 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2961 121),(R (R Z4123 u22 22) u84 84)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R Z5158 u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2226,(R Z6847 u28 28),Z2226,Z2226⟩,Z3386,Z4566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4582,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1072 u117 117),(R Z5172 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2236,(R (R Z6876 u104 104) u116 116),Z2236,Z2236⟩,Z3417⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1363 u28 28),(R (R Z5308 u22 22) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2487,Z7490,Z2487,Z2487⟩,Z3696⟩,⟨⟨Z484,(R (R Z4883 u12 12) u76 76),Z484,Z484⟩,⟨(R u100 Z1753 100),Z5758,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2735,(R Z7732 u116 116),Z2735,Z2735⟩,Z3885⟩,⟨⟨Z788,(R (R Z5025 u14 14) u117 117),Z788,Z788⟩,⟨(R u7 Z1995 7),Z5866,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4149 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R (R Z5213 u22 22) u91 91),Z1129,Z1129⟩,⟨(R u100 Z2273 100),(R Z6997 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3475⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5495 u91 91) u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2535 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4906 u14 14) u84 84) u91 91),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u100 Z1846 100),Z5780,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2830 63),(R Z7756 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R (R Z3999 u12 12) u32 32) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5048 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2055 u36 36),(R Z6554 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z3069 u91 91) u127 127),(R (R Z4222 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4704,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),(R Z5261 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2391 126),Z7204,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3569⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4834 u12 12) u32 32) u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5629 u32 32) u109 109),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2611,(R Z7589 u28 28),Z2611,Z2611⟩,Z3799⟩,⟨⟨(R Z699 u94 94),(R (R Z4928 u14 14) u22 22),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5811 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2878,(R Z7842 u116 116),Z2878,Z2878⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5071 u22 22) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2151,Z6795,Z2151,Z2151⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4338 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4744 u12 12) u14 14) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1228,(R (R Z5285 u22 22) u109 109),Z1228,Z1228⟩,⟨(R Z2449 u109 109),(R Z7322 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3645⟩,⟨⟨(R u1 Z389 1),(R (R Z4863 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1729,(R Z5726 u109 109),Z1729,Z1729⟩,⟨(R Z2663 u116 116),Z7631,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3840⟩,⟨⟨(R u71 Z733 71),(R (R Z4986 u14 14) u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1968,(R Z5839 u117 117),Z1968,Z1968⟩,(R u57 Z2945 57),(R (R Z4063 u14 14) u91 91)⟩,⟨⟨Z974,(R (R Z5144 u84 84) u117 117),Z974,Z974⟩,⟨Z2191,(R Z6816 u116 116),Z2191,Z2191⟩,Z3357,(R Z4464 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4610,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R Z5178 u84 84),Z1108,Z1108⟩,⟨Z2240,(R Z6907 u28 28),Z2240,Z2240⟩,Z3425⟩,⟨⟨Z288,(R (R (R Z4773 u12 12) u22 22) u76 76),Z288,Z288⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5460 u91 91) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7497,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3712⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4887 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1758,(R Z5763 u109 109),Z1758,Z1758⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7739 u28 28) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z3977 u12 12) u76 76) u84 84)⟩,⟨⟨Z804,(R (R Z5030 u14 14) u109 109),Z804,Z804⟩,⟨(R u71 Z2018 71),(R Z6130 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57),(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4659 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),(R (R Z5219 u22 22) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2280,Z7024,Z2280,Z2280⟩,Z3505⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5600 u32 32) u109 109),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u121 Z2548 121),(R (R Z7559 u104 104) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩,⟨⟨(R u93 Z631 93),(R (R Z4912 u14 14) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5790 u109 109),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u63 Z2839 63),(R (R Z7762 u28 28) u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5054 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2089 57),Z6706,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4715 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,(R Z5268 u22 22),Z1182,Z1182⟩,⟨Z2401,Z7241,Z2401,Z2401⟩,Z3575⟩,⟨⟨(R u7 Z341 7),(R (R Z4850 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1672 1),(R Z5636 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,(R Z7593 u28 28),Z2619,Z2619⟩,Z3806⟩,⟨⟨(R Z704 u94 94),(R (R Z4932 u14 14) u22 22),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1925,(R (R Z5819 u109 109) u117 117),Z1925,Z1925⟩,⟨Z2897,(R Z7847 u104 104),Z2897,Z2897⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨Z919,(R (R Z5116 u32 32) u84 84),Z919,Z919⟩,⟨(R (R Z2162 u46 46) u58 58),Z6802,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3319,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4748 u12 12) u14 14) u76 76),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1233 u84 84),(R (R Z5289 u22 22) u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7413 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3661⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1735 u36 36),Z5733,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2668,(R Z7676 u116 116),Z2668,Z2668⟩,Z3860⟩,⟨⟨(R u71 Z742 71),(R Z5005 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1973 u104 104),Z5844,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2949 121),(R Z4104 u14 14)⟩,⟨⟨Z982,(R (R Z5149 u84 84) u109 109),Z982,Z982⟩,⟨Z2204,Z6835,Z2204,Z2204⟩,Z3375,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4628 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,(R Z5184 u84 84),Z1115,Z1115⟩,⟨Z2245,(R Z6961 u28 28),Z2245,Z2245⟩,Z3443⟩,⟨⟨Z295,(R (R (R Z4777 u12 12) u22 22) u76 76),Z295,Z295⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5469 u91 91) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z7506,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3725⟩,⟨⟨(R Z514 u12 12),(R (R Z4892 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1788 u36 36),(R Z5770 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2815 126),(R Z7745 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z3982 u12 12) u22 22) u76 76)⟩,⟨⟨Z808,(R (R Z5034 u14 14) u109 109),Z808,Z808⟩,⟨(R u71 Z2023 71),(R Z6362 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5239 u22 22) u32 32) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,(R Z7093 u116 116),Z2310,Z2310⟩,Z3519⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1637,(R Z5612 u32 32),Z1637,Z1637⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7568 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3778⟩,⟨⟨Z682,(R (R Z4916 u14 14) u84 84),Z682,Z682⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5794 u109 109),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2857,(R (R Z7768 u28 28) u116 116),Z2857,Z2857⟩,(R (R Z4015 u12 12) u76 76)⟩,⟨⟨Z864,(R (R Z5063 u22 22) u84 84),Z864,Z864⟩,⟨(R u121 Z2112 121),Z6750,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3119 u116 116) u128 128),(R Z4243 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z4733 u12 12) u14 14) u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1205 u22 22),(R Z5272 u22 22),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u63 Z2407 63),(R Z7254 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3620⟩,⟨⟨(R u71 Z361 71),(R (R Z4854 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1695 65),(R (R Z5648 u32 32) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z7615,Z2634,Z2634⟩,Z3824⟩,⟨⟨(R u7 Z713 7),(R (R Z4955 u14 14) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5825 u109 109),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4040 u12 12) u76 76)⟩,⟨⟨Z942,(R (R Z5120 u32 32) u84 84),Z942,Z942⟩,⟨Z2177,Z6806,Z2177,Z2177⟩,Z3327,(R Z4434 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z4755 u12 12) u32 32) u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5294 u22 22) u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2463,Z7443,Z2463,Z2463⟩,Z3672⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u100 Z1741 100),Z5740,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2675,(R (R Z7695 u28 28) u116 116),Z2675,Z2675⟩,Z3866⟩,⟨⟨(R u71 Z749 71),(R Z5012 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1977,Z5850,Z1977,Z1977⟩,(R u121 Z2955 121),(R Z4115 u14 14)⟩,⟨⟨(R Z992 u28 28),(R (R Z5153 u84 84) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2220,(R (R Z6843 u28 28) u104 104),Z2220,Z2220⟩,Z3382,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4640 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1124 u94 94),(R Z5190 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6990 u116 116),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3469⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4781 u12 12) u22 22) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5485 u91 91) u109 109),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z7520 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4898 u12 12) u76 76) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u100 Z1797 100),(R Z5775 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2825,(R (R Z7752 u28 28) u116 116),Z2825,Z2825⟩,(R (R (R Z3991 u12 12) u76 76) u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z5039 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2046,(R Z6538 u28 28),Z2046,Z2046⟩,(R u57 Z3034 57),(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4687,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1163 71),(R (R Z5244 u22 22) u32 32),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7135 u28 28) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4830 u12 12) u32 32) u76 76) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1653 u94 94),(R (R Z5621 u32 32) u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2605,Z7585,Z2605,Z2605⟩,Z3786⟩,⟨⟨Z689,(R (R (R Z4922 u14 14) u22 22) u91 91),Z689,Z689⟩,⟨Z1894,Z5799,Z1894,Z1894⟩,⟨(R Z2874 u117 117),(R Z7830 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R Z887 u22 22),(R (R Z5067 u22 22) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u121 Z2125 121),Z6779,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3205 126),(R (R Z4318 u32 32) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4740 u12 12) u14 14) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1217,(R (R Z5277 u22 22) u109 109),Z1217,Z1217⟩,⟨(R u63 Z2415 63),(R (R Z7285 u104 104) u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3637⟩,⟨⟨(R u71 Z366 71),(R (R Z4859 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1703 65),(R Z5713 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z7624 u104 104),Z2656,Z2656⟩,Z3830⟩,⟨⟨(R u7 Z720 7),(R (R Z4981 u14 14) u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1955,(R (R Z5832 u109 109) u117 117),Z1955,Z1955⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z4049 u14 14) u84 84)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5125 u32 32) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2186,Z6812,Z2186,Z2186⟩,Z3351,(R Z4448 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5303 u22 22) u117 117),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7482 u104 104),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3689⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u100 Z1749 100),(R Z5753 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2684,(R Z7723 u104 104),Z2684,Z2684⟩,Z3881⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z5017 u14 14) u117 117),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u7 Z1987 7),(R Z5858 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2962 121),(R (R Z4138 u32 32) u84 84)⟩,⟨⟨(R Z1049 u29 29),(R (R Z5165 u84 84) u109 109),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2228,Z6866,Z2228,Z2228⟩,Z3388,Z4567⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4584,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,(R (R Z5174 u84 84) u117 117),Z1103,Z1103⟩,⟨Z2237,Z6878,Z2237,Z2237⟩,Z3420⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4765 u12 12) u76 76) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1364 u28 28),(R Z5310 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2493,(R Z7491 u28 28),Z2493,Z2493⟩,Z3707⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4884 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u100 Z1754 100),Z5759,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7734 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R (R Z3974 u12 12) u14 14) u76 76)⟩,⟨⟨Z798,(R Z5026 u14 14),Z798,Z798⟩,⟨(R u7 Z1996 7),(R Z5869 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4653,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5214 u22 22) u91 91) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2274,(R Z6998 u28 28),Z2274,Z2274⟩,Z3495⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4804 u12 12) u76 76) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1553,(R (R Z5503 u91 91) u117 117),Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z7544 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3758⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4908 u14 14) u32 32) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u100 Z1848 100),Z5781,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2832,(R (R Z7757 u28 28) u116 116),Z2832,Z2832⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5049 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2056 u36 36),(R Z6558 u28 28),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3071,(R (R Z4223 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4709 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1172 71),(R (R Z5264 u22 22) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2393 126),Z7216,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3570⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4835 u12 12) u32 32) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1659,(R (R Z5630 u32 32) u109 109),Z1659,Z1659⟩,⟨(R Z2612 u116 116),(R Z7590 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3801⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4929 u14 14) u22 22) u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5812 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2884,(R (R Z7844 u104 104) u116 116),Z2884,Z2884⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5092 u84 84) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6796 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4745 u12 12) u14 14) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5286 u22 22) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7358 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3647⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1730,(R Z5727 u109 109),Z1730,Z1730⟩,⟨(R Z2664 u116 116),(R Z7632 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3854⟩,⟨⟨(R u71 Z736 71),(R (R Z4988 u14 14) u32 32),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1969,Z5840,Z1969,Z1969⟩,(R u57 Z2946 57),(R (R Z4072 u14 14) u32 32)⟩,⟨⟨Z976,(R Z5145 u84 84),Z976,Z976⟩,⟨Z2194,Z6817,Z2194,Z2194⟩,Z3359,(R Z4524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4623 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1109,(R Z5180 u84 84),Z1109,Z1109⟩,⟨Z2241,Z6947,Z2241,Z2241⟩,Z3427⟩,⟨⟨Z289,(R (R (R Z4774 u12 12) u22 22) u76 76),Z289,Z289⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5461 u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7498,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3713⟩,⟨⟨(R Z491 u90 90),(R (R Z4889 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1763,(R Z5765 u109 109),Z1763,Z1763⟩,⟨(R u126 Z2809 126),(R Z7740 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z805 u76 76),(R (R Z5031 u14 14) u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2019 71),(R Z6194 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3021 57),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4663,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),(R (R Z5220 u22 22) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2282 100),(R Z7025 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3509⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1581 93),(R Z5606 u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2560,(R Z7562 u116 116),Z2560,Z2560⟩,Z3763⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4913 u14 14) u84 84) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5791 u109 109),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u63 Z2842 63),(R Z7763 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5058 u22 22) u84 84) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2091 57),Z6718,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4231 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4716 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1189,(R (R Z5269 u22 22) u109 109),Z1189,Z1189⟩,⟨Z2402,Z7245,Z2402,Z2402⟩,Z3610⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1689 65),(R Z5638 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,(R Z7594 u28 28),Z2620,Z2620⟩,Z3808⟩,⟨⟨Z705,(R (R (R Z4933 u14 14) u22 22) u117 117),Z705,Z705⟩,⟨Z1928,(R Z5820 u109 109),Z1928,Z1928⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7849 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4037 u12 12) u76 76)⟩,⟨⟨Z922,(R (R Z5117 u32 32) u84 84),Z922,Z922⟩,⟨Z2164,Z6803,Z2164,Z2164⟩,Z3321,(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z4749 u12 12) u14 14) u76 76),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1234 u84 84),(R (R Z5290 u22 22) u109 109),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2454,(R Z7421 u116 116),Z2454,Z2454⟩,Z3663⟩,⟨⟨(R u65 Z421 65),(R (R Z4869 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1738 u36 36),(R Z5734 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2670,(R Z7685 u116 116),Z2670,Z2670⟩,Z3861⟩,⟨⟨(R u71 Z745 71),(R Z5006 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1974 u104 104),Z5845,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z2951 121),(R (R Z4107 u14 14) u117 117)⟩,⟨⟨Z983,(R Z5150 u84 84),Z983,Z983⟩,⟨Z2207,Z6836,Z2207,Z2207⟩,Z3376,(R Z4537 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4632 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R Z5185 u84 84),Z1118,Z1118⟩,⟨Z2248,Z6968,Z2248,Z2248⟩,Z3445⟩,⟨⟨Z296,(R (R (R Z4778 u12 12) u22 22) u76 76),Z296,Z296⟩,⟨(R u93 Z1485 93),(R Z5470 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2512 57),(R Z7512 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3727⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1790 u36 36),Z5771,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2816 126),(R (R Z7746 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z3984 u12 12) u22 22) u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z5036 u14 14),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2033,(R Z6410 u28 28),Z2033,Z2033⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4203 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4679 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1149 7),(R (R Z5241 u22 22) u32 32),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7097 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3524⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4827 u12 12) u32 32) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1638,(R (R Z5613 u32 32) u117 117),Z1638,Z1638⟩,⟨(R Z2584 u58 58),(R Z7578 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3780⟩,⟨⟨Z683,(R (R (R Z4917 u14 14) u84 84) u117 117),Z683,Z683⟩,⟨Z1871,Z5796,Z1871,Z1871⟩,⟨Z2858,(R Z7817 u116 116),Z2858,Z2858⟩,(R (R (R Z4018 u12 12) u76 76) u109 109)⟩,⟨⟨(R u26 Z866 26),(R (R Z5064 u22 22) u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u121 Z2117 121),Z6751,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3120 u128 128),(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4734 u12 12) u14 14) u22 22) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1207 u32 32),(R (R Z5273 u22 22) u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u63 Z2409 63),(R (R Z7255 u28 28) u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3632⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1698 65),(R Z5650 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z7619,Z2635,Z2635⟩,Z3826⟩,⟨⟨(R u7 Z714 7),(R (R Z4961 u14 14) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5826 u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5121 u32 32) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2180,Z6807,Z2180,Z2180⟩,Z3335,(R (R Z4439 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5295 u22 22),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2472,(R (R Z7451 u28 28) u116 116),Z2472,Z2472⟩,Z3674⟩,⟨⟨(R u65 Z431 65),(R (R Z4873 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1743,Z5741,Z1743,Z1743⟩,⟨Z2677,(R Z7696 u28 28),Z2677,Z2677⟩,Z3868⟩,⟨⟨(R u71 Z751 71),(R (R Z5013 u14 14) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1981 7),Z5854,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2956 121),(R Z4116 u14 14)⟩,⟨⟨(R Z994 u28 28),(R Z5154 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2222,(R Z6844 u28 28),Z2222,Z2222⟩,Z3384,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4643 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5209 u22 22) u32 32) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2269,(R Z6993 u28 28),Z2269,Z2269⟩,Z3470⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4782 u12 12) u22 22) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5489 u91 91),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u57 Z2521 57),Z7521,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3737⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u100 Z1799 100),Z5776,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2826,(R Z7753 u28 28),Z2826,Z2826⟩,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨(R u1 Z817 1),(R Z5040 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2050,(R Z6542 u28 28),Z2050,Z2050⟩,(R u121 Z3046 121),(R Z4216 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4693 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1165 71),(R (R Z5245 u22 22) u32 32),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2386 126),Z7160,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3563⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4831 u12 12) u32 32) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5622 u32 32),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2607 u116 116),(R Z7586 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3787⟩,⟨⟨Z691,(R (R (R Z4924 u14 14) u22 22) u32 32),Z691,Z691⟩,⟨Z1898,Z5800,Z1898,Z1898⟩,⟨(R (R Z2875 u117 117) u127 127),Z7831,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z897,(R (R Z5068 u22 22) u84 84),Z897,Z897⟩,⟨Z2136,Z6780,Z2136,Z2136⟩,(R u126 Z3207 126),(R Z4325 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4741 u12 12) u14 14) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1222,(R Z5278 u22 22),Z1222,Z1222⟩,⟨Z2432,Z7287,Z2432,Z2432⟩,Z3641⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1704 65),Z5714,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),(R (R Z7625 u104 104) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3833⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4983 u14 14) u32 32) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1957,(R (R Z5833 u109 109) u117 117),Z1957,Z1957⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z4052 u14 14) u84 84)⟩,⟨⟨(R Z969 u91 91),(R Z5138 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2187,(R Z6813 u104 104),Z2187,Z2187⟩,Z3352,(R Z4450 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5304 u22 22),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R Z2479 u64 64),(R Z7484 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3690⟩,⟨⟨(R u26 Z460 26),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u100 Z1750 100),Z5754,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2687 u36 36),Z7727,(R Z2687 u36 36),(R Z2687 u36 36)⟩,Z3882⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5018 u14 14),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u7 Z1990 7),Z5860,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2963 121),(R (R Z4140 u32 32) u84 84)⟩,⟨⟨(R u93 Z1051 93),(R (R Z5167 u84 84) u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2232,Z6868,Z2232,Z2232⟩,Z3412,Z4568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24553 ok24553)
