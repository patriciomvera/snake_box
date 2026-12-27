import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s33914 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 1008900880973791272) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464460) (lf 13422592072) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657386792662171696) (lf 6124985639985762959368) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 614411) (lf 737287) (lf 614411) (lf 614411)) (node (lf 132503030849709) (lf 100067101294636) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856315822162) (lf 1080980466318524500) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 761917) (lf 6493920523659648335884) (lf 761917) (lf 761917))) (node (node (lf 1220629) (lf 963882476215304216) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 8265042165009354391606) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 138000118751274) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 7969786155846221561878) (lf 3440925) (lf 3440925))) (node (node (lf 14832345243) (lf 819740897981153308) (lf 14832345243) (lf 14832345243)) (node (lf 954875284611965060) (lf 136347495645242) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15504007335) (lf 1130525562596212762) (lf 15504007335) (lf 15504007335)) (node (lf 3342673) (lf 909831590682116158) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335429) (lf 85771235835932) (lf 1335429) (lf 1335429)) (node (lf 33538393350187) (lf 105559156588584) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843434569) (lf 9150548943038434689100) (lf 62127843434569) (lf 62127843434569)) (node (lf 111830139851395718072385586) (lf 7010456377123196321800) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7526974222789667537028) (lf 16644137080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 109962706092076) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 1117010363385938006) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 7969741114352389636108) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 14227767320) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 117659958689846) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 1130525561388253192) (lf 14832738461) (lf 14832738461)) (node (lf 3260715) (lf 8781623039076013375510) (lf 3260715) (lf 3260715))) (node (node (lf 1826975) (lf 7896071240443822080028) (lf 1826975) (lf 1826975)) (node (lf 48933703852041) (lf 8265060184905422045248) (lf 48933703852041) (lf 48933703852041)) (node (lf 16644882632) (lf 1130514568553513002) (lf 16644882632) (lf 16644882632)) (node (lf 3473755) (lf 1071978769453793374) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 1035927979182309430) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 13690830888) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 9150621000632472748108) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 828759097586614280) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695883) (lf 327704) (lf 1695883) (lf 1695883)) (node (lf 101717107957911) (lf 963864884968865836) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287234073) (lf 868442) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 8781325800401094754324) (lf 3293449) (lf 3293449))) (node (node (lf 117659959222418) (lf 123152416636952) (lf 117659959222418) (lf 117659959222418)) (node (lf 5033730115) (lf 12214681654) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 1130485979774369812) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3506491) (lf 101166210482214) (lf 3506491) (lf 3506491))) (node (node (lf 123158188507292) (lf 8265096193911231774748) (lf 123158188507292) (lf 123158188507292)) (node (lf 50032947060803) (lf 12885721152) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742797) (lf 138002266783818) (lf 7315742797) (lf 7315742797)) (lf 3506533))) (node (node (node (lf 40133852274697) (lf 112157300195335) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819226791) (lf 1117015860944044072) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 14227816532) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307144792) (lf 8191210127429340741640) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 11879456905) (lf 6711361560) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 126455380754476) (lf 16711622839) (lf 16711622839)) (node (lf 1008925627905638600) (lf 15435874404) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3277077) (lf 909808493958610964) (lf 3277077) (lf 3277077))) (node (node (lf 85232590831888008332066826) (lf 16643981336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 112156226453562) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 1130514567211335702) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 7453340383171314171946) (lf 3227973) (lf 3227973))) (node (node (lf 15235113123) (lf 1008892085552283676) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 9150539933640156676168) (lf 44535388921869) (lf 44535388921869)) (node (lf 110620845065368920025317422) (lf 1130522267282505802) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3457393)))) (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 100059450884136) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 9150666034429723279432) (lf 5436465227) (lf 5436465227)) (node (lf 17248952559) (lf 7231790284410349322248) (lf 17248952559) (lf 17248952559))) (node (node (lf 1663115) (lf 15033171979) (lf 1663115) (lf 1663115)) (node (lf 132504104607889) (lf 94565114003500) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748119) (lf 136353669906516) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056413) (lf 7453151215494289850380) (lf 2056413) (lf 2056413))) (node (node (lf 10182728842672787832836) (lf 1035940071326973976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576148527) (lf 8265060179407863906358) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241869853) (lf 1130484879457419272) (lf 6241869853) (lf 6241869853)) (node (lf 3211559) (lf 101165136740374) (lf 3211559) (lf 3211559))) (node (node (lf 14832345229) (lf 7896026204447548293148) (lf 14832345229) (lf 14832345229)) (node (lf 15503909065) (lf 15033172026) (lf 15503909065) (lf 15503909065)) (node (lf 1892519) (lf 138001058676774) (lf 1892519) (lf 1892519)) (node (lf 3490133) (lf 1071961177267748926) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 10470121500) (lf 1597579) (lf 1597579)) (node (lf 11068532865974057410602) (lf 918844280247222312) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 62128917192781) (lf 1117004865827717196) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 6494001586253917896712) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 1008892084880637976) (lf 253969) (lf 253969)) (node (lf 1466517) (lf 8855355984270085161004) (lf 1466517) (lf 1466517)) (node (lf 66526963769431) (lf 9150666042126304673878) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 7969786150348663422988) (lf 3252619) (lf 3252619))) (node (node (lf 47832447000599) (lf 1035945568885194776) (lf 47832447000599) (lf 47832447000599)) (node (lf 175926223028272) (lf 8486511180285328752694) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034767) (lf 1130484879725854732) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457325) (lf 7453250302382673575962) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 864776897476165660) (lf 12819095703) (lf 12819095703)) (node (lf 12101460473106039078920) (lf 954868680830386240) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 61030211084331) (lf 1130534359763107882) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342687) (lf 909834882237677636) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000375941) (lf 112159514787898) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 1080980466318344232) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 13691076684) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 7969786148149640167432) (lf 7986667575) (lf 7986667575))) (node (node (lf 927837191354318986) (lf 1008900880973791256) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 101717107859607) (lf 94565114265644) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297584074776) (lf 123152416669792) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244301) (lf 828755799856988180) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346069) (lf 126450683117592) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161584323) (lf 105559827677242) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517712) (lf 1130500273425743892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 7969849215037097885734) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 116558702215196) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 131954281152576) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584194605) (lf 138003206307928) (lf 7584194605) (lf 7584194605)) (lf 3457383))) (node (node (node (lf 79791760533807327459983364) (lf 13691347020) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 819240) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 8855446078252865290324) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249018041) (lf 7969876220142187741192) (lf 17249018041) (lf 17249018041))) (node (node (lf 1812111379) (lf 1035933474257109016) (lf 1812111379) (lf 1812111379)) (node (lf 34638710399003) (lf 131952938975276) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454554312) (lf 1117024657037197412) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227927) (lf 8191327227616722354196) (lf 3227927) (lf 3227927))) (node (node (lf 711654513434574986) (lf 85767947091996) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 112713432342723) (lf 963886874261880890) (lf 112713432342723) (lf 112713432342723)) (node (lf 126459072495778) (lf 1130534358420930582) (lf 126459072495778) (lf 126459072495778)) (node (lf 3457353) (lf 882806693846089776) (lf 3457353) (lf 3457353))) (node (node (lf 1368103) (lf 85769021325340) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 963880278534307912) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058063) (lf 138003608223824) (lf 132507192058063) (lf 132507192058063)) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 100064886702104) (lf 286731) (lf 286731)) (node (lf 90068884532267570048622602) (lf 12214255656) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 8265096220299510841420) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731837104) (lf 6493929528659879837704) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 80999653353768227677749252) (lf 819211) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8855301943827497320592) (lf 8265006130714777223212) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804250415255) (lf 1117010363385856086) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754267504860) (lf 8781316788803793485836) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10537312403) (lf 13690830872) (lf 10537312403) (lf 10537312403)) (node (lf 106115691372719) (lf 954863182601158710) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241820749) (lf 1130496974085505032) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 7969849206241004863510) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 100066027552796) (lf 4228112411) (lf 4228112411)) (node (lf 126457663258818) (lf 15435874362) (lf 126457663258818) (lf 126457663258818)) (node (lf 16040911015) (lf 137999850012710) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 111063023091786) (lf 3490135) (lf 3490135)))) (node (node (node (lf 873787397950750852) (lf 100059450884103) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 130304007577771) (lf 954875276826345512) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901350691461298487312) (lf 9150593979034708475980) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 7453232278088559411208) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 3892641816) (lf 647199) (lf 647199)) (node (lf 34638307680295) (lf 954857685043019820) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882073) (lf 1117015860944044122) (lf 66526426882073) (lf 66526426882073)) (node (lf 3449251) (lf 972878683977744396) (lf 3449251) (lf 3449251))) (node (node (lf 84023517438318590189256710) (lf 14362001432) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 141300197744825) (lf 123157516910646) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913153249393488019486) (lf 792710508485935116) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244337) (lf 999900282681540634) (lf 3244337) (lf 3244337))) (node (node (lf 15100797085) (lf 900805693421453340) (lf 15100797085) (lf 15100797085)) (node (lf 1777865) (lf 8265105220901695832128) (lf 1777865) (lf 1777865)) (node (lf 61030076604459) (lf 1130507971886301232) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473761) (lf 8781623064364780814404) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221666949) (lf 136348770959418) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 14362001448) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 8265105231896812109908) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 909828288926007304) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 11543085080) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 9150593961442522431532) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 8855473106447699329120) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211535) (lf 855785094202769428) (lf 3211535) (lf 3211535))) (node (node (lf 10330573011789929414664) (lf 1080990361923141656) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1859779) (lf 918844280247222330) (lf 1859779) (lf 1859779)) (node (lf 15101321437) (lf 137998642053140) (lf 15101321437) (lf 15101321437)) (node (lf 3408193) (lf 972868784883367974) (lf 3408193) (lf 3408193))) (node (node (lf 1368227) (lf 9150548916650155622428) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 8855355999663247949896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177933) (lf 1130514569895690302) (lf 16175177933) (lf 16175177933)) (lf 3457387))) (node (node (node (lf 109960827576452) (lf 14228217940) (lf 109960827576452) (lf 109960827576452)) (node (lf 62126769446957) (lf 1117024657037197352) (lf 62126769446957) (lf 62126769446957)) (node (lf 990910679573217428) (lf 116555346903124) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056315) (lf 7969903241739952013320) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 954873077803057176) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 100061598400566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909905995) (lf 131956831289446) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490073) (lf 7010456384819777716246) (lf 3490073) (lf 3490073))) (node (node (lf 86871821664394) (lf 774704901707366428) (lf 86871821664394) (lf 86871821664394)) (node (lf 112713432342661) (lf 1080980466318344250) (lf 112713432342661) (lf 112713432342661)) (node (lf 1603345246266892356) (lf 1130500273828397082) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3293515) (lf 1071957878195994672) (lf 3293515) (lf 3293515))) (node (node (lf 88859811120685952419553286) (lf 126454307012636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713566560397) (lf 109958277054536) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317645164718) (lf 1130534363252768862) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 9328951320) (lf 548899) (lf 548899)) (node (lf 95669055742090) (lf 7114014760) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714443) (lf 8855392030659290234956) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 7453160220494521352200) (lf 1007715) (lf 1007715))) (node (node (lf 112710479093893) (lf 868363) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959873587) (lf 105564659515436) (lf 3959873587) (lf 3959873587)) (node (lf 14967038103) (lf 9150593984532266614870) (lf 14967038103) (lf 14967038103)) (node (lf 17248952545) (lf 675616915288408076) (lf 17248952545) (lf 17248952545))) (node (node (lf 117108525670533) (lf 1035944469373550616) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935550622) (lf 116560447045686) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305037) (lf 1130511267736879112) (lf 15101305037) (lf 15101305037)) (node (lf 3522857) (lf 7969876227838769135638) (lf 3522857) (lf 3522857))) (node (node (lf 6375858207) (lf 85768618328092) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 16643981370) (lf 1646665) (lf 1646665)) (node (lf 16711999689) (lf 1130500274902138922) (lf 16711999689) (lf 16711999689)) (node (lf 3342681) (lf 122058139484240) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630585349) (lf 954863185889493046) (lf 4630585349) (lf 4630585349)) (node (lf 15906218125) (lf 1035940071326973992) (lf 15906218125) (lf 15906218125)) (node (lf 5839167571) (lf 1080976068271964236) (lf 5839167571) (lf 5839167571)) (node (lf 991349) (lf 828755799051681800) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 117653515862040) (lf 1433745) (lf 1433745)) (node (lf 65425170161687) (lf 8855392013067104190508) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865737) (lf 819290) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 6493929535256949604372) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 136347495645208) (lf 118209782145171) (lf 118209782145171)) (node (lf 17248559289) (lf 12214632502) (lf 17248559289) (lf 17248559289)) (node (lf 123160269340878) (lf 1130514566540247052) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424567) (lf 828759099599880230) (lf 3424567) (lf 3424567))) (node (node (lf 15101075613) (lf 918820093004709916) (lf 15101075613) (lf 15101075613)) (node (lf 119310502109321) (lf 12885639232) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288167125515646877738) (lf 1130522265537675312) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375461))) (node (node (node (lf 319495) (lf 13422911560) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 737320) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632852) (lf 117661971955796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 1071957875511640072) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 1116992771199516696) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 1080958476085919788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 15033253984) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326223) (lf 855765298430066708) (lf 3326223) (lf 3326223))) (node (node (lf 50029725442067) (lf 136347495776280) (lf 50029725442067) (lf 50029725442067)) (node (lf 42336097181763) (lf 109957874253882) (lf 42336097181763) (lf 42336097181763)) (node (lf 17248821465) (lf 1130496975025029142) (lf 17248821465) (lf 17248821465)) (node (lf 3522881) (lf 909828291207708714) (lf 3522881) (lf 3522881))) (node (node (lf 11476983971) (lf 85769021243420) (lf 11476983971) (lf 11476983971)) (node (lf 113263389532298) (lf 8265096218100487585864) (lf 113263389532298) (lf 113263389532298)) (node (lf 1957999) (lf 1130534361105285182) (lf 1957999) (lf 1957999)) (lf 3342703))) (node (node (node (lf 1138699) (lf 117657073172566) (lf 1138699) (lf 1138699)) (node (lf 91882494582086001678942224) (lf 7084369473998944649260) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 1035944469642133588) (lf 1761367) (lf 1761367)) (node (lf 1007725) (lf 5534689831825006821388) (lf 1007725) (lf 1007725))) (node (node (lf 14161207443) (lf 109958276907032) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 12214288438) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357961290) (lf 136355548954736) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244315) (lf 828755799991205910) (lf 3244315) (lf 3244315))) (node (node (lf 33537051025421) (lf 774704904525938716) (lf 33537051025421) (lf 33537051025421)) (node (lf 7822338331541218279556) (lf 1117010363385823290) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400242012121219110) (lf 1130514567479771162) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490125) (lf 7969903263730184568880) (lf 3490125) (lf 3490125))) (node (node (lf 126455515504802) (lf 136349911810076) (lf 126455515504802) (lf 126455515504802)) (node (lf 130305886822541) (lf 123158724870216) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 7453115184498247565320) (lf 1974385) (lf 1974385)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 162730942472230) (lf 94565113888808) (lf 162730942472230) (lf 162730942472230)) (node (lf 8707854107422429315212) (lf 126457259802696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527724592) (lf 6493920521460625080328) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1155211) (lf 1138778) (lf 1155211) (lf 1155211)) (node (lf 132504104607919) (lf 864785690750566444) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151126) (lf 14227947604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020074998952721350716) (lf 828743704692031500) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 46730922074131) (lf 112156226453528) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738356244535) (lf 9150485880549023481910) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321755) (lf 138002266234954) (lf 6510321755) (lf 6510321755)) (node (lf 3490077) (lf 855785094336987158) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 7379517370382741323804) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430052547) (lf 737338) (lf 14430052547) (lf 14430052547)) (node (lf 1958119) (lf 1130534358689366042) (lf 1958119) (lf 1958119)) (node (lf 3391829) (lf 104465953325118) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597573) (lf 85771235917852) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 1008911876090232872) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 117661435084876) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056439) (lf 7231817306008113594376) (lf 2056439) (lf 2056439))) (node (node (lf 7527046280383705464964) (lf 819740897712504856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 7822338316140471222316) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 14362116182) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 828755799320117260) (lf 3195139) (lf 3195139))) (node (node (lf 47830433718291) (lf 117653784674328) (lf 47830433718291) (lf 47830433718291)) (node (lf 35738356260913) (lf 100062269751350) (lf 35738356260913) (lf 35738356260913)) (node (lf 1008927826794610844) (lf 1130534357481406472) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309867) (lf 828753601236353050) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 864776896402423836) (lf 10671579287) (lf 10671579287)) (node (lf 1477229061658452036) (lf 918839883811356736) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 136355549855944) (lf 138000118448170) (lf 136355549855944) (lf 136355549855944)) (node (lf 3162463) (lf 882809985938522174) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000343173) (lf 100064887128118) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 963886874261880872) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 126457528238156) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 7010555456314998652936) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 864785690750451736) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 9150548925446248644652) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769369) (lf 16107044954) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 828753600833699860) (lf 3326217) (lf 3326217))) (node (node (lf 117659959279767) (lf 1080987063388209176) (lf 117659959279767) (lf 117659959279767)) (node (lf 6644342851) (lf 131953610063926) (lf 6644342851) (lf 6644342851)) (node (lf 122609909481630) (lf 1130488178797658132) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522875) (lf 972878685722574886) (lf 3522875) (lf 3522875))) (node (node (lf 1008911880251736208) (lf 8486457122796149047324) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 58829979623499) (lf 126456722931776) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 12348989520) (lf 7315742765) (lf 7315742765)) (lf 3539301))) (node (node (node (lf 40134926016521) (lf 112157300195339) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452263) (lf 15033172008) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 1008922871475208276) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130777) (lf 8781505937789120135176) (lf 16712130777) (lf 16712130777))) (node (node (lf 1450129) (lf 7114014744) (lf 1450129) (lf 1450129)) (node (lf 136902151184567) (lf 1080958476085968940) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867454570708) (lf 131948912394340) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326229) (lf 7969903248337021779988) (lf 3326229) (lf 3326229))) (node (node (lf 85232590957989897477251082) (lf 774704900767809564) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042086981) (lf 112156897542202) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 137998776270870) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 882798990822244394) (lf 3342661) (lf 3342661))) (node (node (lf 1417379) (lf 9150593952646429409308) (lf 1417379) (lf 1417379)) (node (lf 42336231399437) (lf 116561655005256) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143666798638) (lf 1130525565817438282) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3482023)))) (node (node (node (node (lf 286727) (lf 3539325) (lf 286727) (lf 286727)) (node (lf 58827831877675) (lf 918834384642424872) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 131954818023496) (lf 6376005711) (lf 6376005711)) (node (lf 16175194289) (lf 666607517010395144) (lf 16175194289) (lf 16175194289))) (node (node (lf 1155085) (lf 15033524320) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 1116987273641410604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967054551) (lf 1008923970718351446) (lf 14967054551) (lf 14967054551)) (node (lf 2105581) (lf 666609716033650700) (lf 2105581) (lf 2105581))) (node (node (lf 83418980732527781374738436) (lf 112157300195352) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732417495893935505438) (lf 918834386253217846) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321749) (lf 1130485978969063432) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 972878684648833046) (lf 3227943) (lf 3227943))) (node (node (lf 990878240020267148) (lf 819740900128636956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503909059) (lf 7114358842) (lf 15503909059) (lf 15503909059)) (node (lf 16040911075) (lf 1130507971215212582) (lf 16040911075) (lf 16040911075)) (node (lf 3539285) (lf 909834889216999492) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 1138728) (lf 1335443) (lf 1335443)) (node (lf 11068532865974057410572) (lf 954873077803057192) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 62128917192777) (lf 13690945612) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056419) (lf 828753600028393480) (lf 2056419) (lf 2056419))) (node (node (lf 647185) (lf 1116978477548142616) (lf 647185) (lf 647185)) (node (lf 1515669) (lf 9150503889449974857772) (lf 1515669) (lf 1515669)) (node (lf 53332287348761) (lf 131955757547606) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260675) (lf 882806691430170636) (lf 3260675) (lf 3260675))) (node (node (lf 30238650327059) (lf 117654858416152) (lf 30238650327059) (lf 30238650327059)) (node (lf 175926223011888) (lf 1008906379203444790) (lf 175926223011888) (lf 175926223011888)) (node (lf 52232909938767) (lf 1130485979237498892) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522861) (lf 7969786158045244817434) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 9150449837458353291292) (lf 14966579351) (lf 14966579351)) (node (lf 14564270277) (lf 954868681233039424) (lf 14564270277) (lf 14564270277)) (node (lf 59930564976683) (lf 101166881873968) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375457) (lf 7969903274725300846660) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155205) (lf 9328869434) (lf 1155205) (lf 1155205)) (node (lf 7449468971) (lf 1117009263874179112) (lf 7449468971) (lf 7449468971)) (node (lf 963886882651390098) (lf 9150666036628746534988) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130791) (lf 8781442887394336833544) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 94564711235608) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 11543461932) (lf 135802102669463) (lf 135802102669463)) (node (lf 103972048137830297449857048) (lf 1080987063388242016) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260685) (lf 7969759133148945661972) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346057) (lf 7114358808) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235326147) (lf 105560230330426) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457348696) (lf 138001058529300) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309887) (lf 882796791798988838) (lf 3309887) (lf 3309887))) (node (node (lf 2886000675) (lf 8265105201110486532124) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 136352327729216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693645) (lf 138003608961118) (lf 7315693645) (lf 7315693645)) (lf 3359083))) (node (node (node (lf 79791760605864921497911300) (lf 116557561413716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941189365801) (lf 15435874344) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311307415701) (lf 9150593983432754987092) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303956054201) (lf 8191237149027105013768) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1812127763) (lf 1080969471201902616) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 136350985551916) (lf 34638576115739) (lf 34638576115739)) (node (lf 52233044189259) (lf 16107044964) (lf 52233044189259) (lf 52233044189259)) (node (lf 3277079) (lf 8781623037976501747732) (lf 3277079) (lf 3277079))) (node (node (lf 711654513434574986) (lf 1008892084880736284) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111478853827) (lf 1008922871206674490) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604257418382426180) (lf 1130494776270176282) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490121) (lf 909828291610361904) (lf 3490121) (lf 3490121))) (node (node (lf 56628540153895) (lf 1116978477548732444) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114947140) (lf 9150548940839411433544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058031) (lf 138004682096720) (lf 132507192058031) (lf 132507192058031)) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 112159514787864) (lf 548875) (lf 548875)) (node (lf 90068884532267569981440010) (lf 6040272936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 954875277900152908) (lf 7449862223) (lf 7449862223)) (node (lf 1007735) (lf 828744803935240200) (lf 1007735) (lf 1007735))) (node (node (lf 81000833945388945089052676) (lf 1138788) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080969475564880016) (lf 864785693166534700) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14967038163) (lf 14362034262) (lf 14967038163) (lf 14967038163)) (node (lf 17249018097) (lf 828744804203675660) (lf 17249018097) (lf 17249018097))) (node (node (lf 117108525670547) (lf 963886874261880856) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691372703) (lf 954863183272247350) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820701) (lf 1130500272620437512) (lf 6241820701) (lf 6241820701)) (node (lf 3408169) (lf 8191210135125922136086) (lf 3408169) (lf 3408169))) (node (node (lf 6375596059) (lf 864776894657544220) (lf 6375596059) (lf 6375596059)) (node (lf 126458200129730) (lf 131948912394298) (lf 126458200129730) (lf 126458200129730)) (node (lf 16577781927) (lf 1130522264866586662) (lf 16577781927) (lf 16577781927)) (node (lf 3178841) (lf 999910180299456586) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1089541) (lf 100064886734902) (lf 1089541) (lf 1089541)) (node (lf 11611234445) (lf 112156226453544) (lf 11611234445) (lf 11611234445)) (node (lf 101553901350691461298454544) (lf 123158993305676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 747672310303211528) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 105557411561496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307680279) (lf 8265096202707324796972) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287332425) (lf 15033172058) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 7969876222341210996748) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546404981246148614) (lf 123151745499160) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953575601) (lf 1035927976699265078) (lf 12953575601) (lf 12953575601)) (node (lf 12913148743045081579550) (lf 1130500272888872972) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309873) (lf 8191210137324945391642) (lf 3309873) (lf 3309873))) (node (node (lf 15101075615) (lf 9150485866255372320796) (lf 15101075615) (lf 15101075615)) (node (lf 14564270217) (lf 963875880085143616) (lf 14564270217) (lf 14564270217)) (node (lf 58830516477995) (lf 1130511270421233712) (lf 58830516477995) (lf 58830516477995)) (lf 3490145))) (node (node (node (lf 1613957) (lf 1138746) (lf 1613957) (lf 1613957)) (node (lf 11879702699) (lf 123151745499176) (lf 11879702699) (lf 11879702699)) (node (lf 51133264076869) (lf 963886875201421396) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781943) (lf 101164197216264) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 918834384642424856) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 9150621011627589025888) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244303) (lf 882806691967041556) (lf 3244303) (lf 3244303))) (node (node (lf 1261056275853262856) (lf 1117019159478976536) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 14161633475) (lf 954873077803057210) (lf 14161633475) (lf 14161633475)) (node (lf 15101321433) (lf 1130534358286712852) (lf 15101321433) (lf 15101321433)) (node (lf 3440961) (lf 8191327237512327004198) (lf 3440961) (lf 3440961))) (node (node (lf 1400995) (lf 117658213859356) (lf 1400995) (lf 1400995)) (node (lf 113813212455107) (lf 112163608428616) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177901) (lf 138001460625470) (lf 16175177901) (lf 16175177901)) (lf 3260783))) (node (node (node (lf 109960827576452) (lf 117657073123414) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737416572945) (lf 16107044904) (lf 35737416572945) (lf 35737416572945)) (node (lf 972894631594852500) (lf 1080980466318475348) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1007723) (lf 972852292208951304) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 963880277192015896) (lf 14161191059) (lf 14161191059)) (node (lf 94905178115550791936065562) (lf 100062269489206) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909905947) (lf 136354877866086) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522841) (lf 8191048005539336503318) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 7084324429206577840156) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 14227767354) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 138001058578458) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 7969849220534656024624) (lf 3342667) (lf 3342667))) (node (node (lf 88859811120685952352403462) (lf 10469851164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849485) (lf 13422510152) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957436039342) (lf 5460866824533992112136) (lf 131957436039342) (lf 131957436039342)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 131948912001064) (lf 94569476931722) (lf 94569476931722)) (node (lf 1827023) (lf 116561923440716) (lf 1827023) (lf 1827023)) (node (lf 1007699) (lf 7969669054559328321544) (lf 1007699) (lf 1007699))) (node (node (lf 112711552835717) (lf 1138794) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499315) (lf 7822320301741961707564) (lf 1499315) (lf 1499315)) (node (lf 9076798002144061571222) (lf 123159664394326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248952513) (lf 7969669056758351577100) (lf 17248952513) (lf 17248952513))) (node (node (lf 14295474325) (lf 116555346771992) (lf 14295474325) (lf 14295474325)) (node (lf 105565935485086) (lf 963870381855916086) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101304989) (lf 1130514566271811592) (lf 15101304989) (lf 15101304989)) (node (lf 3162411) (lf 909809593470238742) (lf 3162411) (lf 3162411))) (node (node (lf 1302683) (lf 85769020981276) (lf 1302683) (lf 1302683)) (node (lf 48933703852101) (lf 900825484630753344) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712081609) (lf 138001058709546) (lf 16712081609) (lf 16712081609)) (node (lf 3359067) (lf 130854232637520) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 100064886997046) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907596) (lf 112157300195368) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 1117004865827799116) (lf 6107603027) (lf 6107603027)) (node (lf 958565) (lf 7231889363602151653384) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 7113867288) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 9150539918246993887276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972287513) (lf 15435874394) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 828744804740546580) (lf 3211529) (lf 3211529))) (node (node (lf 118209782210711) (lf 737304) (lf 118209782210711) (lf 118209782210711)) (node (lf 17248559281) (lf 8855473083357955145782) (lf 17248559281) (lf 17248559281)) (node (lf 1008928926440472734) (lf 137998105182220) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522871) (lf 855785095410728998) (lf 3522871) (lf 3522871))) (node (node (lf 15101075601) (lf 9150503880653881835548) (lf 15101075601) (lf 15101075601)) (node (lf 13490495625) (lf 1008911876358930496) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 1130525564072607792) (lf 1941613) (lf 1941613)) (lf 3391845))) (node (node (node (lf 1122313) (lf 112159514902604) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 123152013983784) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 1008922871206723668) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583256) (lf 7231979435594699227144) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187981) (lf 12214255640) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 1116987273641754668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930389) (lf 131956428636256) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178773) (lf 7969849205141493235732) (lf 3178773) (lf 3178773))) (node (node (lf 50031738724379) (lf 868376) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 1035937872303685690) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 1130500273559961622) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 101166478917674) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 1116978477548650524) (lf 12013854883) (lf 12013854883)) (node (lf 113263322349706) (lf 954873078876897352) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129856929895) (lf 1130514570298343492) (lf 62129856929895) (lf 62129856929895)) (lf 3375473))) (node (node (node (lf 106507) (lf 14362435670) (lf 106507) (lf 106507)) (node (lf 91882494649641645491191824) (lf 819749696892747820) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775720983) (lf 8855473099850629562452) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007677) (lf 5682263784414951669772) (lf 1007677) (lf 1007677))) (node (node (lf 12013756563) (lf 1117002666804314136) (lf 12013756563) (lf 12013756563)) (node (lf 4362575917) (lf 7379562420672666271798) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608357357961242) (lf 137998776573974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277083) (lf 7453250300183650320406) (lf 3277083) (lf 3277083))) (node (node (lf 10478164998020038606868) (lf 774704904928591900) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 918844288368394372) (lf 14362001466) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1612353544697692198) (lf 137999044706330) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3178833) (lf 972874282441506864) (lf 3178833) (lf 3178833))) (node (node (lf 126456052375714) (lf 94561892663336) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062970472097464516) (lf 109958277136456) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946225) (lf 630578719991365640) (lf 62129856946225) (lf 62129856946225)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 162730472685576) (lf 1116987273641295912) (lf 162730472685576) (lf 162730472685576)) (node (lf 1062970472097415308) (lf 1080973869248757832) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194349) (lf 828743704423596040) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269899) (lf 123154631311456) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 94564040261676) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419557713788950) (lf 9150666041026793046100) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2105595) (lf 7010429357724455305228) (lf 2105595) (lf 2105595))) (node (node (lf 46731190542357) (lf 1008918473160097816) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356211759) (lf 109963377180726) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241869909) (lf 138003608412254) (lf 6241869909) (lf 6241869909)) (node (lf 3522845) (lf 882806692101259286) (lf 3522845) (lf 3522845))) (node (node (lf 10537312397) (lf 7527091322972686172188) (lf 10537312397) (lf 10537312397)) (node (lf 14430101705) (lf 123152013983802) (lf 14430101705) (lf 14430101705)) (node (lf 16040911015) (lf 1130496976098770982) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 972881985465417790) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 85771235967004) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 1116998268757737512) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843418185) (lf 112156897656908) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 7969687068957837836296) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980976582794) (lf 85765799510040) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515699) (lf 918828888695078956) (lf 1515699) (lf 1515699)) (node (lf 48934106603545) (lf 126458199326806) (lf 48934106603545) (lf 48934106603545)) (node (lf 3219847) (lf 7453250294686092181516) (lf 3219847) (lf 3219847))) (node (node (lf 30238650343447) (lf 1008923970718318616) (lf 30238650343447) (lf 30238650343447)) (node (lf 1441187619047702576) (lf 12214550582) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826911) (lf 666609718516678668) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 7969741122048971030554) (lf 3326251) (lf 3326251))) (node (node (lf 12819095707) (lf 8265006121918684200988) (lf 12819095707) (lf 12819095707)) (node (lf 1477229061188648968) (lf 918839884214009920) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16644964552) (lf 1130522265135022122) (lf 16644964552) (lf 16644964552)) (node (lf 3277151) (lf 7969876249829001691198) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122437) (lf 12214255627) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 116554944118824) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1080976068272013388) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 7231916385199915925512) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 900814488306286616) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 117659287601196) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426767385) (lf 16643981402) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 747678907372978196) (lf 3178765) (lf 3178765))) (node (node (lf 963870386419851410) (lf 1117015860944044056) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1614019) (lf 136351656640566) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 999900283486847014) (lf 3211583) (lf 3211583))) (node (node (lf 123158188507280) (lf 954848890023739420) (lf 123158188507280) (lf 123158188507280)) (node (lf 58829174300739) (lf 12885770304) (lf 58829174300739) (lf 58829174300739)) (node (lf 7584194661) (lf 12349038672) (lf 7584194661) (lf 7584194661)) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 112159515033676) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040583343) (lf 7114358824) (lf 16040583343) (lf 16040583343)) (node (lf 121510330785941) (lf 8486511196778003169364) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130745) (lf 7453367386077380771848) (lf 16712130745) (lf 16712130745))) (node (node (lf 1204243) (lf 136347495383064) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 11543593004) (lf 16711688377) (lf 16711688377)) (node (lf 1117012018962530504) (lf 136347495776356) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162391) (lf 972858889278717972) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 85765799608348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926090784102505085681668) (lf 112157300195386) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 1130522263792844822) (lf 15504007363) (lf 15504007363)) (node (lf 3408201) (lf 7969876238833885413418) (lf 3408201) (lf 3408201))) (node (node (lf 1417349) (lf 123155772080156) (lf 1417349) (lf 1417349)) (node (lf 51132727140421) (lf 8265105225299742343240) (lf 51132727140421) (lf 51132727140421)) (node (lf 13503521126143398363182) (lf 1130534361910591562) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3506545)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 90067113590792198824411146) (lf 954863182198259752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 136352864600136) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363505) (lf 7969660047360073564168) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 24740152582149) (lf 9329000548) (lf 24740152582149) (lf 24740152582149)) (node (lf 1080969475564880044) (lf 11543199788) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16577667287) (lf 117654455795798) (lf 16577667287) (lf 16577667287)) (node (lf 2105565) (lf 7969660049559096819724) (lf 2105565) (lf 2105565))) (node (node (lf 10182981044251920580612) (lf 1080976068271767576) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11732417495893667069982) (lf 9150503894947532996662) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321741) (lf 1130488177992351752) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 999900282413105174) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 8264961085922410414108) (lf 1302559) (lf 1302559)) (node (lf 15503909071) (lf 136347495727162) (lf 15503909071) (lf 15503909071)) (node (lf 15504007335) (lf 1130511269750145062) (lf 15504007335) (lf 15504007335)) (node (lf 3359063) (lf 107764488208452) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 94567328596012) (lf 1597587) (lf 1597587)) (node (lf 11879686315) (lf 109957874253864) (lf 11879686315) (lf 11879686315)) (node (lf 101553310987325458780586000) (lf 1008918473428697164) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056403) (lf 7010510420318724866056) (lf 2056403) (lf 2056403))) (node (node (lf 253963) (lf 10469212184) (lf 253963) (lf 253963)) (node (lf 12349489300) (lf 112161729380396) (lf 12349489300) (lf 12349489300)) (node (lf 66526426882121) (lf 136353804124246) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 909828289194442764) (lf 3318163) (lf 3318163))) (node (node (lf 47832447049751) (lf 1080981565829988376) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115691389105) (lf 8855446061760190873654) (lf 106115691389105) (lf 106115691389105)) (node (lf 52232909938719) (lf 1130494775330652172) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178801) (lf 855785094605422618) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 105563585773596) (lf 14966841503) (lf 14966841503)) (node (lf 1646789) (lf 116561118134336) (lf 1646789) (lf 1646789)) (node (lf 61030076801099) (lf 101166881923120) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408225) (lf 972885277557784644) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 9328951354) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 14227767336) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 131955086458956) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 855785093397463048) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140957193) (lf 1080958476085461016) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 1008900881242652716) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509781) (lf 15033204832) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326221) (lf 792714903646765076) (lf 3326221) (lf 3326221))) (node (node (lf 48929945329673) (lf 131948912345112) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 1116998268757737530) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 1130507970007253012) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 7969876236634862157862) (lf 3350935) (lf 3350935))) (node (node (lf 3422871587) (lf 963856088875843612) (lf 3422871587) (lf 3422871587)) (node (lf 99740291179273090748661770) (lf 8486421118188385828936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693613) (lf 138004682702958) (lf 7315693613) (lf 7315693613)) (lf 3391851))) (node (node (node (lf 79791760605869320014209030) (lf 1008922874092453972) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 35737416605737) (lf 131948912394280) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330671253) (lf 123159530176596) (lf 121510330671253) (lf 121510330671253)) (node (lf 16711884985) (lf 8781532959386884407304) (lf 16711884985) (lf 16711884985))) (node (node (lf 10134659219) (lf 12885426200) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 864791188308705334) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189211) (lf 16643981412) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293463) (lf 6272586621870053474326) (lf 3293463) (lf 3293463))) (node (node (lf 86871888846986) (lf 10469310492) (lf 86871888846986) (lf 86871888846986)) (node (lf 117111747289283) (lf 116554944118842) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603345246266892386) (lf 765696606900404250) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3162443) (lf 101166881570864) (lf 3162443) (lf 3162443))) (node (node (lf 88858040197222780681601030) (lf 10469802012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 117661166649416) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957436235982) (lf 1130525566756962392) (lf 131957436235982) (lf 131957436235982)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 116557561364504) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 123151745237032) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695947) (lf 8486457149184428113996) (lf 1695947) (lf 1695947)) (node (lf 974947) (lf 7010438362724686807048) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 15436177510) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475564863632) (lf 864785693569187884) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14430134423) (lf 1008923970986836054) (lf 14430134423) (lf 14430134423)) (node (lf 17249018081) (lf 7231799293808627335180) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295408787) (lf 1008922871206674456) (lf 14295408787) (lf 14295408787)) (node (lf 864796144030826654) (lf 954863183674900534) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241755165) (lf 138001058430984) (lf 6241755165) (lf 6241755165)) (node (lf 3424553) (lf 7453367393773962166294) (lf 3424553) (lf 3424553))) (node (node (lf 4228112407) (lf 900805692213379100) (lf 4228112407) (lf 4228112407)) (node (lf 126458200178888) (lf 868410) (lf 126458200178888) (lf 126458200178888)) (node (lf 16712081639) (lf 1130525563401519142) (lf 16712081639) (lf 16712081639)) (node (lf 3211609) (lf 1071967774337515594) (lf 3211609) (lf 3211609)))) (node (node (node (lf 872488965) (lf 864791188308672523) (lf 872488965) (lf 872488965)) (node (lf 11879686285) (lf 1008918473160097832) (lf 11879686285) (lf 11879686285)) (node (lf 101553901350691461164236816) (lf 1035940071327170636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1728691) (lf 7969741112153366380552) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 112155286634520) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 954857685714108460) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 7114358874) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 7969903243938975268876) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279848181766) (lf 6711623704) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 17248559295) (lf 100062672486454) (lf 17248559295) (lf 17248559295)) (node (lf 123710025162959) (lf 138001058463756) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359031) (lf 828755801064947750) (lf 3359031) (lf 3359031))) (node (node (lf 12953297041) (lf 109961632350236) (lf 12953297041) (lf 12953297041)) (node (lf 1646729) (lf 117660629778496) (lf 1646729) (lf 1646729)) (node (lf 109412288176133265261609034) (lf 1130514568956166192) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3514795))) (node (node (node (lf 73735) (lf 12886040640) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 7114276904) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 963886875604074580) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 972878683709308936) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957257) (lf 954863182198259736) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 1035922479141126188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 126458870415456) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260687) (lf 101165002522644) (lf 3260687) (lf 3260687))) (node (node (lf 1261056275853246472) (lf 15435874328) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15235375299) (lf 109957203165242) (lf 15235375299) (lf 15235375299)) (node (lf 17248821471) (lf 1130488178931875862) (lf 17248821471) (lf 17248821471)) (node (lf 3473729) (lf 828759099868315690) (lf 3473729) (lf 3473729))) (node (node (lf 1466531) (lf 1008892084881145884) (lf 1466531) (lf 1466531)) (node (lf 927853687049044106) (lf 7896161336625625464904) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 1130522266477199422) (lf 15906480301) (lf 15906480301)) (lf 3285391))) (node (node (node (lf 13422895236) (lf 1035945571368353878) (lf 13422895236) (lf 13422895236)) (node (lf 62126769446953) (lf 16643981352) (lf 62126769446953) (lf 62126769446953)) (node (lf 990909030104334484) (lf 1117009263874310228) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007707) (lf 8191327221019652587528) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 1008916274136809496) (lf 10403111059) (lf 10403111059)) (node (lf 4362575931) (lf 100062672142390) (lf 4362575931) (lf 4362575931)) (node (lf 52232909840411) (lf 16107044970) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 828753600967917590) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 7527046286976412385308) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 117653784674362) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365607) (lf 1130507970409906202) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440973) (lf 882802289357127728) (lf 3440973) (lf 3440973))) (node (node (lf 127005875298467) (lf 9150666010240467468316) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871693) (lf 1008916274405441608) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317645164718) (lf 828739306377019400) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 1138712) (lf 1138821) (lf 1138821)) (node (lf 95668988559498) (lf 136347495383080) (lf 95668988559498) (lf 95668988559498)) (node (lf 1958095) (lf 8265105227498765598796) (lf 1958095) (lf 1958095)) (node (lf 811091) (lf 8781325793804024987656) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 16107044871) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466531) (lf 900814490185564204) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 117654858530902) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 828747003226963980) (lf 17248821441) (lf 17248821441))) (node (node (lf 14295408773) (lf 1080980466318344216) (lf 14295408773) (lf 14295408773)) (node (lf 864796144030826654) (lf 8265105215404137693238) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 137997836746760) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 7969903249436533407766) (lf 3195179) (lf 3195179))) (node (node (lf 1302679) (lf 1116978477548388380) (lf 1302679) (lf 1302679)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 16644964582) (lf 1130507971483648042) (lf 16644964582) (lf 16644964582)) (node (lf 3391835) (lf 999917876880851032) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 1008906381418037302) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 1080976068271767592) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 13691027532) (lf 5704933443) (lf 5704933443)) (node (lf 958549) (lf 765686708812726280) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 131948911853592) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 116559775957036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865689) (lf 131948912394330) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 7010438369321756573716) (lf 3227913) (lf 3227913))) (node (node (lf 100066162565266) (lf 123152013983768) (lf 100066162565266) (lf 100066162565266)) (node (lf 1153027620231119024) (lf 126456051843126) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123160269340830) (lf 1130525561656688652) (lf 123160269340830) (lf 123160269340830)) (node (lf 3359035) (lf 882806693175001126) (lf 3359035) (lf 3359035))) (node (node (lf 105563720745104) (lf 112160655638556) (lf 105563720745104) (lf 105563720745104)) (node (lf 14564270217) (lf 123158187999296) (lf 14564270217) (lf 14564270217)) (node (lf 7584194667) (lf 1130534360165761072) (lf 7584194667) (lf 7584194667)) (lf 3424613))) (node (node (node (lf 22541666164741) (lf 1008918476045942860) (lf 22541666164741) (lf 22541666164741)) (node (lf 12819226795) (lf 123152416636968) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400518164) (lf 116554944168020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 206716307161204) (lf 855758701360300040) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11879456909) (lf 116553870163992) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 11543543852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 136354475212896) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195157) (lf 7453367392674450538516) (lf 3195157) (lf 3195157))) (node (node (lf 50031738740763) (lf 1117024657037197336) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 13422362682) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 138001058545686) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 972878685991010346) (lf 3178821) (lf 3178821))) (node (node (lf 15235080355) (lf 10469720092) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 954873079279550536) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 1130534361507938372) (lf 62129856929871) (lf 62129856929871)) (lf 3408241))) (node (node (node (lf 221195) (lf 123154631229530) (lf 221195) (lf 221195)) (node (lf 91882494649641645491159056) (lf 819749697295401004) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641470487) (lf 9150621005030519259220) (lf 52232641470487) (lf 52232641470487)) (node (lf 893021) (lf 6124985642184786214924) (lf 893021) (lf 893021))) (node (node (lf 14161240211) (lf 13422362648) (lf 14161240211) (lf 14161240211)) (node (lf 4362575901) (lf 105565330604086) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608357357895706) (lf 137999045009434) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326235) (lf 7969759134248457289750) (lf 3326235) (lf 3326235))) (node (node (lf 10537361557) (lf 9150359765465805717532) (lf 10537361557) (lf 10537361557)) (node (lf 954873085387358340) (lf 7114276922) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911075) (lf 1130522264061280282) (lf 16040911075) (lf 16040911075)) (node (lf 3211601) (lf 8191327243009885143088) (lf 3211601) (lf 3211601))) (node (node (lf 126456052433063) (lf 918828887084204072) (lf 126456052433063) (lf 126456052433063)) (node (lf 990904631520952460) (lf 1080973869248708680) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856716849) (lf 7969624018563054534664) (lf 62129856716849) (lf 62129856716849)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 162730942472200) (lf 11543085096) (lf 162730942472200) (lf 162730942472200)) (node (lf 1695823) (lf 13422641224) (lf 1695823) (lf 1695823)) (node (lf 132507192107185) (lf 7010429355525432049672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1400971) (lf 15033171975) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 94564711350316) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564384979) (lf 131955623329876) (lf 14564384979) (lf 14564384979)) (node (lf 2056429) (lf 7231790286609372577804) (lf 2056429) (lf 2056429))) (node (node (lf 46730922074117) (lf 112156897542168) (lf 46730922074117) (lf 46730922074117)) (node (lf 35738356211743) (lf 7822338321638029361206) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241869901) (lf 1130480481410842632) (lf 6241869901) (lf 6241869901)) (node (lf 3162407) (lf 909828289865531414) (lf 3162407) (lf 3162407))) (node (node (lf 14832345237) (lf 7822239228152575868956) (lf 14832345237) (lf 14832345237)) (node (lf 15503843529) (lf 123152416636986) (lf 15503843529) (lf 15503843529)) (node (lf 2023655) (lf 1130500274633703462) (lf 2023655) (lf 2023655)) (node (lf 3473749) (lf 999903583229689918) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335435) (lf 1116978478823964700) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 12885426216) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388905489) (lf 112157300310092) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023635) (lf 6272640657369000624136) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 954848888546885656) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416606357) (lf 918828889097732140) (lf 12416606357) (lf 12416606357)) (node (lf 53332287348809) (lf 14362165334) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 792710505600253964) (lf 3227907) (lf 3227907))) (node (node (lf 47830836387863) (lf 117654455762968) (lf 47830836387863) (lf 47830836387863)) (node (lf 175926223028284) (lf 1008906378800791606) (lf 175926223028284) (lf 175926223028284)) (node (lf 53332690034775) (lf 666609718919331852) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 828755800259641370) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 864776897073512476) (lf 14966579355) (lf 14966579355)) (node (lf 1477229061658451976) (lf 112163071557696) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 61030211084363) (lf 1130525563669954602) (lf 61030211084363) (lf 61030211084363)) (node (lf 3318163) (lf 972881979022901310) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 12214951990) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 116555346772008) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 1117004865827848268) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 792708306576998408) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 954857684640038936) (lf 1695919) (lf 1695919)) (node (lf 135802505339063) (lf 1008900880974168108) (lf 135802505339063) (lf 135802505339063)) (node (lf 103971162662587912732344344) (lf 1035951066443448416) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195149) (lf 7969741118750436147220) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 15033171992) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 900825483422728250) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1130496974890811412) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 1071957877524906022) (lf 3244351) (lf 3244351))) (node (node (lf 123158188490896) (lf 9150539909450900865052) (lf 123158188490896) (lf 123158188490896)) (node (lf 58829979639883) (lf 9150666030031676768320) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194637) (lf 16845832272) (lf 7584194637) (lf 7584194637)) (lf 3424615))) (node (node (node (lf 79790579942186610048679940) (lf 1117004867103031372) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8781505959783715651750) (lf 131948912345128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112149942421) (lf 1008922871877861460) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018073) (lf 882780299124572168) (lf 17249018073) (lf 17249018073))) (node (node (lf 1543675923) (lf 475160) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 9150666019036560490540) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454570696) (lf 868452) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3211543) (lf 999880487445594132) (lf 3211543) (lf 3211543))) (node (node (lf 87421711769747) (lf 918820090991149084) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926681079912863791333380) (lf 1117004865827602490) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 1130525562327777302) (lf 15504007331) (lf 15504007331)) (node (lf 3424585) (lf 855785096081817648) (lf 3424585) (lf 3424585))) (node (node (lf 11544051844) (lf 1035913683048103964) (lf 11544051844) (lf 11544051844)) (node (lf 59928820162629) (lf 963880278131654728) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503516619794991923246) (lf 138003205521488) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 85771235328024) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 1080963973643681832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 7896161338824648720460) (lf 6375989323) (lf 6375989323)) (node (lf 16175177905) (lf 6272568599774962565128) (lf 16175177905) (lf 16175177905))) (node (node (lf 42334217805837) (lf 131950724382820) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080961229026328720) (lf 7896071249239915102252) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384919) (lf 117654858448982) (lf 14564384919) (lf 14564384919)) (node (lf 1941725) (lf 8191020978444014092300) (lf 1941725) (lf 1941725))) (node (node (lf 10182981046451145187332) (lf 1117004865827602456) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11732412989545260630046) (lf 112162400469046) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321693) (lf 1130494775062216712) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 855766397941694486) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 819740900799725596) (lf 2080595991) (lf 2080595991)) (node (lf 117661570236610) (lf 819258) (lf 117661570236610) (lf 117661570236610)) (node (lf 16577847527) (lf 1130514568285077542) (lf 16577847527) (lf 16577847527)) (node (lf 3424599) (lf 972885284000301124) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 11543863340) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 13422362664) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 1008918473831350348) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056371) (lf 7231871349203642138632) (lf 2056371) (lf 2056371))) (node (node (lf 385055) (lf 94560953106456) (lf 385055) (lf 385055)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 123152013983834) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 101164465651724) (lf 3350935) (lf 3350935))) (node (node (lf 84022336846697872777953286) (lf 1117010363385823256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575609) (lf 9150593966940080570422) (lf 12953575609) (lf 12953575609)) (node (lf 12913153249393756454942) (lf 1130496974353940492) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211569) (lf 101165405175834) (lf 3211569) (lf 3211569))) (node (node (lf 12953313437) (lf 7822320292945868685340) (lf 12953313437) (lf 12953313437)) (node (lf 13490495625) (lf 963875879414054976) (lf 13490495625) (lf 13490495625)) (node (lf 61030076801067) (lf 138001058758704) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440993) (lf 1071964470836330564) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1220741) (lf 9329000506) (lf 1220741) (lf 1220741)) (node (lf 7449468967) (lf 1117010363385823272) (lf 7449468967) (lf 7449468967)) (node (lf 51132995625029) (lf 136353133035596) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 882806691161735176) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 1116987273641295896) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 8855446056262632734764) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 1035951066711900256) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162383) (lf 7969786154746709934100) (lf 3162383) (lf 3162383))) (node (node (lf 1261056275853262868) (lf 819224) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1728707) (lf 12885426234) (lf 1728707) (lf 1728707)) (node (lf 1585320401323098192) (lf 1130514567077117972) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375425) (lf 7969903258232626429990) (lf 3375425) (lf 3375425))) (node (node (lf 6644097059) (lf 8855401011470265925660) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385855918090) (lf 918844282260521032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315497005) (lf 1130511271360757822) (lf 7315497005) (lf 7315497005)) (lf 3441003))) (node (node (node (lf 9664798852) (lf 116557561544788) (lf 9664798852) (lf 9664798852)) (node (lf 62125695672361) (lf 868392) (lf 62125695672361) (lf 62125695672361)) (node (lf 990910679573217476) (lf 1035944469373681748) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153058410315055288) (lf 909801896888844296) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10403094675) (lf 918844280247222296) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 900819985864540214) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398212635) (lf 15435907174) (lf 51133398212635) (lf 51133398212635)) (node (lf 3424537) (lf 828747003898052630) (lf 3424537) (lf 3424537))) (node (node (lf 85772310036618) (lf 6715389547731715719196) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111747322053) (lf 116555346772026) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603345245797105732) (lf 1130496975293464602) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3195211) (lf 972878686393663536) (lf 3195211) (lf 3195211))) (node (node (lf 88859811084653856798556166) (lf 8855473069064303984668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939107644646129676) (lf 1035937872303833160) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957436235950) (lf 1130534362850115672) (lf 131957436235950) (lf 131957436235950)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 123154631229464) (lf 548883) (lf 548883)) (node (lf 783720904639398026) (lf 6711361576) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 954875278302806092) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7231799291609604079624) (lf 974931) (lf 974931))) (node (node (lf 112711552868493) (lf 131950724382826) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 9150449846254446313516) (lf 1466419) (lf 1466419)) (node (lf 16577716439) (lf 1008923971389489238) (lf 16577716439) (lf 16577716439)) (node (lf 17249018049) (lf 7453160222693544607756) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312389) (lf 116554944118808) (lf 10537312389) (lf 10537312389)) (node (lf 105565935550638) (lf 9150539923744552026166) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101305045) (lf 1130507969201946632) (lf 15101305045) (lf 15101305045)) (node (lf 3457321) (lf 882787995705966614) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 918820090991296540) (lf 6375596055) (lf 6375596055)) (node (lf 126458200178882) (lf 16107044922) (lf 126458200178882) (lf 126458200178882)) (node (lf 16175128777) (lf 1130534359494672422) (lf 16175128777) (lf 16175128777)) (node (lf 3277145) (lf 118759604551760) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409359877) (lf 918834388870463542) (lf 1409359877) (lf 1409359877)) (node (lf 15906250925) (lf 112156897542184) (lf 15906250925) (lf 15906250925)) (node (lf 1728595) (lf 112157300392012) (lf 1728595) (lf 1728595)) (node (lf 1126035161941164210) (lf 8781397851398063046664) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1302673) (lf 116553870016536) (lf 1302673) (lf 1302673)) (node (lf 65425170161703) (lf 954857686116761644) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332377) (lf 136347495727194) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 6272568606372032331796) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279781031942) (lf 7114276888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526449) (lf 1080963973644058678) (lf 12953526449) (lf 12953526449)) (node (lf 123710025162911) (lf 1130507969470382092) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408183) (lf 7453250308979743342630) (lf 3408183) (lf 3408183))) (node (node (lf 15100780689) (lf 918820092602056732) (lf 15100780689) (lf 15100780689)) (node (lf 14564270277) (lf 1008911876090445888) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133265261609002) (lf 138000521101360) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539297))) (node (node (node (lf 188423) (lf 918844284475113544) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 131948912263208) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632900) (lf 9150548947436481200212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117028512710705334) (lf 999900281473581064) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5436219409) (lf 100062269456408) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 94565114347564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043081) (lf 1080987063388291168) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293455) (lf 972878684514615316) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 131948912394264) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1008916274136809530) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 1130494776001740822) (lf 15101305049) (lf 15101305049)) (node (lf 3506497) (lf 882806693443436586) (lf 3506497) (lf 3506497))) (node (node (lf 1859747) (lf 85768618590236) (lf 1859747) (lf 1859747)) (node (lf 927853687049044106) (lf 954873078205808712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957301805228) (lf 1130525565012131902) (lf 131957301805228) (lf 131957301805228)) (lf 3309935))) (node (node (node (lf 109960827576452) (lf 117654858416139) (lf 109960827576452) (lf 109960827576452)) (node (lf 91880723694654925561987088) (lf 819749694074175532) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 990910679573102740) (lf 14227898452) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007675) (lf 8781623031379431981064) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 109957874253848) (lf 12013723795) (lf 12013723795)) (node (lf 4094124077) (lf 1116992771199549494) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 16643981418) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 7969741119849947774998) (lf 3195163) (lf 3195163))) (node (node (lf 51129237069845) (lf 8264916049926136627228) (lf 51129237069845) (lf 51129237069845)) (node (lf 954875284611965122) (lf 117654455763002) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 65428391780391) (lf 1130511268944838682) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457357) (lf 7969876242132420296752) (lf 3457357) (lf 3457357))) (node (node (lf 100067236438178) (lf 131951865233436) (lf 100067236438178) (lf 100067236438178)) (node (lf 121509793800333) (lf 1008916274808094792) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 7231754255613330292744) (lf 131407076245678) (lf 131407076245678)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 819740903416971292) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 475176) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 963882477154910284) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 828747002958528520) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 16107266160) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 900814490588217388) (lf 1466515) (lf 1466515)) (node (lf 53332287348821) (lf 1080981565830103126) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371))) (node (node (lf 954848892909928580) (lf 1117009263874179096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015575691422) (lf 963870382527004726) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832803997) (lf 1130522262853320712) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 972859988790345750) (lf 3244331) (lf 3244331))) (node (node (lf 1564831) (lf 10469457948) (lf 1564831) (lf 1564831)) (node (lf 48933166948361) (lf 109964048269376) (lf 48933166948361) (lf 48933166948361)) (node (lf 16108011720) (lf 1130511270018580522) (lf 16108011720) (lf 16108011720)) (node (lf 3440987) (lf 1071975470918910040) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 100064887078966) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 1117004865827602472) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 8855473095452583051340) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 7969759126551875895304) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 136347495235608) (lf 1433739) (lf 1433739)) (node (lf 11437512780695877238806) (lf 8265105209906579554348) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 136347495776346) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 7453160227091591118868) (lf 3260681) (lf 3260681))) (node (node (lf 117658348609682) (lf 1035951066443415576) (lf 117658348609682) (lf 117658348609682)) (node (lf 1597507) (lf 1080963973644107830) (lf 1597507) (lf 1597507)) (node (lf 123160269275294) (lf 1130534357749841932) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391803) (lf 909828290939273254) (lf 3391803) (lf 3391803))) (node (node (lf 123155906789520) (lf 954848888949997596) (lf 123155906789520) (lf 123155906789520)) (node (lf 1663051) (lf 105560230625344) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 138001461477438) (lf 7315742821) (lf 7315742821)) (lf 3457381))) (node (node (node (lf 22541666230281) (lf 112159514984524) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040452267) (lf 1080987063388209192) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 116555346821204) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583256) (lf 7969849198544423469064) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187977) (lf 123151745237016) (lf 1187977) (lf 1187977)) (node (lf 12953526455) (lf 8855473077860397006892) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930377) (lf 1080990361923141732) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227925) (lf 882786896194338836) (lf 3227925) (lf 3227925))) (node (node (lf 85231410240267290920763402) (lf 16107044888) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 42336097181701) (lf 954875276826345530) (lf 42336097181701) (lf 42336097181701)) (node (lf 6913040483) (lf 1130507970141470742) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 999900283755282474) (lf 3195205) (lf 3195205))) (node (node (lf 12013887651) (lf 1008892085149630492) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 8855392028460266979400) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 138002265931850) (lf 61030076833871) (lf 61030076833871)) (lf 3441009))) (node (node (node (lf 352267) (lf 7114276875) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 9150404810258172526636) (lf 106114751783085) (lf 106114751783085)) (node (lf 65427317907479) (lf 126458065109076) (lf 65427317907479) (lf 65427317907479)) (node (lf 892989) (lf 6272559594774731063308) (lf 892989) (lf 892989))) (node (node (lf 7748434236364146507923) (lf 954875276826345496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009373) (lf 900819987072614454) (lf 4094009373) (lf 4094009373)) (node (lf 104576584816600607743361050) (lf 137999850315814) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375389) (lf 828759098526138390) (lf 3375389) (lf 3375389))) (node (node (lf 10537361549) (lf 94568469331996) (lf 10537361549) (lf 10537361549)) (node (lf 954875284410613892) (lf 131948912263226) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892579) (lf 999883787524096026) (lf 1892579) (lf 1892579)) (node (lf 3244369) (lf 882809992917844030) (lf 3244369) (lf 3244369))) (node (node (lf 1035927981531652258) (lf 954857684640038952) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1062962225558880396) (lf 1117002666804543560) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662171728) (lf 5534689829625983565832) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p33914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13d423c85431b4d1a8683c81a5209e03bc6a3909102e60164122832f21620c5c69782af0076024436286c70d421a94383872f03e209e42ed8ae4a22305cc0b0510f8086400a886c03700cd442e3178623033e417c16c831ea2131ff4363506ba0d609e2883c2af20e14416247855aa207035c6c84fcd8c421a0c7e687e6a20343e46f450818c4242043dc50ff8096027a384c70921fb1ff438e50c5a18a1c2a87dc05921d543e620d90e0a1ef363c68d90eb01a6403a87ac6cf0ff61b12879c07121e31a24020804303151abe05986af0db143be36980b2a1db072410e50eb839607ba874c1850379439e827825d21cb00ac10e50e384ba087286fc2af21be0c5a870c4990a85437e1978daea1731044837d0151b6934d6042906e801701fc11180cf001509ee13d90a320f242e469a8d9aa1b70394075908f1add435e80a8d789a6b435c458827b2172428c86d8d34a1bb019c001812ea19f433c05950d1a1a2103468e50db8446436634386850c22371c2fe8ae8a1af42e46d750d5808601ba85cc2610586414a13dc26103a242e40cf827aa16742cc05950d38fd61ba2866c6e9218b1fac36950b38daa4004097427b84c2036c0258083216622c418d831f01920c8416790b1218a087c86490cd1b5e0914203806f1aba015c86980d301661b3c350872d04f617f46e350d380ae101c868c245218e347405985fd219f1b5c13d87338d5a1cca866cd5d031e35ca865d0cb1b02065c6aa50cb831e064c6b3400b848a09dc836872d0016015c3508d590e36405410785b11ac1432603e807f1add431e06b80d31a39431631790bf0559430e6b8818f1ab543066b7818f1ab142fe041818520c942f63fd86e4a177019c834c0b320d21ae285cc2c303ed42de3ea86faa16b082c50f50b383b20872857c32d215b0b0c18b50a7855e0c84855509d84820164059906d0da60c8435483170e160abc0f648b1833e22c2843d0870e0d419e8338deaa107063c0974dcd84c20b62458d0af055e429c45882351b7a42b469180d300aa08cc6d4823f213a420c18d81bd04c206146cb8d53040241c401b87070d421ae40338dcd028e0b146b450b182fe4242857d083062d42b6853804b213a01ba855c277201a07b2854c7fb0e0d429e45890a5a12a428e34390a18476427e043825d213542764588687016a02dc05c831b050a036c11d909b83a6087284cc0b30dee425e3fe86d0a12b067c12b909386660c6a458c8b11b994246042816ca11f0694827508d81da04f2845c6eb0faa1c32844c12f00ce1b94843c7fb0d7122c6458905fa0ea0b7c45dc19f063522c683a82c31b2e0b146b4905f20f236a405c82571b7a088c69f82ab0096354c0378d23028e0804458820b117542163fe86dca0bf067c8428dcd05be417c18f5085833e0c6c82fca070172098412b8d9720be36f2841c32f1b99420640687e6a0f3021c83c4ff181123fc283fc6ad0e1d1f3640187cca0fb0b1409e507b8e1e02cc35686d6a0f3097410c5077858a41d61978316a0e7007c01581e6a0e3072c0f6506f81ea05c2836c27720d702cc39690698ff61b3a833c0d704ee1cb435086cf0166102483050658092027a831c40f20c340546f2505f8402416c691505d833e0c7a82dc04500dd416605b905781720c7a82ac26120a707440fb505184c21f860e881f88d671acc3f0504f810a05c218cc41b0a850c5e18c80c3062d4136062831aa0970dbc39dc51d08dd1ade35b873aa093134433746b583b6077431b465f88b21e2432f86b50fed411e287854a8e9f1d3c193504582b605ea817d02f0e7912063228480a0870a6c15650418c9e0b8433742e38c9e1a5c171866e8eaf1d5c193503f9fea00c281ec44109a240e281dc4410a3e40e608d8470a06f1d3c81ac80d0e691ac635887528e031c043c2c7f30f091e6e3cd880d0dfd1bc635a86f0a067013c0f35031901a1e6a817c80d0fd91e36406878ca05b0a2414180c8a05718143485029805600b42b450278c9212ac0948482842b097410a50258d06201435887bd0ad9408e3f887f30f5d408624c849301fd407e070806ea0331a3428b9018a03b0ef403a501b8d1a146480cc1c1037e067c19e5017869a0f5280ac089082a0d341ed50138afe18da808c6950d321692807c279201b1c1c3fd872ca017106c0d584990a75402605d9007818a06fa802c3910ca20e3a801c0df00e140063ea86ea9fff0e447fec57f0b0e18da7fdc0c100613fe631d85711fef1a0c3de87f310093fd60ea81d70c6d3fce20a838e9fe3105c1ed4fef81be06740de4fed883e03227f5c51908013fa620484309fcf037c0ce81be9fcb037c03743b981be0ee403847a38ff61e8a7f1c0ed023d071e28c84048383071c05b81c09fc317543484fdf8b4a167c325866f0d0a18da7eec3bb00e53f6e071833705253f663fd877a9faf09642fa43d5811210541ea453d9a3613d469045398a7a031429c4fd58d060c9440088030ea13f4e32184c30cbd3f463168fcf8a421a427e6c80d0ffd3f2e0ec82149f9318e432e856d1f8f1fbc3ddc8030f753f1611487298d061ca43f188069f8718b47e0c5d51f7f14643484fbd8cea141c1e184fe82d703f40b54fbb8c72190c32f4fb9888611140184fb78cee0a6418182f505dd3ed628186750a4e10fc27c4fb383d6080a32dc6390cb5) (ReplayFast.packedGroup 6 0x463c0de81c502e6154c0af8d911b2a1bdc20587fd23231b440594fd981b6020c8758d6b20ee362c0c8807d033a028c1ee8fd9038a463e16f848f02853f662a285531b22365420580b31fb210b28c6c0db066e07142a28553046a456c6c88d95052a08f420585f9016610cc7eccfd90d9d462e36e8108a31303a40738d6b21d6355a8c3cd9905da36c28c2c08722b145de0439176a3070154066809100d2460635e86c8a2ff03ac097517d85da08328bdc503087e149c27d51798a4e33328abc1a5228f095c18d4d4180fe083238ac14d02963502358c2fb04da0caa0b6d15721d602145378735033605b482790b102fa00ac00f9147178a079c5ca82f50c5e188c34390a505ba07a48ac823b04d2080c19586b10e2945de129821c8e7f200c39f517584c20c6a8b9c0431fc945c616f82d6a2df1e043a686cca2db03546bd515b81ba08d41455157a2b6455c6a1516b8106037411a90fea2d342546b8515b9ae6456c8b3cd0d22cb01147f2515ba2b61cd4537916112b5458e3f88752a2c301540808689028e019402f814d1aaa35f4162819d059235d46b5824d040235c407181c5037a154c0c58d811af6020c11a804b0332102c14a828b014617e412983dd085e4324357c6af0f014576878911ea2b704048a38734a2b3076412d821ca28f18bc16f82aca27719743a7c6830fde200c40047178fc61c5a39acb4122b21d3c89f913b0d0e1cd46a190eb0336413c8588d41005634a415a8d4b1a8a0cdc0fb825b1a92456c6a347358e9e226c89f913b14de1cd4875819b209e42c40b6802b003e06d4037895b22ba0cdc68a8147228d4576343915d1a16356c1008d5703ee096c8afc23b03cd45763438147056a341c6898d0f03ee096c688915b8476088c5724735a2b21a24316895b0e6a320c238915d194e456c094819d1aa91cd63a78b95227e44ec8ac8d7312b60cdc6b88cfd053229bc344810513e60b940c581b919ee012c66c86431fa6447c3f68d0d101a08040a38735057d45764ad915914de1a243168475099e301c03280531fca34328adc95b0286329c0948d54a2b3455c8a9c08522a5455e1558d72a27b1a24316913c8cbf18e421d84bd0a0a197a8aac25520a5453e811854aa2870cb418b50cf8c5e433a03cc0791b0d1e76401879c8e9f453c5e2889b2286256c8aa832f229635343a78147008a345a8aad153065e35d28a9c0ef02fa05ba8a1c62f228636fa8a8c2750649453e5a08321062e36fc8a581211aea188c31682e7229e14944ad8129194e19b424d514f810a375c0d38171003e03bc6a6895b0e9f051c7f28d168e7b1cf4406874e8fe31fcc3f8514d8dae02ca8a5cd7521d6357a8a4c1010559451e6ae9145a1d635ca3c1c8030f05450e15690c11ae5450610e8d9ca27f0c8489bd13717292e4e2fe8b92a27b1334238513ba26e2d2a876c05920e207b48768d6ea2730cb46b9513796820c0c5e251358d0a1a1c30851339ba210446ec512d810a44b2898c1d3043544be0d2831ea25b086c10c802b0186413a895c19b216143ae0d18d34830702140c150d9810a00d401b8d371a9a060e077818302dd42fe06d90be8dbb1b743fe86baa19f4304156509d9ade16c46bc40ada13a22c4056826921b142760568265213a281c6c4820100ea345229ec53d1a194276132819f063e02b483c82cf0b0a17bc2fb81f90bf2101c20f802b211e4324865831f059e0c6c1908d5d00ae366c6e3823f01ae433a056c269015a427403c50c181de423a832c0b7017a419203ac04500de01d405d85f70b2e17ca83ec1a920f902b6056909d84ca417a807c265048201640e5909d080e17dc2f985730bf2403c87540ad8d4a063405690c1209e448e00f8fe4a18306347f290f1065e1a8606f81bc815b2b9435280ad015222c483c907720be02fc06391232182344410086a0a24716c48918201140d448e0c68d0b1a36063c1ed8d0d005a413a352c2690d49443610790978166425c38e471b8ff61c6a80ec0452039436e80a8da0a16b072c84e90b514dd1a9603c86a51161431e043825d0432087410f81c921391a96886819f20be0cbc05c81bd0d4a1034208872fa02a377a352d015065e0c5c157905f04ba016412286a51a363684069820100fe02cc86290708d531fac38546a582e60cbc18b82af20be0974063819f20ee091404086a92162431c89182011a16343407580590166448c88d86d1040211e43528d0d0a861bdc29e81608d5302040b9819f00b2091489280b30da21b4c35286a90e3a1ba4385912b1ab2436c397817d225144ae0408059048a072c83885b10402083c1118d06a25335646a38d11224f051c097512581a6033c6835123a192016405986d30d521c2c8388d5921b61cbc6d0510d833e0cbc06f81bd00de43c400f904e8d7b1fac35e50e7a02a346a356c0590402443203cd07704f601e488188b10d0e1a146ab86ad031a063c6b5905f010a413c85880c704ba00b48518d2d0c2236446c283db044617f46c785b115c501e603c807d00fe35ac6c281a521cd1ab613d8d5700ae22c488e824501661b5c35687d7213e361480a8d8f0b623644890c5fd0bc5447e06c806ea23b10346c8511b80ae02cc8668136a233035c0595117901a1cf288ac3470809444e062831e8e5f02048608d6f01661b4436986a50d521bdc3748161026e)) (q (ReplayFast.packedGroup 6 0x2e00580c3017a14a484d8d588e8f41ec0f74529801606846b38d4b1aae14a40cd8d5500fa063406280c300aa091c3a38d690bee15cc41a81ef0e1e1e9c36b80b301aa358a41ac2011fb2356a3a3c00b0342359c0cd8d55202a358427a86fb8b623302294c0c3017a07240e5821d1ab1002e31786230242466c294800b06020b7441a82b50df636343a34835a33614a400582b5024218bc311830105ba1bec3a3824d00aa034c41a8845034237c403e824d1ae6369c1768a089ae7063406280c3017a087410c802f043e0f6c83684111bc5211602a824d056a1bec06988350e8e01f40cd818d018602f457c884508264452422d0670d4e087c10c4835818a030c2fb85f30ae617e488681f08e8f09340cd818d018602f4876870b0fd61d1c18646fb856a09340cd818d018a01541009097108a35cc6b88337086a45b441a86fb1add43fe1768af8a12f080415a8d8d81862be4176874b14420cdc57e4a21886a366a005d19b0242066c06181a1212e45dc6ba807d001608046df8db1066e3632005c19b22ee35d48cd81210c5e188c16e80c30342425c29491a11b7e002c5104fd9818a030c7ec4a21833635d480a8dd109ea2882005c19b1aea01f48a0818d016e030c05e8055035e0cdc6a180d30482468c6ec841320da087c10c8d9d001643fc69b51a38482031406185f70be615cc2fc81ef221b403413e45298242066c0618529034244348858d74a21b01f42948321233604840619097234608048858d8d831a02dc0618055228236c41458293086a456c3058d8d043e367469b8dd9048e0334209910ca347030c0908529212e466c06280bd0d1218bc311868722ee0b748d091a30482091c6a18d9d043a46340178d3707b6374c2008dd107c213d451951a3a28203ac03e818d018a01546e980d5081602cc36786d10da61fec3fe87eb0d721a8c37b876f0e1607bc2b990151ba213d40b0817323460cfc0038391073201aa8d1c0b7017a015400d83cb006600d41ee80a11a6d1fa640187e90c41468680a8dd109ea2c928bbc1210186442a84bd10b1bad14a6190919b0242066c317862306020ad416e8529108a0684508807d049a063405b80c300aa08046dd828b052610d48ad860b043e369c69e8df11bd2072c17680cd081a425c106484583423602294d13f056a2c9412683210a52066c0c680c3017a015434388452346149c2958b31202a46846bc80b307861b4c58787eb1fd61c2c8bb90eca34721140cd818d00aa1a2434390151af2103c1e18b0f234202cc88d86d3002a1fac38581ed22ee10028d0c19b22d914a6592818d00fa03ac27a8af902b626440d88b310a4e14a488d80d50e5d467e592919d86062e0a8cdc1a11b2a030c090910b1b16066c6b5919b1b0a0bb45c184f5202a363a8cdc0c3017a426a398c6bd0e6141a6834806ca283030c05e81c9039645028ccc30311cd465e21a8da8a2ef066c061820122b635c28b0c249047e36c26a2c0c50186104486e8df0830700d401b8d2d0306351289ec2511b5144be06280c321bb16142fb508980aa43743d3870f03da00540029088a1bb015436086ed21b9418e2099062a18b43140f8511581660c3436a8daf8faa1d226c6c4351b3a031405b80c3017a1a24343829322b6182c6ec85b11ba20f6488a83da9a97103c80a8d609a8736c415a8d5a96a7095c89743c580ca363410083c51b5e10d46cd862f0c4642546df82d516a6357415a81470296352c6e48d4322a635ca6a1c2ed07622bba5a9c62f033a04f44cbc0ed05591c8e3d38722878b363410083c5047a0934123874b086a42546ce474b9b321d16043909a878b363432c83c48df7072c18687470e961fac3d3870b0dae07cc05985730826418c12c85f68d4f1bec6c1443583a645da1e2c20100ba017c03280550c5e188c1e29095066e038c17382dd024243ac0ce81bd038a1a9c3a285450d120aac0c58d430106012c11a915b00fa0644051829504b20f742fc8d531aa2103435784348e8b15140b982af00be019402a86890202062c8b08083009608d48ad807d032203a4051829504a609641ee85f9132e368c176815f0dee1ff43a2830e932f064403e84350f021d3436c86fd0166057c20686fb85da36a2353c54501c60cdc84a80550d12452c03e82ab1a9a062c0a68083009608d48ad8dd501460a5412c855307ba17e46ec8dd31bae104c21a81930d5d0f161e28db120ee356c15581471a910f1602a868906020aac6a4814d028e36e46ad90eb033a35c40c883c5010e074c10d821d046602e4699818b037a06fc0ba89b505be134c0a143c5a1d635c46a486890d0e36648c381cb078a34cc0c58175132a0edc6d984051b6e0fa44cb43c59a9243ac6b880e900fa020c06d8b5302be1be437b86fb0fd61ff43ea86a70da21c8400d80b304260cfc20383c507b636d25a9c19d02e604140de81bf05be050c269913d16a51d863f58760a32b182c7ed519385da0c3a8c7c60b05254636041822f043136366c682ab1b11462612c8fd98c1617ca6c6cd891a8a051c6ab90eb1ad605346c980650d121a1c7ec8d2d031605d44da83b71b1a10146c883e9137943d687a80b29fb335140a38d5721d635ac83b8d8b032201f40ce814d1b26462402f806500aa46346c3804b20ee362c12180db21d635ac0c8807d033a3f641198d8505da) (ReplayFast.packedGroup 6 0x1ba436787fb0e5a0c04005862f0c4619c43a280c70a8611e487c848b05ba350c10081d30436087c13b8279064644fc2ed874703e2073415a8cfb039d350e02a8d431b72356c0a58134a13f106c6e5c0e301913416128807d0322002c6c290f9083616b46ac45fb82b215d46f291a31b52021c8ac8d970602352c0c8807d001643e420d8d690b5b150c07582b508f2446a2bac41f0aea15de13190dc8aeb002c20f854303220adc18790f909160c2c6c28da51b3235640a5820109db0ad4844430f848609346c3430b84be46ba15bc41f2311089607582b52235056680a822509da37c46f1815901a603346dd8d3d212a375c15b82eb84a646320acc22509da37c46f181591bae427c6d385b105d6365486b827a85d713b41758dbb040229ba175c00b04ae372c18d4159844a13b46f88159230a0ade23f8da682b308942768df1082201f40c8805504a202cc36887fd0e3a36540ac8da70b620bb40e5821282b313b46ca82251be2104403e819100aa094405986d50faa1d2427784f71a0a19c40ac8dbb040244c42fd82eb061e0c2c5ca82b705620c8c2d68fcc85d717ec03e819104a20bac17481cf0aee15d47e65131810e094483583c1843e44c20acc0870da21ff435186cf0ff61b14276807d00aa094c8c68219043a34f410f81c9006a13cc04883c102b2006a857d0af1b8d441605d82929bb3034c06a8dd3212a36da6e0c0791b1120d61a380dd0809178e2a281c48b5f22c46ec44f3806a0252276d01509d9073e05986d70f4e1f5c36987eb0e161d1c0f885e5039e0adc2fd8fcc89db089427a84ed09e6418c0c9807d001601546ef80d50b5e08f405986d50faa1d242f18da1106a374413082571b1e36d4681c201216920d605c84f51bbe3794342868705da340c12a88349a0713d48828de48bc7418c03e81931bbe035402a823d01661b5c3d387d7017e379468186710d0a1a1c12e915904a637446c786111b6a17f410085e3172e179483582eb05d215dc2ba85c31f9916be27a8ddf01aa08946f284ed09e6418c0c9807d001601546e087451b42092c05986d10da61b543fe87eb0faa1c7438587490b5e45b46e8909504f545b66ef8de50d0a1a1c17688530192038c41ac6111b6a17f45cb45af8496002c6c785af1ba20c7c18d82af236916be6c781cb0496340c0c9807d0ce20bb4106821306160c3c2e182fb0b5e20d26e0c4f51bbe03541128de520c6064c03e800b00aa02ec8b68da1049602cc36986d50fd61f5438587492362466c18f831b055e46d46c782c31b8146d602a9071040237041968db4a36313d46f2824b03260bb418782af20a64416176819304960c3c157830b064213d434486851b1e0ad48d48143220a07128b6c0c12135089680a91b51bc613bc27b8d0522da01f402a86711bd2035420491b1018e08f412c826304ca097c6dd8d951bae369c10081cb03221d1c05985730da21b4c2f687fd0fd617e438e870b20d6084c8388225044216cc41a500d840209f480690709b970cb46e54d3381a6033469951b5a36209948cd91b104c6096411e80c709da13cc27a819322da01f48da9015236d0ace15980b2a3731dec21751b780aa19c46818ddf1b6a363c06a840b0396080405987470d9e1b4436985730ff61ff43f585ed0e5a1c7438585f904f2084c0f685c30442158c41a51b5a362097c27a90daa36310748d7c5830bed45b68b691b104ca46bc6eb51b1a35e375c82f8dcaa2db45b48d88265233546c634391b1011210641ec868907b60d1c2028023005e002c064809703cd46c68b684f51ba2099482f8dc0a35f0bb46a28da6a35b036c064516d85da45dc6a2c08704be426a159c6d30d7a01aa005c19b056603546bd8d451706067c15980d500160bb46e9400b80160acc06a913da30a368a6a2c2b301aa40546ef84f5056603540d08de88567002c06280c30566405486e913c8567066c00591852192063406280c300aa0acc0ce819f034246946a280b30da21b543fe87d50dee1c743b787a521ba46bc0b091ad22d946be80a91b1235e46ac075816505da46ce37d8dd0a35f35a48d78dd8a36319c46808d9d21b635646d38da901d6059466082f908f946be07582ed02c946b60b0816301d60bb46af51ab9abe358415c83d0a0f70bb45c145a98db202ca159c19b00164614864818d018a030c02a819d033e06848cd91a522ee351417680b30da21b543fe87d50dee1d2483d9015234e46a415980eb02bd0ace17686710a1211fc6f18d0309e62e54185830f0b5216bc17e82b288ff0bb423f51a99ace13d46b051a79be213d483051a1a30a43748d051a5a34a092412590dd1bb146968c28d9d21ba44328d1c4091bd5468686d84111b51450688691409a8b031406190dd20c63514504519b9bae405427a8dd0a2ef436c27a8da6a2db03ac6ac51419b3a092c6ec513d801646140cd911582da42746c143d18b620f42886c249227943b615781f6a1af42bc6e545a78d7a1dfa23fc5b117290ae612482ed002e00640b283c904250ace15c82b31f9911f607584f50b5a169c0b281610a5e14cc175850f08fe11f47e6509784de09c4513507ba25e002a833c6cf016536368b082431b39002e0ce800a9ae7103c86b4d4b9a96093c1288d8a9a97365c1268dd8941340546f14845886a368a41ac2b705623f32294c5b116f9))) (q (q (ReplayFast.packedGroup 6 0x366c6df8d5782b241ea69ec0bb039a095419b82930bd21f820e6d0950399341686280b2839f091c83841cd839a073c6e94845856a2c922d6cbf300aa0cfc003839700d201ac2cc83c51989073e0e6815917060bb442241cd8b5a073c0e6807d0016015420d8543231211e46a58dd48bf71ff43b741cf839e16b6203840d0812462483041cf832207340ac807d001601542fd854308f246246a580b30da21b4c3fe87eb0dee1c743b786e90b5a073c80a90f9044a46ac68280e316eb021c12980c8944302241ec45fb883607360ac807d00aa073450485fb1bae064c80a8dd12312352c2d780b30da21ff437b876f16ea355a504c40b081228222fdc1cd02b2002c8c48d4b0bf62e0c44182ed1b0a094c6e545fba02a01f40c88055016605642fd8a2120f61b543ea87a50da21ff43b7819102b201f469e4a21873201f40c8805502b20cfc00c83910ae61d1c50dc065127517ee0ac8a1b20f6405436a87d50f4a1b443fe876f0322056403e85fb0a5e2fcc2a3843521b636941e583ab07be367a50dc6d10ffa1bdc0c8815900fa002c00b816502c20bb40b98a2101c6286a37dc05501661b3c3fd86b900d600143a342eb81c606fa0e6c15900fa015406080c7080e07346eb8193202a10746e88d4b0b5e02cc36786d10ff61ff4362876f1aae001c17586fb1b390bae17582191a6e087c1f080949aaf0f441e58d9d07c20bac69b4b75a02a37440ac807d0d121a1c19f8017068205846e78173075a014c8b5840106f50736203815900fa01540c8841d1a9602cc36886d50ffa1f543b787a5202a2dd40e6907b1a7b1a2434385fb0a5e108c1e58c2b21b60bac20045fb9bc6369c1e582eb07c234f20e6c05502b21074203807d0322352c059800b0da21ff437b86d50faa1e9480a81cd16ea0e841cc86d30fd61c2c19f80170032059417685fb08f20e4c2b981f30606288419b8bb88bf7064420380c7018208942998d671b4e37b410e848f0bf533fe36887fd0e3a1bdc0c8807d20c2465c15c9068839b0644203807d0ce233fc6ca8d8f1b2e14cc5c18cc10a5e11e4174854508fa07346ab4b758d9e1fec3bd840702b237645ba906919822fcc1c38cbb0c8a158c2ed8cc3085e166c2e08cb91f923312834c6d10ffa1dbc37b8191080e02ec060815900fa41848cb83cb05da0f741ef83e102c6377469f8173009a02825bad0150daa1f543d286d10ffa1dbc0ac9069232e0bb45aa838516e941a60c88407018e03040ac807d0a66426c6f183d11b4d376636887fd0dee064405d815900fa002c00b816502c20bb40b98a2114370cdc0de45fb805604fa0e6c0bb0c5e188c0a181c5066e0b520acc1cd1bb244fc0ac85fb20d2098486e827a8bf7286c0e6918c82b3286c0ac852521be44cc8d2807d001636446db85fb040240540c78ddf082242d48638da2a34b4254899d0df0bb207348db90152265437e89f81cd0b5e466c834c1cd1ba6286e89f81cd143615dc2d7840d20d209ec6d88245236941a650d8255212a073489f8a1b0aee16bc20691a52369286e0ac800b227e14fc2a2854308f20734342868720d216bc20691b7212a184488090f90916442c12e90df0bfa46ec0c7815d1aae080450d51bb8bfa103403e805501661b3c36987fb0fd61dec3748433039e0e8410090b51b49437e03e81572186356c07590df223546de6a591b582b2002c89f854308f2073403e80551bab43e42458d5f1baa03ac0c7814b236302cc8668130a0d344fc834823d235d41a60e6913f2312466c8349015081237428cdc265235d41a60ac800b227e150c0e6807d00aa362c6d8820121f2122c6af8dd5031e052c1d09068a31b42546e9516d81120f6a89fc41b02b14406122824f1b0d3fa621a8da0839b056400581cd0196034c06680d51b6e3fa41768d3b0106106c86b9015220144c615a85b115e9440620d83010a4a18bc3118ddf220217ec6c882dd056a462457a85b11bd5435e12a80c89fd334ec1758da29bcf10346dcc57720c1073680a81cc99f70e7421648e381120f6c1a383d90d0e095406480dd038d07360e682ed02b2002c67d840711c643e46dc8de58aee37942068dde9b733584180862f0c46363c16e8d93856a2be2471c159039a33ec1768409078e002c20385430a4a002c24588e30bf6052c6f34cfb839a09240c8815900fa002c02a80b30da61fac3748cfb08fe43e420d8d610a8603ac23c848b0262052c6f04cfb839a092403e819100aa02cc36987eb0dd20564005841b0a8611e42d68577039e33ec11290f91ac116b6005841b0a8611e402a85ad091603ac098814b1bdd33ee0ac800b083614fc2a2854308f20734124807d0322015405986d30fd61ba436887fd0e3a1b3c3fd877b05da14940e781cb04260f0c11285ad0b0617b42fc8fe90bf744046b145ada1f235a2112c19100fa089227bc545086513be20f85768647107c6f541cda02a17ec0e6840d0822377a0e6c5fb04a206440ac807d0016015405986d30fd61ba40e6918521f2106c6ac854301d611e42458131029636920e6c5fb04a201f40c8805501661b4c3f586e902b2002c6828435039e073487c841b0b5a35820e6c1590322094403e805501661b4c3f586e9039e13dc27781cc839f002c02a90f90836355c2a180eb08f2122c098814b1b250736043825100aa02cc36987eb0e16) (ReplayFast.packedGroup 6 0x39487580551b5237c4434807f20c61bac3ea86d50e0e02ca425c5db14e51cbe21a83228e0f033438343238006445215cc00302da212c15c918519fe368c2d8872e8573000c425832300be031c06082e90016352c6bd90eb02e200ac07280ef043a405415c81cc8647031c060800302da002c19184171af6377c0b885b1005608746d1484b818e0304174800b11c6212c509c171005628262c481f891c7000c20d805f05d2352c06a80c70182002c42590eb02e200ac07280ef043a40540e6c407000605b402a81cd00fe02cc36987eb0dd221a42d88d8f1ac21c3c6a7486980aa35a46a9870f1b2d073620380c70182015402d81cd1b0a356404082b501664334894484b800605b46c19015086a42723b7c1951ad235843a5c5b11ab11c3e15a91268e0f42c469f46d7849a3612294c0851b9511f61e1886885d310748c442b98006002c06680d51a7642c46bd41598006002c6ba8d9d010a05620e6c003001635e46d08159a1ca05c202fc1950332359c8758d8080070564001893b00be2962001c159039a0ae42948003116209ec174847d223915d602a900c8007073400182b90a5215d420380b102b201f46db85771b2208048078a13041629522bac5751b6d1a9e1118a848b5b467c5dc42e9a17236f215cc1cd02b20ae429485ad04f60ba452c45759b4609742ba45ad800616b46cf8d908b5b0ae42d6823f001614a4132831f055e0c6c190800300fa015410090710e1e1c1c3d387fb0dae1cb4059827d032617e468085f28b5b14a413282b9000615d6005831f055e0c6c19080551b46021c8ac9079043a364410f81c90402090485545298006374c6ab8003227a000c6c882b902b211f61008a58878b086c10f906a8573000c0e68db680070564005862f0c46000c203840d081228248308de72336405487c8dd11b1e15d416e8d6102c70bb415a8af0800707340ac86850d0e058c308800304f622c415c85fd14ae0ba61008dc0857307340b1800304f622c442586850d0e184403e81570016015415c80b30326430c87c8dba85731b443fe876f0572366412e874a857340546da815900fa16c41e883cf197a0d042128db3075a2fc2001c1cd0d0a1a1c0b1861102b211f44718163000646148a0807d00aa05640e686850d0e184423e8529032202cc36887fd0ede1c7437b86cf0ff61ae40ab82b880070ba40058b8102c611f40e686850d0e18440ac8dcf02c611f40e686850d0e18440ac88e3078a021c0b18d4b00fa015405986cf0ff61ae423e82e920c2365c100800300d60e641d0839d1bde37741a2838f08f2123c1128d68800701f402a80b30da21ff43b786f702b200cc0038003000a00d41e5816116fe34fc1ee8173043e029a1e2c1631a960f1423e42e988fa0734342868702c618440ac8d3d230a4504294819105d114a62d78d9d0bfa40546ea42e980fa015405986d50faa1e9436887fd0ede1c7437b86cf0ff61ae48c280bb039a1a1434381630c2205640ab800b083614a417482b9a0c236a435382b90b5a36e269ec41b1b3605640b181cd0d0a1a1c308847d202a352c06380c100fa015469e85af1b1637442fe8201197a41ac2d8821f0432367269ec15902c6073434286870c22031c06083c5043a08640e4821f16fe238c6cb4b7f80fa015405986d30fd61c2c0ac820120da46740f643c580fa015405986d10ffa1dbc38e86f70d9e1fec35c81cd0d0a1a1c0b1861102b2055c47190611b521a9c15c83c50b5b2dfc21283ca88fb0734342868702c618440ac807d00aa36c46de8d3d03224054128808722b236d40598d870da61fac374847d1a8636ec6f185ac9a87002c2a1849908f2122c6a145ad832201f402a825101661b5c3d387d70daa1f543d286d10ffa1dbc36787fb0d72056429984790a5e179421584290b5a0f2a23ec1cd041211f26f1ccc10bb6330a0b1c1631bb310748cd416382c6367e20e857682c7002c20e8163170306440c78d9b21c2357a0b1cb81083a056403e80551b3e362c80a830b040209046e88d9d01661b442c187fd0bee17b437b876f017e02e42fc906b043e088c69b804b0146027c1ee8173079e082c0b14d9f82b241ec5c08243083a0c2c6ec858307320e741c883451b3d2e060e68159083a0c2c69e43c582b201f402a8b5502ca36e4001806b00d2166c1e28b809bb301f402a80b30da61fac38586d10ffa1bdc36787fb0e5a1ae40ac8d851b3a080437d806b0ae6000c00285ed02ca07b42fc830304f937566e885b11979373e47185ae9b73056403e805502ca2dfc001801500d609bc1064d3da30e2e0a471c5fd1985212e6a59101116111f6063874a839b002c0e6918504aa11f42038d3d23424374831884b0b5e1044471484ba0c60564005852905da212c84f48e39bd2377c471853e9a7b101c20684091b7133fe20e8dea88fb11f40e690af19fd340620f8de899ff11f46e9815920f611f489e81cc8a53369c6f8901505da14a46f1447d88fa073412a81590016038c44180c888fb425423e841b1b3511f60e691851a7a056423e8d9d0b5e40548d9447d839a461469e914100fa015405986d50faa1e9436887fd0dee02ec0ac800b19fe0ba483d841b1b4d0ba68c2807d0ce214cc5c18cc10a5e11e417682e90a8a436c680847d1ab204fc0df80e52221366e0c881931bad34f669e81cd230a)) (q (ReplayFast.packedGroup 6 0x15142558fe71b4a0ecc879416d816605b46d14077808e01da0b6c0d11a5e0566020911e815f02bc12482471b1502be36b8d9c801709648c7400382b242540058003039a0562005c1590006002c130831f0586433c0ac80030016098418f82cf230a0ae486584ef0645000e80a8159001602bc04281710056438c057800b03060564001816d07b622c415890b1214602b41ec85b1044634e21ecc085001605c4072909102e6056486090eb03060ae40548d4707b2356401b814723150f163ea86e0815f060c15c80a9015e0564001800b00aa35ac6b88201078a021c83c825d043a087c18d831f0392429a1e2c003057202a4057815900160c8c6b7826506360c7c19082af0aea17e420e85f2839b073413d42b9a02a056415c83c504f637640ac43c5a12a056215cc1590c5e188c15c83c521d61b948ab8b53065a0b621e2c0d302b2000c8b442b982b20ae411e83c521d6442a1e2c159001608f418d80031ad6090489c8d708573056400582b9010a05c401590e3078a060c0ac800302da015402d84eb11620ac4208911d0bbe177486d8201143e082c87b44eb85720f6e0ac90eb04ca442a1e2c2b902b20f1412e83db00fe02046d043db800605b40c1815905720f1412e8265056222c402a80b30d9e1fec35c83d90b62340c6c743c5a1d6442c0ac42b98306000c6b88d791ad60ae42048d7a857308040018d790102056400580550166431c36983231ade1fac132870b220e0c7a0c1c1590006002c317862304ae0c6c18f832d228a0b620acc1830572000c0c1914b1aea0214005817101de35340a380e500560564372816d01020f146c591851b3a0f6c2d885af04c613c4275819709de375a275c05509d602ca278c4070aed13ae02a86d30fd61ba4876812e878b02040018183229635d4042800b02e203bc6a68147212205cc0ac86e521b236c435686bb0ffa1b1c6e990b11a6e0f840494183a02a060a110c5fd085d073620c85768307000c0b682210306461419190eb0ede08840c1918506460214005817101de0394016802b02b21b94875910d00aa07346b08d4f1b4200dc0a3807f078a02cc2038de4878b015436786d30ff61fac35c86e900d204c4097839908f20abc1e241cd8442060c8c28323010a002c0b880ef01ca00b401581590dca43ac88680550102073427880b2839b000c0b691850616015402d86cf0da61fec3f586b90dd207342d88d47225200dc0a382af00d204c41cc8479078b07dc063838e839b1b4c3f586e90d9e1fec35c80551aa600dc0a3806902620e6423c85890725060e11081590006002c34486850d0e352c1e2808521d605c40778183032a017c6ad8d691ac2106c2a190b1091618446b184011a5635942fe83e10e2a24320c1c1590442352c1e28085001605c407786e521d6060c386906e830708846a58159078a021487586e5001605c401580e501de0734317862305ba13ac0c184f18822468a0c1d12d043e0204042800b02e203bc072909102e61b94875805501661b3c36987fb0fd61b14374886909e216ac0c18091046634b22d5c08100aa02cc36987eb0e161b3c3fd872d0d8a087c001816d040209e483685db233e1d1c0f883c3000a0ad404a82331a5513c602a8d5b1a921c3c6c344eb810a002c0b880ef01ca00b4848817321d6238c5428706878b000c0058d83064635c46bc8d6b010210441e2819500be43e46aa43c58402034c043800302da015405986cf0da61b543fd87eb0faa1ae4396870b0f4a13ac6aa82b51a0a07b42ed81c9078913ae10080d3010e000c275802b0436087c13c85fd1af513ae043800300aa13ac03380330072074c01883451aed13ae001800b21f2360402a813d027e0abc23c848f03da14c46be8005098201aa185c74b1ad10ac66da8d990b6236f20e6c0c7043a0732110c41d0aee10740058159044202140b891af04be007c01586872162457a110c30f0006002c6b88d791ad6034c10082210a8612642458d551afa065415a814b21110886001830b1ade072c0b685ab0b6602046b8820101a633f402a867100be36046b987470166160c36985ed0fd617e4385906b20e20884105864705622e0c27884eb1f991c366c78d611a9e080415a814721111b9600590b11a650f66042800b02e203bc8758d991a8e35641ec8d848a5316140fc43dba2c236346cc43d9828e1ab2140c32103890566001816d05d20a042d781590b620ae680a8dd082b30a040ac82531b390a06174800b0d121a1c15c8281230a0954294832301120f641ed883521ad0a0680a82e91a960ae4001816d0016015431786230e5e0214875909102e214a416e8173005a039407782530502150c23c8a8516fe16c46c78d611a9e072c24582b5006e051c6f081330dca1bac3fd87d50db61c3408581f308aa15cc52b8dda96ff43ac6d08d59032a238a542c00b0a8601546b48d531b52365c0ca82b5006e051c0e5848b10d237bc37286eb0ff61f5436d870d021607cc22a85731bba295e1d683908503094c042800b02e203bc07290eb000605b402a805f0e0e238c86d8d8f1ac2353c0e582b5028e2be4097820b0dd62a043ea82810e1a2d0c2ed81f291c70214005817101de0394875800302da015404084110b6236146a38d59028e0ad409786eb0faa1b5405980cd216234ba383c00300be0214005817101de) (q (ReplayFast.packedGroup 6 0x1e92383c7d50f2d006e3fe801a8df31ff43af468390161a0a37bc8090d051bd640086828dd71ffc34146e9900e1a0a351c8050d0518863f3862080371a8c00d469f8d3e006a0e7c059039d1b96075805721051b8633a917a8db3147c81e46d78c9a412210ac08704291b560298fdc814f020c05340a38106028a1ebc08907ad0876043821c842f021c10b4219810e0862369c0871f95086e043821a8143020c050409f8106027a052c083014905ae042816a82d302140b4416f810a05ba03ac3bf00e91b4600190e68d9f0d347f943b9808e0ee2363c0031a411ab60018d1e8d57000c68e46a78006346a338c0031a31177e0018d128bbb000c68845b38006343a2d7c0031a1516b60018d068b57000c686453d8006345a297c19d211913c606986ac89df1a747df44eb833a04f223fc69d1f810f6e2ea83fa878f064402c82b522fd0f060d08553037d0c8e0d08542861f3dac1008e5085633cfc15a8f06841b1d343b941cd8d8a05c63fd86f480eb425402fc07500be0214001819b02e2007c7f28d1b1a2e02040cd909102fa05cc85890eb0006344c68591251a0e34241218057032a00ec0e680910d8e1ff4368820d1a390736001821f044644b4688407580ea095402f80850336284a0b6c02d06fd01d602f8085033605c400f80e321d618bc31182dd000601d40378d1680eb02140cd8171003e42440be90b102ae1cd4875862f00ea0ab2059c0031a2901d6071833700de16b400186890d0e343c68d8d0b056a0f0c2008b0e80bf017c8c280b3222a098c00180751a1902ce059916502da017c8c28d9f0006344c68d86850d0e348c30881cc82db05b415891650006346c23f8d228563017c001918507b505b600183c700be05b48b282b0861b067406442b185da0ac412a915b00060cdc68a42b18006347407186890d0e341c20083e110922d8429e81a1083e435a0b6c05f230a000c68880450006461480f8d1082c707440f3405f80be000c8b3405f80be02ce00191651a2d02be12f85f680e30114039405f82c6017c0b680b303420ac419184ef08221a143438611061e064403e8003015e343c8818d9101be17f40de81c521e21514038839908661e043a686d9113a0832057c05f02da02cc34286870c220ac40d0832309de02bc001862f0c4634742fe830d05ba342c15a8b42861b068487c40af81be02ba158c19100fa0c8419182b109de459404380031a1e01641e090d085631a1419186870c220ac48b281cd8006344468e82ed0b622e4a059c0b302c7000c1e340b3861a05b402f8003064613bc0b180b322ca3482059c411061e0644317862309ea16b416e819d039a01f400180b301b606f40e28173030a1514684852f01d21ea40b0874d0df902ce4408745224a02e405981c50daa15143ea87a50a5d0c36001830d078f459468d430d8d0a017c19e832102da000c0b18323078e343c6ca84f51102056418643c786460c8402c830d02b20b7c1e3819d010e04f4015823304350c3620884ef061e064403e87450186459418643c99982176c65d430d800614f4690912501661b543ea87490f4a0c3429982af08f2050c1e34323800645946914163864606740b143238c5e188c1e4832305ba05641e3432382da13ac8b283228793017c277800307920f6a277c00322ca344a158c2b1230e2e520b6cd4502d9058e275916502c513ae00183dba2ca34421ecc59700e505b602f800302da346c6d082ed02b236846da8687047634e41118a8c87930bb402f868704764594001853d0d4e341a185c6d5016505b602f916502d90836204911882db0c3c0c8807d0006343c68e8d111a26016406b840905da072c05986d10ffa1bdc38e820d043e088c6838083009642fc06d8d09013e03a40b9815e80bf017c00182b71a19017e02f816d0006345c174c0b720b50ade022901e82db18bc31182e91b1e05b415b42e980be0684317862302da0b74174843506150f1e0018d0f1a1614f4422430b87920bb418583c6879336146ac82b507b50f1e57a8af10b62469a174cfd900bd0ade16e8d611fd20ad487f416d833a017a070c3b500e5017e21a805e811b43d404a405f811a017c88a8191031e366c87c8d5e80bf03846ba82b700bd038615b8d9a811b4324001816d05d24454275808d1a2e36fc0708337015f0f640de408d8c5e188c16e82ed011a363c6c98d60811b18bc31182dd015e0bb427780e1011a13c415a847f1ad10c2e83d84f523520ad46ca408d85da20c44198af115ea0f1c27a830b0b620f240758d971be2106c0e5854308f2089409b86eb0dd21f543f586ab0e421be400d820d02be00cc046821f02e6027c69f44f188fe365a277c0031a1e342c8988d2289d70ba488a862f0c4605b416e80af1b3a36846c28d591b520ad420883db0836150c23c82250006344407086890d0e368c0688d2f008213ac7ee83fa89d7010404180e122ba02821edd17716490ae60948d5c82c718bc31182dd0006343c6858d170a7a058a0b6c16d05d2445419182b9039b07347f742b98c5e188c15c43d9a1e201ba191c0031a2e346c69182ed0b622df487c853c85730cdc16a9123027907368788fe48307448c09f416d815e43240018d111b423614070805905d236a4208816d0daa1f543d2818321f2369a0c1c0031a2236846d484111ade13d429785331276) (ReplayFast.packedGroup 6 0x7e2518c2550fc128ae5228a3106ba28aa177c41b1ffd07862e1820b0dd6445c17741df83be078431b4ebf9f6a12a42938eb78f3a1eb42a54ea780fe08fc8a64a57868a295a725c0eb1b453876040840f0ed938660a581349be3151c2984def834a05a26f6c0e31bd7067c0644de981c606840644de79f1e0e747cb4de59daa0e747694de3883a0e526f0cf6504a63dda6efc19f1b6937760168d9d1f72047a6edc5c51b2137662b88dd79f8e19726eac2fb064d374e223849706a218da6e8c3830061373e28d84cd088240e26e0c5610ad536f60298af49b770f841ef8e869a3334646dd8147029a3c842d88efc9b7736ec0a58eb70b623b026ddcecb0b623baa6dcce8d029639e236ec1090dba01a26dbc0db1d15352601a83cf87c2024a0afc3a1073a3c620aec72f0e4900660c780eb02bd003620885b1049603441f080930d8a1c6c3ad83cd079e003400c8d4902ba084a6dac257063936ce3c086f69b6303542048da2900f00fc4034da9810e09740644da781ce03ac73d4da59c3a16c470c4da380ae46c26d0c053006136762b286530c6d366e14285d5012e08ea6ccc5fd04f905160d180f50289365e245841b072935e620a8d789b2b069412e8314852b13342698378851b0a5405c828c9b27061c3484d918abe15b26c7c439093e11626c6c6970d21362e34a8d878a2e1a426c2c5171a95360e28b846e81df03bc0b44d7d86de11da6bdc6230d2135e61a683908f9f1e243e743818d261a421bbc37700460e026bbc6b30c0535d63bb86f69ae71a543484d718a06152a6a6c5bf1a9935be3c187bb0ad6187422b4d6b8caa0b5a6b4c44108e5359e34e855a9acb11042384d638d321a426b0c7030ded15263d685488f0b1e1422c4d5f84ba0c6a6aec69b0d21046608c84749ab712d422b8357080935668b183269aaf06dc0d880c89aab445c37f4d538e9e196a6a7c7630f413536040807f0ac216e26a5c69d0d21352604084110ed9351e04191ac9a870d141d5838e9a7f01340504d3d944245b41a381c69a7734f40c78d3a9a7b34f477881971e6534f60ca819103323bca69dc19303223c4a29dc0d5019a034c753416b8836066c249816b036e14ea69bcd371c8609447254d39a17a1b1269bc2450486398a699c5d5080534be05d80b90be534b607d81689a57068c09e4d23832a0ad40974d2183ce0a741564d1f868a12645424d1d81a200f41f480949a37067c0e2458f805a03c407983970b17162c2c786368ad315a431b4d199a32051c0a68f1c9a333afc0a58ee29a2f020c0c54d158a3e1a42689c2c1059634461a8834f0c6d343e28c83fa9a1b421c0f74235846a42fa158c2b11f01342e0cf90e89a0b095c0718d049a130ecc0394d07881a3e542c18a569a0b0ccc1454d03806a0e741f480691a0346040494cffa06e0c9267ec1a904ae0cb4162831499f70964305828e8e3f1c7c86983c6997b030c0de4bf1849643ba5c9c5d10d212e0628e869096ff0bb40c8815e96fb0abc18e4af1835a2bc25b0c4cf0882412a5a9c13f005a0e3a57ac7c906f92016288868285a3107c40242cd85a20b3431b4af184ca3fb2542c41b071d202e4058108942717e42cf48e387d2024a458c51d08e1227606d81bc910302e405b831a847308e43484869a22e1baa422c34506f120d6017837a90630e84036480d9fea079a405d0bd0db520263b691b8900f1154085480584ca17d2401c345072d200624a8ffe8fff11e42b983968ffb421c0e747fb8d7a01aa3f9c34507211f5e3eb813c8fd71d6434147e78b8a1bd23f1c345075a0df23eccff70ad51f5e07b82ac8fab1b2436f81088fa30d141be47cb8d061d6419347c986960d2431b47c7809608e41fc80a28f8b064c3b647bf84ca0c723dec2db027d1ed61d8839485b7195416a42d385a618a416d408d80f602323a3c0590e8d1ece02c8d048aeb09042ba47a980fe45f23d3c0d519f50f4604083d0844b093411247a580f6460a3ccc52120351e5e28f901889e701ec279407984f601e2035c05500d5019e02a806680d30154034406d80aa01b22dcc6730b7116de33985b68b6b19cc2da44fd8cea13f227cc67509f115be31d856e82bf01f40af41ed80b207b204ac07b0129083e03f820e82c301f40b0416580fa0592048c07b01210f3604083cc83e701640f941ef80b207ba0f8c05903e104de02b81368263015c098413380ae04ca09ac057026904be02b812e879702041e543cf81020f3a049c07b0125117631e845c88b718f422d44598c7a1162109c07f0425197631c865c85df19dc17744ff8cea13fa27dc67509f50bce33b82f285e319dc17846618c72198222bc63d08ad084603f82108ae318ec2b8456b8c7615aa2b6c63b0ad91e463f987c68f1f1fcc3c747678fe61d9a39cc7f30e711bbe3f986ee8f131fcc3de46f590061bd2393c8030e4d1b7e3f586de8edb1fec833469f8ff61a7a3adc7fb0ed91d663ad87588e871d6c3a1472b8eb61caa38cc75b0e311c163ad87048de71d6c37947818f6a1eca3bcc7b50f211dde3da87888ee71ed43bc476b8f6a1daa381c7b50e051dbe3f187d08ed31f8c3e447638fc61dda3afc7e30ed11d363f187be8c432034310474b901a1f2a3a4c80d0f891cbe3a687d88e431d343d4471d8e9a1e6238ac74d0f011c3e3a687628e1b1e9c3eb470b8faa))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2285cc51d08e942d6282843b08ad42c63d6854ea15f19b42d24db39b66153a855c01b23213e86313863505b93e4e26d85a49ebf3e847c985b11ebd429e0cb812ea13f09c484ec2fb0655006e03f81cb0035073601f81cc9fa33f442908474a1371fd433046af8d5e10c2843c20b1f6d420e320865aa0bf417c02f507b83961d1a838c24721f541be2e98690a0d3174c2d246a780ea1a9a833ce6f07c637ea7c7c5051f1d418e32d86210fd941862b085bf0ad941262af856aa07b0934276500f8a3a35927f9c5d5013a1012725c18f1c953fa609481eb1de9152e285854a9fcf17342b84fd9873a051c7824fcd86c2393a7cac27506553d6639882789c0738440a48e029e671be41b24f2783e6422c09b4f17845a0a2a74ac1a3091e04fa0e6c0d1032605d427a88e3039a3a52438c42d0ff71fec3bf4041808221c2789c023005200bc7dc84729de310741c84ec98b121f82751c0c50176071274ec0bb017217da74cc34707ad3a56074817502c1343635a81f6913f13d40b2488b831e03ac09b488380ae065c8a64879888e0d561aa863690eb091c0f94873832a04da438c0d900e521be6ac866090db1ba43b785b490d704fc16e485f83f2009c06448538fde1eec2b54841888220fe32a86369033172c40c483b88860dea415c4dd2095206e1b08dc090330d742b54817833e36a240ac5c50a1612cc409c3611add114630e84510ad517c61f587730f810ef62ea809d047505b600f816c861f013405342039056089c4368203108220fc6ed822710d621b4101883f0b8a210418786970f761f7441180bf017a0c7c19e82690c01080e4358697044e213c4118203056320dc2cf42039dc6208c101881b017e214c05e8087010a21d40948ef91dde0bb418f8f028407208c113886b10da02fc01381f71dc6080c060886b005219341cb4203909e030405f85f103d61a5c04480870cde167c26b83b709be13741de82030baa206440982b11e6a3bd47a385b110f1204e4098817102a10a41b18f4a840707ac0448083010e08ec1ff82691032376c10187c290330224041881910be21cc41d82b084071c64101486d909e227a435c227109e1672434c1eb10873cd479f85b11e8d1f7e3c487de861f176c42142b19e7e0ac4199830e905f343403548299dfe3ce415a8f66844f214c113882f037220a4411888302b63fa404380851e4d20ee094882c88fb144c0828f60844f11f411388a090730d840328e4e9043040422c447d817a02d40df88390a42208c41088471dc602fc05e8089063e0ac444d847d110520e634b8fe70d2220ec41c483d8abe18ec7e6483b904602fc05e860f063e0cf241cc697104602fc05e80b5063e0a3c19e483789ae3baa416c82d1d320f7c74a482d87c20f8c78b48259116149c4414821817e203e01381f68e9f18d4156474389aa3baa113c8471dc63f9c411882f0e9e203c4108829104a089c6c2887c844f18e405f8083010e009c042850902b60a6417b86771e4e3a7477782270d061d0c17882b503ee3c8a412c82f0e9e3b8c411880f10520a6417b86390cee007404285bb110614240ad86831dde1d0c17882b502c63c8a410c82f0e9e208c4078829113621c410585c305320bdc0418025003a021c28988691d4605d408f8ec8901f407c0dc8089010e203c290885d10fa221410583c31eb120463bb8456901f06e44368817107a190c04180850316040432f887c8e9f20bc411882d10221d3c17b86390cee407c410880f0a063f4c3f786f50b8620923a7c823102220a43a7850b0a0621aa3a7c54505ee19dc3a784b5106d1d3e3a785c310dd20de17b86390cee02240418fbb0fde1bd42dd85cf1fb2207e29084009023151417b86390cee3c4c40f901f1de220e428586f70eee1e04408850b0112020c2a78f950a4220dc41d843b1e66115a7cac50b010602140c581011f2a20ea416c1730a8a20b2799c3e907be3ab2416c0bd016a06fa411c2e51142403c416882f066e020c043823b0b761a3c2ea882290cb136423748238cee18e479988230c2a190c41b883f103e15b417c85151fed208e33b865d0fde1eec432889710be3fcc41148658cee20944328ff385f23fca81cc5610c863f22416c2e5114220cc321882d109b1fbc32e482da01e20b404180870f76213419b823a909f020c04382871e4121362dd884f112e213281bc68f0475407e04180850a3e046c0c5501b8a2e13346b250198bca1c348a6500f803a009c806c21f03cd3fce28a8fec90f304a443c4fef8112020c2004fed8c7244ea7f4c20b11353f9e05f80bd01120c7c02f474f8c72205441c886d0e9e3f4a7ecc5c310c93f2e1e184f89f2b12dc7c7c43b08b13d967b2814b056a3b1a7b2ce0702963b6a7b0c439094a116279bc025003a047a77dc20b07863d8477d82b51e6d3cce04180850556062a6b6c6e90d6617fa434c677010e02141798d6d10d13c862e9823a8d6f1adc4234f1d8476223e05f888e912f15842b6488f816a0a4a0f0c67705ee0782446c88d0b8a16fc44b488d911a16f444742bd8c860af242ac73f0e6d1ade1818854857b0af432d86b70ff13c660e5869e9e27170c4214f07806a01a48c084f29de320e425a883c9dd719343374ee3804a02f409e47858f0a1a8a769cd7508ad3b2e31c865b0fde3b063dd86f50c3215b2522c25b03b2) (ReplayFast.packedGroup 6 0x439e2df827521ce225a930ccb30a0a31b292fc0890191288e5118cdaa4bb142c2818c60a4b71dac3e0525989a2359292bc3df21854956290924ca4a71d3444b4eb78a4e3ada7dac36118353ade28184ab1d6e3ed2928c04f02c5493e0a38f0099c7338c2de85c30b7e2b62926c5d1070116de2b085b6a49704a403281530a9e1ede37987b6a49343fc1034ae384ea2b8a923c5630c8e176c2bcc1eb0af137068fa848288b7116c8c38dc0a48b0f0c1f552438f920dea920cb13122e04a462951978c76465a91fc363216a461c2b8522d86c6473a915c49b083614fa759c35b1f5a3eac1f08eb297ab48ac5ea84ab11e12f969168be5094a23d23aac6b30ea948f620b8a20a477108c2a7523984de180291bc4470c6d48d67dd8b30a4670efc1fd523185c2410a917d03109f548b625084bb124948ae25384c1122548a6910804d0315489e21f8527204d48262119208a44b09c430047db8e921f6a511c5db19a928065118a9104ea2802511c27104de288a911c41707ad1a7e34f875d06cd48860c580db014548063399200a43f12d425c84bd11e9487663684bf17c5486e63684c3124148661368324a42f190c31f8b3ca42b108c2a4521384a603741474c91927212ac6485211898612a425f88f2a41f483c25884c517c9483e47a84ad1249345e0428d169b6302046d8520d818e02ec147520b8316036c0e24cbf8cea19cc65f51ad8dd640c47de51aba35646b22a4c5270a923ed2904c4c11b65481e22084d108dd481620e838ea407055c27f52018cea33028ffc6f523fb1d4419551fb8a16140c62f51f98a1e14344dc51f7868e0f528fac78f0f3d338e67185c90b8a2b5a8f9c6431681338e67185cd15c547c6024809ea3df2b942e68ce689f310fc27c51ed8ca6159c31b4cb18092037404f49db93b632c428489e293b7140c28789daa3d701940aa51e98a3a02641ba8404a3cf12fc7e3856ca3cb140c4b449a39346140c4d24d538c72354a8f1c35708e947861ab8dd69f8f3f1c32d51df80a20dea8eec6432181476e31f8c42a3b3194431b51bd8b7e46f23abc7030ead475e8eb850d0a1e26da8ebcc2d0a2a277a8ead1d5186614544f251d58a1a143c4de51d3999a143461e514b80a6013c23a4c5b8ba6452a4dfc9bf0a0614244e049bf98b6143c4df4dd78b7e375c6e051d18b9a1bd28e7c8111b8147361b0881b102320443e049d58a2627528e5c5050a2230928e4c5cb06c63b4a4eac5050a1627528e3c5050a2230aa8e2c7890ea5470e029837ca3830d8c6b751bf81b6027a8dec5c3152546ee28c855aa33f467c3e051b98abe18fc7e451b78ca60b628dac7590d613b4e31e8ed2a3671e2c3798154a36304a43c586f3029d46be02580a686ab0d4c1aa51ab8b7e46aa8d6d1ad0b9a172c55351ad95ae173c61b51ab8b86170455251a9811e1bdc3b983eea34f012c05051a58b8216fc61651a38b8216fc61d51a18b8216fc4db519f8eee11728cec4190c21466e2e588529aeb35d422e51978ce615842df9024a32b0994308486d8ce615842df886c823314741ba8118a26719048995193805600b410e80c722d915263ce85489ab712d46ad8660a31f111c0184d5b8a421fbc3c18d5a909b19cc2b1863f0fd221328c6c45b230f1ddc3e04169834603d40b451838f02153a8c0c6f50fde19828bfc42b1b6544ee25b913aa2fb112431b51618b7e15848b0881aa2f735bc3f7517781ae20226f3cde71ca91eae81887aaa2d3041432f51678832436a8b1c0c30389408e8118660a2c31f3c2dc515f89be156a8aec4b3093e2fa21b8c371080945666ac8fbaa2af066c064514b850e436a8a2c5c50d0545063f7865aa27f10ac301513d894e315289dc4b3093e23ca89cc4a9122544ce2548d5290e303544385131898621ba086c03f021944b606f80709b33035c6cc4df1881637c2894c2492325163e20e858e8aeb034c2ba504585f2411200dc0590035227e0c9889e903716fc40d48e381a2238a6f6c2571bd9342e06d8d0a9a07034468147a984921ea21e8c41107a11e9601a87a490cb145c43250e380a6438a86cc40921b1069e0d381689fe714847f9512784b24652892c19d027d447e2df8dc09d2b03d474a47bf835a1efa6c7c50b1b1d34ae07a8d2a89e70334279511d82de00b484880c522da069402f4fd38c723f4a3a1c6950e851b4e12d86d290ff106c2458d4290ef020443b8fb510fd446626c855aa22b1fc432e510d8d1e1a2c886511189b619ba886c46f0c4e19ba885c4cf08dd441e2e68d90a20709540fe51018b9a08146c890ff8f761c4a086c455021943ee0e881fa8c3f187c22b4875839621d287cc9d305f22dea622d0f9188a171c2e28c36988b43e467185cb188943e62de85c10b7e30e287bc51708e143d632a8653072543ce60185db180d43c61b18361145143b6601835d188531f663e836318810c662498318a1d317142b890e78fbe1802872c0431fc5438e11690e183a6079a86fc96100ca29d2077c1a701dd0236068840d011941162849044a1bb159c01850db8d36184286cc34107be0f2a86bc5831de143460ce80db21d1433e07a907ca19b0a2c2e98292a197146c34c906e8bdf06a418e45ed8bda031c2f750c9809a027a863c4a5095612c463550c5837e352c0de50c38b9615aa429c63f0abe214c32e50c18b96)) (q (ReplayFast.packedGroup 6 0x442a5aac62725812d461058b5107862d529d4c0cd00d54e9e12f821ca67f191c0f5933ea74b147423b53a38c7a144c37a53a1804601ca407c80f01914e7e014837aa4f3141c93c539d81d604c29cdc1df042d4e660ec8528a72f077c10a53958cb216929c9c5810c6d4e4601a8068a717007c9c5538f85320bc29c6c1ab02854e2e016837a8e1f1c3c366538983b2096c0fb5387a6a207f407c80c302794e160ce920aa61f03d49875383882a0d341cb538182c64dfe14d82df009e0ab27ebc259220a3f5a9bec34724454dee20985e6a6f3015c02c82bea6ef03b40a053758352050a9a0c4bd26814dce2938d70a6e31024217536f8a2e1a6488c536d8a26041422e4ecb8b8a18ec76586150c2640929b5c11b20854d9e8d9845c919318d4314849a918f4d9c46484b5118d4da655d8ad1096e233a9b3c4c3097a2aca9b2c51d08094d8e7dc846ea6c3176462d535f85be410a9aec50926b70be437a51818c72145417e9180a6b3014c981535785f236ca9aacce50b96311a9a9c5d10baa0a32110c0d704411dc63918770a127067c84942b380aa0aca9a8c6b503f54d3e2c48a56a69b065c23d92fe834f03d40d34335866a1a429a5cf43056a3e129a4c0d300d54d1e35f8068a68b056c37042bb85320aea7fbcff721854d0e319862505b14d062898d52a67f0a6418182baa2bf14648af4ebf8a063afa6ccc2451b3144a60c891289a67027469952a38b7e4a8a2dbc5bf0b6d4a3628e928c937f27544df4d0b865e342a859c0ed224937760178ddc9ecb015c8594d07828e3d921ffc4091a0d0ff61ff868f07f947461ce803900d1392e03e8e4a9d8318ec8e842858c763b0213fc28504fe032299ec5070d454cee0218072a6731eec2b853378e5e179a99ac29f055935666ac865c8e03142421d810508b21c04822533384b237a276bced71caa051c7855331818603142f9440381060224201532fa5ca126a996c13905b14b2e96292caa6570c0c19253298c66189416b51338a1a44ca993c3d500bd4c962f5821ca64702e48b153218336413a971d2e317954c7e510805ea46f195491b45ad85363672114c20b045102b62ef80ad0b594c7696e805e8a93140c2a4531b888611d28bec65122f94c660cf888103894c5e05a80bd03894c0e0449302a62b142c2a7531381c60712984c0c726114c460239002a61f068c09f530d84da081a985c2f515194c2605d828a815b41e405682230bb94c1e975805e91c700f4471530583a6086a7bcd01500bd3d3e7a78e7104023de2981c34700614c06973826522254bfe0738130a5fb099418f48dd896a237297dce9d21b54be612e821ca5ef16c410752f5805e00ac827908f018a4bce8b6805ea5e30d4c1eb52ef85b20b540d4813ea4330bec90c4f6f9caa3dbc1008f42a5db0aac05952eb877e1b4294cc0b725314ba613081f8a5cf09942fb52e588360e420b3c167033a03fa966d2cd15d54b8e5cc830316894b8631c918083c3142c0f052df85361ef241fc29b107d1ef63de82d2a5bb46745104f119e223b6a96dc2f705f62d3a96cc653258a18da96bc30317294b5601b8068a5a7173c1155261868a4b1a908ca11143e0c0c513520fa422483a92ed25d24c14b4616c92cf81f218da966ccf704162e62965c65522f94b260888030a58f0a7414f8030a58b0a8496244918922122431b484d8c722132962c2a300614b0e13181f8a43f143491d521d98660f0c659515986060bd48ac4d638a36358a89dd13b243e4872960c63505a944ee6068c8909663372788cf11028e397a5ead13b17a94afe49d852712614af60c48690a577027440f52b98a3635ca078c0f101e618da699c5211a654ade5a18303172d4ad63368f8c99a729840f58cd2a55b24ec25d8bf29fe3012c0514feb8a0a24ea54dd2ad094612f449548c59fd634f41e98ff089732a6c25c84bd11892a6e54d84c5118d4ac695884b9256712f447e52b197c6131449049138ac23f22479d2b111e612e4262891291e74ac45f184bd11e54ac625184ad17c54ab662a84b112354aae95692b125554abe95792b111fa128449852b1897612945f652af97c631642578920a55b315c48f84af17c14aae47d84a1125d4aa62b08818a54f146c1b7904b08ee110c953868b030a1012953c51b0ab606147f883fc863b02e405b831ca54b0d141c952a38ac216d2950c11b24d14a7e321927aa53b0d5c429529b98b2190493e522fa45e1baa410c78310414a6605d8542a52f0d747f352958a3e11c2949c93d09623252948c4a90986249a899c639226546b6339850723594a3e328863721bb159486e528d8ba20dbc1fd528ba3da00c2944c4b1128d4a1e25e8946a50b190c93e528386da11d26b2c4411aca11d4267928180a60dec93fc02f03cd49f62b085bf1f91426e84d856ca4f716fc93649238952130c4915279a23e0f0c3dc903109f949de2678d649b8310fc6e0527580a620328f7c5bf23dd49ce321926ca4e3174420247278e4e1d428ecc4470aca476284dc74d213549ae9358660a4df17342df8ab6924b12f42518924a4db196c935c7ef112f1eec44b4dc18c9204a46e0526985ce0ab26eac2fb0fd637526e0c5271b81499e3248c9aa4cb13745f94bd186c60d845e852638eee42d26e0cdc109f53ece3e187191f65353e6a783eaa39f16fc1b084bb239d) (q (ReplayFast.packedGroup 6 0xac0fc42c3a12608f401581f704a23a141619092a84300ac0fb50939cfa0904740824d1d0a08f4849541f883245b283bcdb920ee3a0a3e9c1990fa60b14742540d8732151c20590af0e2a076c21652f79af237cc2a3840b215e0eb474391d10d861c540ed87a69be3065c0c981991cf239ec6f88e848bcf068c09f41dd80aa151c20590af0eda1dec3d385e703b70f7480b41d9a5ee34a49f48e8f03b607749f68e8d0a8e3a440ec8e7f005e0084a068391269e0e64743901527b710347448ee10bce16c41a093daa81b3a4473f80bb082a0e1474485b1281a50761d08c06a5ef00bc1cb9383282e0e4c74492f71d214d260e88e7ca5ef106c747840707620ed41d68e8d1be63a1c6dd854706821e9c3be85fb079a074c2d88e7ea253103412890ee9c97016473f807f0d721db46d7ce85032a39e40c88e7b01ea068c82747b584024d222f3d0af1d123b84204842c85d316c42f3422584964bda0d1c2e903460e6474590af1b5e39f406283a1073a3a347438a571a8621fc2b9858308f2123c7478e911cf244a4112824f2116392c74281a51cf5068e74581a308161ed29d0c8a9224f474474350bb876601c26d3c48f1cf1068e74590af034636bc73e818d22ca06740cd819f1be639e473d8da71d0a01f412682b50df63d941008e83044a3a048938e90a15f035486741a38ae6068c6f983b5018a02dc9d08390834715cc7458daf1cfa01640c680c5283a42ec1c88d79068a3a2474380811b76068c40485f9215e3a0aa0ecdaf1cfa09340cf8e84a17715cc06283b10346179652b8e86834717947458daf1cfa01640c6803923a242ec35c81eb217a1db403e800f1cf604bc0d18e78a253104c2078e911d120d3486b50bb8bca36bc73e8059031a42ec03e8e7b03460694894512f83be0872894c4ed1d0936be8949165225e3a4473c8daf1be5506e0e88528a253030c74182c920a51ed60d08e8e85d30ba46f94225844a17960ce8db8844b501c02a819d0336067c73c8e7b1d0a36bc7418e7d283644a4128807d031a03142d482250e5e11e42f285730f6936be74180571b5e44a606a8e8a9b5f067c742825103423a3c209819b1cf601f40c680c3061616a46d7872f283617942b981fd148a0abc8948e7ea837030c2fc8fdb1d0217f474554198ae628c2a0bc41d072d50560fb802b0281504e071830ca82310241a083cc9157099486b841d00520322385ce910bfa103406b8573047a031c23c83890e1639e402b8195211639f412d8e7f11563a9a845c19500ae0ad479390ef22361aa400a81f29e4f003c0088f268e170e2c385488b83e6422c44551778bfa45daa07ce79031e39ec32880c7017e34a41c58ff5006203ec7ff540d80e637ca967c0f7259d13de27b8540a81704f473c540989323a3aa03c40d1d155016204840d1d123a442c193829b431f246d05403817202ec2fa5399847a08fc12082451cfe39f49cc8e90a8030cdc741406b81aa01aa9ffc2c91d050576125820f02ba178278bc2531e2d4ece20b93b285870b0c74153fd86821b54743507b80fe41ea867d1651be541ae06b8e8a8e8f090402c874720d607240e5821f042a39fa6f8d0cf1d0520be0008011105d13b673c8db909d922ae38685e48fa713ac07a8e7b032241d4742470b84a210341c7839108f2126424785731d1e3a340cc85e51be21c2c3e948a9875a435a453c8a7115212d445553fba0864fe6027811ea7ef241c4db8c2518261c045b153f58b9a172c55653f3897a130c63153f197862e441818b3ca7df2ce45e08303171d4fb624684870c6d4fae54c8a8106062a329f4c493092e1ad28ccc8db233223b29f3cfbb16714da62af857a918f231c9b453e5a58a35aa9f1c65509354f8629083faa6e336ec76f4ee1a6e23b841f18e8aa6e30fa41ef8e888ff703543fd9370a7bf014c1bf4f07819a3c1a9eec3df26e216c49edc77d0bf60f329b8c3df26e14f668b7842ea7af04144b653d583f20b729e9cb1916e60c0c5d64b7b96f62c841818bb4932b2e7c17e82f5132946b62e091ac9d6b0f0c0478eb4a7a310a42a7502f8dee1c0e381817a9f6f10ec08284589b0f3eec8178fb690fb007401381e690bb1a646c3485b90fa2174281885a90fb141c286887c9067136487b46b78d6e20ca436c63b10d94f3e2ea8fce9e43020c0438f209c6f051c7684e0f817e02f418d44fb887e13ea6d2cda51c1d389e71385b11c6d4f36235837c9afb13746be53cb8ba60e029e4c6730b82145437a4fc79f8e447a4e3c9c70a16278a5dbc9dd0a1e32ca4d1c9a30a1e14245db53c785fe143c37a50b18b8a180240ac8150a1642c29e2c0e7032e04c23dfc32f0f7d37662e28dd8a78742042b553c1832a4bfa9dfc0d523a135663218d5898cb31942618918927f12d425e893ea77b12f449352bfa57e251a9ddc65305b94ee61c485a48af3191c2bc53b786063f5633b82f51fa94ed624586cea7670d4c8b653b185aa0b640d492d1108204fa114c2f704514ad695a8faca75f35bc8a04835804220d29d6c049014d4eae2128602a6670e747bb52cba59600c27e5c41f26650aee0f582ba93ff27fc13a8ab89bab4bcc1a3805e9b33014423743e7887e3f2a1f2c6430cb9004e00380d500d61b0c38a86c10e66004c20685fd1b3208841598279060e0f9c1f28dd4a583147c23a510b8882) (ReplayFast.packedGroup 6 0x804120906b034610546bc938314ae11e4743940d1d1e126473c80a91d0a07c413e83210026006c5be8e18803702c40b5401380721ae485486bb07420804120906b00aa3494693825d04ca39fc748807f039e10343b680130256006a054ce79032a13b2002c345115100068918df3000215cc00282af01c239e4161802d004a34a40ff8e7d056a3a1474181330152065c0c781251d1e39ec20d832f01f603f46ca8ded1cfe3a040e5820103de42a435c86fb00d904ce0ff8e7d01c239e40028e83056a3a141978001058604cc2b991231be6038473c8005056a3a1416482af03460c52164c25704ba3a0473f906b040241ea0ffc589000104de745840b1d1d04ce0008e8b015710342c18e9080033a2c01680ab07220e641cb80e11cf2009485781331d1e122c09b8df31b72000405881951d0a37b474083ad1d0e4744361871503e210bc1ee90171dc107c62fc85fd05a23a420b5c039215e1fec21781db1d11000601680ab072e04cc747848b01c204dc6f98db9215e11e473c80e502620004800840d0d7e4e847484137805a02ac67e4133a15e00b4055839101c239e40cb840b00020ed46f94001805a02ac1c88399072e11e40708e790586039409981311b4640040009346826700b4055839101c20b22055c005055e038473c802b018e07fc73e82b51d0a41d4741400581c239e416180e5005a0014203841b082a3a3c7448e8b032e0204857911b08f211ec74680ab07620e4a055c00508363a3c0708e79080e065c74590af01ca0b0c20a8e890102446c23d8e8d08f2015c8a6907f0176007c2b9838700e637cc74185890cda39f427384e510ea07c42ab84451cfe080423a90e31d010016745802d01560e442b9838f01c20b0c857816b1d1e122c74691651be60f440998db907423a043769001026e41fc35f8e7d00d200140f943d1805a02ac1c7816b1d1e122c74680e1058604cc37690011b7241fc1d086bf063a0c2c73e416ba15e00b405583910ae60e3c224847901c239e416180e51a52065c205911b00fa3c9c73d8e7d01f6164a055c0e102d6400435f91651be602ac73e81371d023a2c164831da0d647449a78e86826f00ac09b8255042502ae8b28df302d6400435f86ed20fe0e64161830b063a3a040558136863b03841d883ad1b72449c745430b84021ed400281ec82d70e640708e79063a3a1418580a90162065c0c781371d1e39ec740916501f603f46f9816b1cfa080409983d11d1504ce0708e7901ca11e42458db902650f4609b8e81058600b40d18d29072e15cc2c581f11d221c442fe871509ed05ae130816a8617038473c80e506150c760708e7901ca0654185c12f22ca37cc164c3b11b7104de0708e7900ae0b0c072802d0592095412b82531cfa3a1473f819500fe04dca1290ee859300940d18dca82d700940d180c901c239e40158d29032e063c7478e7b02d603ec2c981f88427501c2948e90826f434c35481370ffe21d2070c2c301ca00b407a8e7b00fa0c2c18e80e11d220964132825f04c63a047428e7f1cfa41ac17680590426505c747941f1d12227c20790988427038474880f901ee34a42c540e181f203dc6948ffd0616038474082551cfa016418e80f51cf601f41618213284250948c8421381ea39ec18580e11d02095c74282531cfe0bb412a8e7d0396031c161802d21fa084c2d8916d1d1103860708e7d1d0603dc07c802b0592424c0fd40e1861602e400f83d1040203846f943d1a0d60c2c1e88e8f0826179452a8df299fb0ed41c84a558172416a2f2c31d01ea39ec03e82c30616031c07c80f7005a34a42f286fb87323ffa2f2c6fb056615cc01c85e487a3501c83590cf063a03d473d807d05860c2c063802d09320e5c1c7857307321bea18ec30b018e03d473d80f901ee00b40c98e8f1a520c72185c0f51cf603e407b802d1a520f4418581931d1e0c7624c8ffd072d0c2e01281a307a203246db8cfd1d22504c74085fd081a0c74065830b1d0a4e4c73e80f51cf601f43a38a551d120f4407a8e7b00fa03dc161802d0ae64e0c1c8848f20420e6452b83b51d1a3a3c7438e8b03ba37ca52ac1a306163a1452a8139063d295667e8e9108220c7401281a307a20324065830b1d0a4e4c73e80f51cf60b0c01683970ae629542a18e8e99fb0f441858e8501f203dc694858b25cd295603e81930f660abc18f431d804a068c1e880c906163a149c98e7d01f203dc0168d291ffe0ed46f982011d023a0c162832d06390f4652a93931cfa50948068e7f080e02ec1858e8500b203d473d807d0586106c20a841d1d1e3a24748819309ea16a410683d127fa37cc1008e8319fa3a0252ad00d1cfe03d473d841b082a10747478e891d2213d42d88a54a01b00ac10e430b81ea39ec072802b201a0c2c85b9429083e1064a118e8ea853403407c80f71a52162c2fb900ca8473a2444f82ed2845505e24c941686174034a1280f51cf606449c98e7d00b201f407c80f7058634a418594271d1e3a2c2048e890932162c9c1542788163a2a806d00d284b42bc7455423843a39faa10c0f701ea104c2088e8f1d1240849c1500d9d2203d473d8191272639f402c801f0056087473f81cb284240343d4542180fa0b0c87e940723214e4e9ff94208b2716342c98636a12734a40d181430ca24e4a161c2c31d22424c2c29093047a)))) (q (q (ReplayFast.packedGroup 6 0x38600580b922ca37cc10081f71cf901ae00591651be601ac6db400f801e038473e40fd81c63a02070c00b01723b2200dc1d11b41003e15780131cf23a140ca800b019602ec8b28df300aa006c81e82011d023a2c007876d21de3d9435c86a9002a47440f98e870ae6295a007c00b1d16004c73c80cb22ca37cc03f800f1cfe04bc87190011d0e1afc8e8401b855e004c73c8e85032a002c06580bb22ca37cc6dc8db701c63a04100801b01c2350c74340e1807201ac1ce82b30d72004485481ec8037004c0f4865505360b72009c00b01c605ac2478e8d22ca37cc00983a11d15004e0b584991d1e123c74691651be63a0400d8e7d0402002c06580fd0efe3a2c2058547085a10cc0708dbb0bfa3a1c7448e9100d6160c009401b8002068c9ff813c801704dc005841b1be23a3a005c1371d1604d473e800b22ca37cc0d181d91cf206540c781971d0a39ec7478da9010a2bc473f8e910bfa006c0928db90aea154c140401ba2ca37cc00581351cfa080409b81d91cf2065474281a31b5239fc00d812b0d7242a40e7812d1171076600d816a8257006c74591651be6002c09a8e7d040241ac035806d1d0e0e64055c345071d006e74591651be6002c09a8e7d040241ac0d181d91d0a36a473f801b0ae641c485486b90156123c746812b106102ae8b28df3001604d473e82011d16068c0ec8e851b5239fc00d857320e242a435c806b1d0e0e2409b8e79031e065c73d8e8f010a124c0648053281d006e0ec8e85026e3a2c8b28df3001604d473e820120d602ac73c81971d1e122c7468db9074201b452b801a815707647428e8b015604d473e800b20d645946f9848f09323a34747812b0742151c97b80fd1d121dfc21680e11b75076609b81950332076209bce8b0156002c09a8e7d048245946f9820120d600040d181ff1cfe04dc7438039073a01ac15986b9010200448548e8903da10541578da9070d04de0ff8e7f010e3a2c055800b026a39f412091651be60804835805503460d1409b90ef01023a2420a8da901923a1412f81dd0ae61c2c41783990d9d07760408e89082a295a09bc1ff1cfe021c745800b0346077409b83911b5203241c78e8504be1c2a09bc1dd1d1602ac8b28df3001604d473e820120d6107420a8e911d1217f4040825b072615cc09b87471d09096e23c800b026a39f4120906b22ca37cc02a80ab082a3a2404085a90e42080420d8e8f1c3a1cb4745841d1d2217f413e83210a62151475141ff9d1602ac00581351cfa09048b28df3040241ac02a807f20f63a9c87785730e1a1af40358e87068a07746bc8ef11d123a442d8912083bb45946f9800b026a39f41008e8b0d7a01ac7438399075603f2035c039073a01aa09bc0ab001604d473e824122ca37cc100906b0002068c3d982af065902ae74594271d1e002c09a8e7d048241ac8b28df30402077405580a91d0a10342048e911d12022457840ab826e21fc2458e871d1645946f980390162002c09a8e7d040210241ce806b1d121ae4055938283bb00040d1813f093204da092c2af0002068c092940a826b0774745813504b639fc1318e91018e002c83591651be64d3c2c48e871af20b0c74441dd826a08f412d8e7f1d1601fc8b28df30b1207740998e8e82bb0a946d041359d16162409a85890346107442f400b9d02002c73e85891461002e7458e8103460cfc005840d08123a44744825924bd002e0ae833f063a39fc123807f22ca37cc7418e8b215e3a040ff8055034643bc3548875055e0ba474882590016208c06442e99d0207fc18e8e7f048e3a2c85791651be601540ae807f21de1aa443a82af067e00040d182e91d1202240648257070f3a14196c2b528150ba674081ff063a39fc1238e8b215e45946f9805502ba01fc2d4872f05d1057619f831d1cfe072c7418e8103fe068c0588daf04ae0cb4064800b05260a2c0448e910bf2087c74485b102b90cfe18e8e7f0396091c8b28df31d063a2c8578e8103fe015406384070836105420e8e8f1d123a4419f87d3032e39e219fc5b100fe16a48a6872f0e46178411285f9043e0a3a18ece831d020cdc78b430b80720e743fd42d18baa352a164d38122a907fe74594011e2e42bca00800b1d22506473e857303fe35e474484110102093c8b28df31cfe072c2d882c31d0e0d1452b839325ca4c24747821f044a50743918e8d1106369a161c411073a0d0450993dc83ff0e64a0c8e7d2802002c748824f03460ec41d68e8b1d0e07fc5ba82c31cfe3a3c03f81dc8587068c5ba8e7f22ca37cc01c8e8b215e506473e8573081a0b0c04493830192126412b8db91c9601a2161ce8b0346178c9ed41ff883610547478e89010207761d68e8707623a341cc91651be637c40ee41f1909629ba0f7c6b503f10766a048e7882d700042f3413583b22822099c1a3083604cc12a80e310bd04ce099841b1a523a040b5839708f212649f48e791b720c7435c90bd03f607e41578261026a0654742416b82663a341d090af005e0cfc1a2834d1d0e3a242048a45258639fc74885fd27b904ce1d88d968257127483b40fd84020904835800103461af4354806d061636e4157813c81c30d1483584330bfa22a474840ab8402090483580550ae620bc055876c80373a1c01c83a1040207c43fd8e8900271b0c38a86c10e661ae485e83a1093a) (ReplayFast.packedGroup 6 0x15341ad8a2c8b27045c08890dc8af7014457a454da1e228aa2a4c67726b514b68b683fc8a570c0c5cf410f88aa043a27fc04f0096062a242c1cb0e3e1ea222dc36308b5120633a85090b8a05e2213c0f3231d0fbe14d83ed8b5a4a2a1d4c5cb0b82339a0bcc2f91ac2411209bc0db0143012405041238a3a05e41f68123026e0ea41e18cc509a2324a1d4c51d02f2048c09b8517075232b466e84cf181a108c8048a21225a437c73743a98a3a05e4091813708d2145c26e84d12462326c5f684231262070417282ad053e050480e81fe826f313c2688c22824705e4234851d0a2e12740918c2b189e30cc21f8527122248c458790270f1e1ebc9b941238a2e0fb40bc8123026e0f0c1d48cdd1d6e25821d4c4dd17f23adc47e4137a4ca3312091c3ed08f2178c23485170a0212741cc81370752139c0918cb3084648c4592812907de0b940e043ef855a3c241f5c29f0281048e1e1843f07d6149c296852b19aa048c27f815b17110d7e6888392824719142b18889110e17043cf87a10ece1e3c3c8876f090a16d42dc81230496298c03283a5074e15ec1ac835f084e42aa1f5c43f07ce1e7c3ce878f0f5a120466a84230a990ea624e847912764afc4aa843f07ce47d4240413788f20fb428e85170a020ea44a3842312764afc4a7835d026d0ea61cc85c108f2127427383a9243a33341ae83ef07d610942ca8cda87df15843ba878910310ea621183ef197215841ae8a5900ca0ea492d90c287df0f0c2a443ed82f2178c28e8517093a33646248cc119ee13742688c07194e108c293854d0f5a1e74370815b172905e62f192010a3a145c280863902f233646248cc107da1eb45ca935d0b96339a1f6c49d24764dcc60384cf194d05e62f1920108d21474280817907de164c61e85bf07d9164e24e865b0a2e147490e920107de30ac24e87f70f024dcc61184cf17a630f42b085bf23cd0fbe1e1893b0786170428b851d243a18e42348501093a0fbc592935f17720bf490491330bc90fbe1e185010a2e147490e8fd30fde1fdc3dd87811972153c2b0925682f3145c28e85e302f20fbc2e0849d0b262fe42678c9b0c82145c9368ccc8b2748042f181790a2e14741f785c108d2140424e85930bce133c97082fd176a4d7c59092731945179e24e84690b82179c3218b0526be46045cf45e7a4da30022f2cbf3099e324a2c9c5c10c823afc9368cb887df30ac6198bd3099e3afc6114179a40214740bc83ef0b7e30f21f7c5170a3a30cc2348501187a15848f383ed893a190c58792e105fa4d7c5d34179a40211a4280849d07da108c0bc859319710fb62e085170a021a3434783ed084a336c666856106ba20643dc87c10e961dcc2da83ef0bb2023c3088ad3050e46045de43ed8b820fb22c9c5c10b250fb628b850107da0fac1ae8ccc87db18e43ba87630fe21ba417e8bbd26be48d20bcd2010a02127421185c10c72179c1f681790c2e179432d41798b8236cc0bc854f0f563ef22f3c7630f62153a2f1c9f30a2e178c4fc851d137a27741e189e50bce26d42678ebf13a5179e2f189f90a2e14744de89e50a02127421186610bcb460c3fb45e38a3a26f44ee83c30a2e2794280849d09ba13444da921513a5164e1ae85610be220622c8c27104da29ca168c62305a115d625a8d528a6339047b6839d1ed114a628e924c89ef174434c8fbe89db0c0c6ac440f86c6430a1bac37521710f4630c8fc887971a342024387853635ac0f2813900610cfe1618cb2865b19840a786f10fed0c762e6856d05d346d43e142c38c82324c31f8cbb197224ec30a865914b24ee42cb8bf3098a019418e836105d20b0a18ec56f0f821dac1d242e988823182161c35706c231842668d8285670a6c16f935f24a20b5212dc51304b50a0628989b084b704143c2420da18e083425e84c318a1095649f8c6484271a2c19e420da18e326486384b718ad07fe7848ed5028e394a0f9c527195507760ee8945123e127c49741ed9dae07b475d814d1c2507b60a581491c0907760ee89251229077625a913883b340242a041cf8c4e18d416b41a3818607e20b5c287067905860cd81be826f141c2e083c31a9e0f9a09ac24720f504ce17f85cf235104be1b793a4825b1b7c085412b88720d8c2888456824b0d5c2b840fd85f63b02070c9c70a26143c63540b180623ee41b692c08153175495d406b881606643b6401584ca37aa009c0431a11004620580d107c213d40b086fd216e083436583cb000e024a007c25522aa4d7c145400ba02a0ff2000c00b01c63a049cc80130016032c8b28df3000200540078db7280a102c20680111d1e3a4473e848b01523a0c3df8e84801f01ac74091651be6080473e800f000101ae000800b0176501c8c48e90802b002c0718001055e003c73e8e8b08163a3c05880131cf2002c06591651be63a0410094052112122c6dc4011a2ca37cc205840d1d1e3a442c88132801f074400580b9042500060008e83065e22040054001801603f400791651be60004100934901c1000600580cb22ca37cc02a80131cf23a140ca800121de1aa4869876d0d7202ec0358e87002239f415a87b3024a15cc00a887308f2200a008c00f001602e48294001801e3a140098e79001602e4000807f0102004473f8e8903a64d6474380e100d61ae4854812520a639f2092c2b503d9)) (q (ReplayFast.packedGroup 6 0x455a114c72b0451105e20b92f08da72ba41368bc88d8316c457846a184da09d457345b98c7618f463a45ad8c823142278c40907c210b48b78094890b01fc03d80811d4910d626c851708ed0f3e7dc8474841b48dc96541dd841a07721a9c3530b590f1e41685b91d2e0fa478d43c594e228141388a2486b300ec0ba83ce852310342fe843284f3038c1998290848f06842ad420f8396091c10742779c6e3932131c41907ad01f603e87c4842b11ec4544211834a34b20fbcbcd182a0d8461a417f997a267a0bbc52717d903ee20691768123322425b8cdc801f0ab414f904309d605fc76a8f0900ae039c00780911eda410c156835903aa087c1198c591eb63cbc03f823f031e056472981ff006e034c07d848505da3d040fb82631f3605dc35d86e7232201a40988411073211e43678f9082ef43f410885b1202a3e4207dc0d3006e08fc6e18dc51f0641547a081cb09e2080435c86bb0d821c6c84287331a82083c084827904ee0be42de81770f950246007817f22d5003e76a8eaf00763c24073817f001e087c156829f02de3cbc0ba80fb1eda033c04840fb82fe003c156829f02de3cbc821821f1e1208b48aa83c51eb63d0484a84851f05003e76a8eaf00763c24073817f042a3db4071800f1e820f1484a8f831a461b9c84280fb02110f1615b81fe842b3b54757803b1e1205fc13483c503a61b4c10c82151e8202e40618f83056a10d479781750d420f1c0df869d06791a86073880b0dc910d60bf8d2d05590f167578ed502fe3d6c1e280fb82ea3cbc0b780fb05590f1e35081fe878b088c0678ed500763c24073809181221b2436f810922ca07fa1acc17f009646fa0bfd1651b523b547298037208605cc78481ff01ce05fc36e81091e5e1b6c1e290bd02e21afc1ac8f41078e13c47c18ddf1ed90d6682a93891f062dfc7ad417f9daa00dc0b980e702120f1435f86df0d921b6c02a82ad0c5218d4821817f1d5e01ec0668a370122024c10f8daf1b663db47c6843522aa0d647ad8f191e811b76156829f0c6a410c0b98ed5037206bc09e8f0901ce36e4797808502fe3abc01d81090db61b7c1e290bd0d921afc8b28e530dba03346db8a3701223e0c6ca821f27823e5c6d98479258213826dccdb922ca394a6dcced501ce410c0b9803702121b6c1e290bd02e21afc6db8f83078e2dfc7a093891eb536de1998f6d09e241547a04db383aa014c0f34d95873e36540298f8c8dbb3abc72980cd1daa00ec0b9839909d6394c76a8f0903fe039c36e4daf81ce033c01d8dc702121b6c36f90bd0d9202441118f5b0da64e5c7a08d231f0536a615690431b4f0a7c2754d97853e123c8924d95873e49847c64d7d8a220d8c8cf840e9aef0bf48174d75880243241fd4d619ac230ec2e78ada9ac317342e58aaa99ff172c41e45498c7617142a44cfd860633fc99f485599fa215499f41798cee05e23cfc5c50f3d1cf6181873d19f9356626091ea8eaf1d5c8224d55896a3e3a00ec01d273d353e703814b1d790c6e18d8257232934fe12080d7277e08047ac4d29827203fa693c0bf258a349a3f1c0530fc532f665e89ac9a4f19546e693e49a4b11046c14d158afe295a687c50f0f95342618187ca9a0f33e453a8275179533f6181938e997b0c0c4c84c918c6607ba59fcf831ece17f47c44b37966e16fc59f4957992225342df8956992317142de894a849309341248f3498cb18a43178635225d316607d816e98a3190c5904c198a3a2e4a5f2c64916892f7e3208c9297b3172491247a98b961ea25eac5051f6d048e28f81228453170c11443e78a0e0f9a5e8c63f26d10886206822096fb13649534af187be50423d9c5170f650b4628c82d0952b08bc9094a918a3a4a0a056d0a30159295628e8d7c948b17446874a37819a4e42516c035275128ae0a4934c942f1a548af4137830a04da509c0291bb9271e15192d0936316fc916405b80b6341a1ffc40707fd264e2e5923e9247248c648497391e64aaa150c2a123d925c62e89166927f0d1498d49258a8e3e0a48ac0db1a7d22e6027903e9153063c9ce489f84be0862444c1992031221e34c91ba90e709840fe485f8a1a0d8c25a93ae9097130c8119046906345ec330482f8a1a4f423ffc7ff0a9d20662e98d148fff35dc3d847fb82520cb23f4c6eb222e4e3a15dc64705751f4e1d890d68f7f453c84147bd8a3e442a0ecc1a103b10ba617491068a9712dc2a547858c7a1e123d9c4db08e11eae284815b245d1ea628891c084b718f412d45798abe15e23d0c2ff0b921a8a3cfc2fd0d451e460948e9282d71a6c0b5478f9986056c4fb47898f7a04f2394c5bf0b9a2a52115c2ff011e1454394822a8eeb18ec31e8bda8edf316425e89308ecf2f545f28bd9122a12bc628476380a24f320f7c2d705b209840f7474782b60be418190451aaa4e3a397c55f081d1cb60288723868a0dea390c67705321fa238fc69705ca20da387c03d06ca1c3c049471180ae01540a9470b8d62285a37ecc0d17f212a45f646fb97a22f7c1ae8c188ddb107c973460d85560b62303c60d0c0e1a42370d3e302723742365c6cb12e60bd44b846cb85f60bdc4c946b585fe0bf454846a985fe0be454546458c7a35d22f8ce6707c239922dcc82d1e2915362a685b9146d179e688838e8bcb0084015811e8bc702e465e45b99456) (q (ReplayFast.packedGroup 6 0x13640dc8bd8970305049bb844521ed20262dd8b81188909ce139880892d341ac28a8c2492cf43c44b3850712d143c628a8509146543be58f84b111ad438e781814b1c99415e2678d689de3432c1738dbe98bb0cf40d7902c9753472c609850718b92db65b6851116c52c4e82b8ef0956b2c4c6388ab5210e2ea286fc11b24ed433e63b84bd129d3ef663f84bd12a92a4e7de8a93134d24f69f9893ca1930bfc54650c782363164861c2ad216f0dcc1b592c6a1632cc425a8b1895db377496382ac94f34b6c9858a9894ef29e417d82f514ed29e657682f714f1235646a89c90a2226f246ac5130a2a306a451c8d50a26228a81ec5bf15c92efe7dd87f90eb21fbc9008325207a03f49f548898826222253ecbbf14f616fc53e4bbf8b86173459a47298e5246f45df50af8b86339a855d0a90559270625e89c0a15341cc9fc509f8046027a84cd1f913c1424e1b18ba6a11349bc55a85c318e1420e8418b070a2a261a841c5130a22261283fc0af1fa541ee06d823aa0ef143c4da5071861e2fe44da93c715412a7e54f8a9d0b862fea3c7c78f172d41ae4eb8507136d2a4e17f8a92984b142461250678a2625b24b1c2f905ee258a82bc2f505f62a1a81fc31727de3e1281ecbc119ce2b745c78d878416361a817c35b1871409e06e80a0a04703c408f5021818602dc14750198ce629ba514c3e3145140367ac805e9fef25b417e8a269fa7469c11d4fc7817603140e14fbf827e0b5a746ce8d277a314a7dec2fb05fa25e2778ca9305ee2d22541c4c3095224a249ec93d096a245a365c6cb1de20be417f8a829f6f00bc01181e69f670f8c61a4f9195c20bdc5c84f8da1660b4a7c5d37f03cd3db614d91709ed74e044cbc99705b13da631b868908e13d6e09184749eb31a9c0564f2f82b646b2021c04308e93c9e17e93c89e370ea461e4f19a0e6112a78bc0f127f5284e0118a129e2b4944156499785360b144cb813e9d7f047475f4ef185fa1b2a6cccd9908e11dbe2628bec89471dbc25184b112413b5e76b8c9b098624c276bc4a925113b2e16f936a9a6719dc699422b8b9e08aa75fc1150061096e21c825a9d1b12c425189169cf714342858c129be319cc6734deb81da0b62692c9c725dd2f5e18980c896a30bf49d14741888e4a3a39ec3630ae11c8615e8c0c8e07067c82b81be8dff0d5c27ec4cd1a490bce17f8ec0857b2c1432185a50e7a0af41878c01136a2f5c73d82f317f2143c6f58fec85e72d7414c8bd7136a1a6c28b8741093a1c0c1808df117da406c3908d250202156c5f985250a6a14246ea817b0dfe40c488b84fd05e641bc27b8aa116a2301a381cbd7136a2d746f8870317d91d0660086431b9d1c0e80d872102024e3c5f987410a121c0a73dcbe3256626d45f1864322821e0c47e8bd517e51cf615e8b05132a1cf45ae4deb8b7e301a39ecb9f136a1cf4390c15b17e50af615e8e7b1bd618e45ae8c01160a301c32185610cb61fbc39084370a3e046c23a83571f8d39ee15e8b050c86300489d8dcf8cb61fd460385bf24a534ce17b8ec0857b06e42958b05057a34ca5ecc11b1cf643da15ecb5d173e0af45fc8bd922b10af65ae88fd057a12c46e742bd85320af40948dcf9b9e2fb2699cb0516ba30045f18b9f05ea0c3c60385bf1c0a14145f94c059cf611c25ebcb5d05f226d24d7c5211a650a061408bd7135d2ff66028e8d17f92f5e289850917ad14ae10d8afb043614ac5a3421b96ba0c0c58241df83be086a3ecc63b0fb13af66888ffe9d773ecc8834791811e1e4275cc41b0bcd3abe2878fec8f7f12a43df4dc182b637022dbc7b90e9616da755c441251d3a9e7dc84709d4b03fc1ba80309d2f11d4748c44508860794747c1e300613a3660285bd17f516162c2857d27613a2e0ce81429d1302ec06281bc9bf3147c23884451d0d0f8e1f18df907c20f7c7554df99f160fa475645f18be2419c1ef83e91bf10f8e7578f9107c63e32743d32103152ffe23a882d0882139a41dc11b105a43dc029883a97cf2ffc47b84b117cd3a160cf920a9d074c3c9c24e81854a289273dc11b1cf539fe6e682dc9cfb18d42f34e7b8c6a49a2052c0dd014939e6883826d1f6539be13a8e5785fa0caa725c36311dd1efe29387be980b16fc2e28c049c6f0b149ba485f8a220d8c42f86150c2e20448614e1f8f52450270ec3571fe534ce04e8d3303160efc9014a9f8b9a16fc54f42818a0a0a0270cc4bd04b508a611490609c0b190c7f6422984521f0a399c3c30e650c3e3398c06814f029c187804908e937ce5f68df1896223f26f5cbf917b3130c47e412b881e461c0954755a13e1d545ec4ddf8ba2071a39dc36d0e75377608b92c89ba303b409f4dcda59e04fa2f8c5f11bed372e17c825a9b8f143c76547fb89621fea6e2c5cb1a4536ee7028e1f1bea393c72881cd1cad0cc619886909b7317446ae4db7897a04146be4daf9c360ad472f4da984ea42c26cad24f1d9d35060a6814b1d7134b608d882c9a4719d499e485f8b96217a65ec5cb0abe3fda63ad34b1e15316608d874f25813146325866e982b1a643084bcd8a2e44625bfc5170ab5225e2df889695cf0bdc17c897c944b014c690498184ba31923edca7705fe2602300d2470fb61802416c51f08ed202e2f48dd48f8b0f842794733a23e1c6e3e792a28dbb16c47b546db810a) (ReplayFast.packedGroup 6 0xbf49e486ff09fa2d841ab911f18791bfe08784b1250a328a193c6430cba1fbc3dd810f0a9612c419386730dfe1eac27e8b6106ae468488f8b768f5749f44e646ff8c8619743f787bb0a960c9c3d5867f021e12c4193864312262732092c10f098a0af43218327021e12c42a581250cba1fbc3dd863910c24f2437f84fd16c20d5c88f8ba28dff043c2588643176616fc37f48618cba1fbc3dd867f0dfe1eae27e8357223e2d2237fc913176504964d08125134d152e087854b097a130c636454b821e130c26284b1064e2fe432186730a961bfc5b091a51c0a14048eb91e122151bfe93e8c948a9719fc4898bba89db1704489432789da0c9c32c81b712ae40e44a741b7a1960b9c0db905b016513b63218659021e1274139927d12790c9e08784bd0cb212741398325a50a31da139c51f02363012092c6ff1bad043e2768b4109da256c0878be509da459c8a7410f821e2f94321865b0ff21d64276917b024a09cc96b921915c60c92139ca0314da2864138932a824b196417384ed0c86196c3f787f90eb22f940878125144a45ec2e8831714de09cc6b189d90cfa2efc1368ae484e744dc6df4125944a04941398a6515ae48641818b8a84e70c9c3d48aa716ca0c0c90c4125948e2adc90c830316dd043e2768be5021e049413943078b8a339a182ca650b8a29b2139ca6f0c86196c3fc875919ea09d462a4125821e13b45f286430cb6196417382f5156a04945c584ed175602742ea82f50d0219fc3f78d6f06ae071c5d741258cb20b9c276810f156a2f9417a8b8b09da190c32d87ef024a1ea48bb412589da2eaa087c4ed0cb20b9c2e98d5b024a043c67385cb189202741828cd90f5610ec660410f824a361c32c82e709da356c2e985f917ca190c139809d060a043c66c430589da320a139c6430cb61fc431c8b6d04e630dc6918cb484e7190c32d87f90eb21fdc3c087ef064e1ea4617886310c244c42a5850b0656153c18383050816204c1394b6d8c72305c6918c5e864f291c3d48a3a824b19642768be5203e2db419381250b9631226c3c65905ce13b46ad8be50c86196c3f7867f05ea04945d74d5ba19644dc18b8dbe824b190c32d87ef0f7619641738125064d043e087861b0f552f962768bc496db046c87e92a09583170c93548e184ea2d0a276c4ed11c12ad613c939491c319843f787bb20c22ce2385c20b1c7113b694f90c70c86196c3fc875909da45c4534827527de0c92276d29f19d6190c94f865b0ff21d644708bc109da1c2a470c8e10cb24a7c33982e70ba62b0434c8ab516922db428085191c0a17049fb4b6d8ba61a4418b93ef1b7d21be17e886e958323840e04ab58a2e21745f2908b1b9123863218659253e196c3f7873f05ce431c6ad8a2511c22ad48c08dc8956b2c4c3398d6309ee16ec7028b6d1b0e2ad42888aa491c3190c32d87f90eb21fbc39f8b1311c22b04385c70b150d356e32c82e7207e356c8c090caa07f4a7c86383270cb20b9c81f83b109d1461e1008f66a3073fcc98180a896c71e0c63b8f8f19710c9e32186590cb61fe43ac87f70f021fbc3dd82e7203e4a8462c827903ca18bc963835706da0af49f790cb16c60c9a512c11b144a31628c0d01d0165431e94f8bc0a1170ee405950878a1e4b826adcdc921952f9642e862d016611d4432910e93b32edc4ec4bafa3022e2a5bbc9691c092b066c3830322622b32470c8cb210e2382547cac1210e2dda179c673151e26845d982f30a122eba5c3c393166f0d3c23743758c6a0dd215ec6590579215617a885490bf12d442f435981a20d62148c0d705212cd63208be487a3184c1e842c9850e0b2213cd01f218d06960d2909084af095c13c45b98c7216e2548c44315211eae2858d5a8aeb19dc3d5445b8b96116a276c2f509d904ce28a8132821f142c2ba40fb848a03ea01fc03f021d0f4633c83d0849b09348454011832600424d8c51113612a2659b85c50b7a2cd24cdd377266a05024bdc97b05fe0bdc4cd496f85f225ba4bdca8905f225ea5b1c2f5170e447c5c2921f16c52e1e17a8b87243e45da35ac6b51349460617a86810cfe2e1c5d5885f1ade38745b2517b85f60bd45445177974a0bd45b24bab96de0bd45d54b4ba2ce2d2c17c89a8a2e32f0417a8b8ea2df189c73e516785fa0bd44cd515f8ba621728acc369038d303e1b0835d160e23fc0948c0ea2af0e2c963514f96822f142768b94a29b3eb47bb85fd1f6145061b0835d11fd44e690092e0a2670794921512793f62192891c361160d2d7e1b0835d16bd18865878515132104960928c58889f18e42b08dd7089e1882890cc670a1e271288dcc770a2627b288cc2ab23c615c25dbd1fb19b12c46930928e93af2edc281850913c9262e281850f13ad261e4c385130a0a262a4c3cb110a12261a87ec63515220dd2878c98f0a122c8a84cce05164d0dd614e8ebf06ea4b1a62ad2d70649309e62a8129123527669008e049373309c4ec85071371309e2848515184d2e5e8fc90990a2a30ba4fdc37306d63afc7dc8832935f16b47f6485b8a02216c237847708863afa4b2cb9705ee2ba24b1c96312ca0bfc4fd499986ae26ba4bcc97913320bfc543497985ee0be44bc4b49a1e2266417e8b489777277c17e8bbaa1e30bd417c89a6a1bf4a44949506b8a3e437a612cc8316e62eb48438abc97b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab2070d2af01c2169409a8bed0f62054409a8be3087223f42de819313062bbc082878483271a7417287b1133604d42cf864b0cde40745f1843911fa02cc0948e1303263f045e989b11801064e02a869d05ca19bc3d88545215618d414f81bb0366155c2a981df02de36347848f0d1df23bbc2eb840b01aa064c03f83dd085a1dec3b6823d047e0c7c1478d0d1051096e0948b3c826b0b943d881510d3a206c2cf864b0cde19244cd813519461bcc4e94135a03a02cc2de869d0ce610e409a8fc10f1604a484191cf15e6372c4c74135887202cc2de8673215618d414f855303be05bc0308129130e473c12d40618ae6384c77c8eef1e123c3403080650842064c09a85891de9192649884390c92235c45191cc8c9310e432487b7129d206e17287b113361a742cf864b0cde40740598921110a3f0440d488586ee1e2c9208c0f1c9e019450681291485206e490899b10362da46298aaf148621de13782289037206c0948b189037384c0328a4c84b7263c4bc825a8de7144c08286f28f6f18f42de86730ac20d848e693c30a260a64452478b86ee3c1470980650a9905466058c8702a2273c4968513020a327c379c361233e206a0a8c9f70f62321c4af847d020a1e2c37981508f6325dc1714151829e05540948065141d03863b3887705be0b9444287b101c2246c0a8896113f21edc53a47b18ece2fac4d98be111f62c0c23e8105236105464a289e314c21ec423e810500ca1e2c379815081c3038448f8c6b18ae2c5c525842b2495246e4978c9913a21edc52748858ece29c4604895d13ea32a46428065020a46cc23e487790ee3034442887709c21d9c7cb842b19b9221667c887789c21a5c404c66f0c52192c4d082ac8f6325140948b2e83e707cc66146b3818e444a301c08301120ff2183cbc5060e1aca2c6c2ad009e3f8a250c58d05b10c1e67b82e50b321a5c41b8307093a19bc313862305c643ec4cd84a12096256c65384ab0c06145c6c18d4b0bae078c10189fa8943266c250895b094a329a183c2e50d2e20dc18382e313363c2c4ad8b410252329a183ccf513e60b9434b883709ba320c18387b1194e10e43c28b948f6304144ad44a1962a12846138ef48f0b144c33b82f90f09128658a8a4703d631e224fc4a117d22f7424f8bf689431ec48ae84a1192d1ec689e8c668d672f143598cf70e6b12744d346b587c62f3a359cbc5057233da2ffc15b0e690ae667a869705ca269460382e50d2e1ad436b898d05724d7c9bf829b0c9e4074230811508d202cc7fa88091f16087c7f0859f172e0fb489285ff1109180e4a08b2b199e29747f48c9685730b9434b86b50dae266c4c682b90c06336428789f285732a242e2880912ae0ae464e4603931a336435a891b043e0b9434b86d7133626342ffc42b03b240742a787ad0f623e647848e530f3a1acc02b81970bfe180c20980d3048a4afc43b806520d9246e172898d240225ec66c87af8856370c8bf46efa0120e5235ac98d05ca1ad44d7891b18ce2f74523842b0a9e1ebc3778d590202003a4d7cc07131a26bc6648a65129627a43dbc42b00ca041498a87b702a926be35a85c5240226bc5ca82f913e526be31e86e90e9a0d842b5861d1da526364c689a785ca1a5c4d2c66f0c96167a4d0c04f1333047c0168392931b0b943a184db12ee266c4c4891b162a2f746138a4700ca4074709498992b627cc5ca8701198125de172935f0536193c9fd901d0bca03cc07680b31eda0b6431b896b8b024ba24b4c105124f157c6be489d8a321a643d5824711390c6628b8d830d324dbc1238318922723442588ac4918b328c258894e90c71314256892690c3307c25889068f572314443473f92d614245294733877a3fcc05481d323264d62099c35702651bfe13682288d6b4484285851313c1152e04380831e390dd67c790b502022662192ccaf0a12277a179ce511cb216c471c42bda13e0ff2139c43503c627ea092c3750559043e092895b024a043c25e8c8304e6043c26184c5024a336460384fd06ae2d841c48c4919de466c6734273821e12c46538125824a236c092810f097a2c64139810f09861314258812515fa0bcc15e8b0509fa0d5c31c8b610712485c32e8dd70fde263c7938b0a857b19cc593898d16020af42df82fd0a023fb431f838916510bce258898905e6142458d42f385fa43bc2df8673135d09ce08784bd04e6049458c42bd964e2c7458085bf0712442c94e8b28824b0bcc15e81250ce60c9449088d105f6170c7f58e04864b23b4179c2bd024a043c25e86430cba1fbc39f8c24857b0af41924273821e127432c8272857b043c26281250c8619cc24e86590c7219743f787bb04e6152c17984fd06ae447c15e8a9316c246ac4b486f485e7043c32182f30cba1fbc2588125250a1cfc547454b8cb2043c24e82730c860bcc32e87ef0986131425881250c72152c35a8a9f20e11ad63398b6123561ad454991d721311ad6321865d0fde19cc6eb83572216140407e8e0505fa25da2a5c673021e2afc86f89cb01fa142464542f3821e130c26284b1024a190c24e86590c7219743f787bb0a9609cc17984fd06ae447c5e0454b973a2ec45b0903b17421ad49e489a4864f0d8c3994125824a0c96942894e824b043c09284bd0649049608784c5057a190c092865d0fde1eec2a58639064e) (ReplayFast.packedGroup 6 0x5040b79305074e07a48d7846514ea02b44b044658b5a196c23287ef0fea1eec38b820500ca1aba1d3d3050c0a183c27385450c5a189c2fc8e7d0176101c20d86b3234e34ec24283a714ea02b4467895911b2243c4728efb127102b603285f1188e2c34610812901590e9e2d6865b0fde1fd43fb87bb0e2e1d7c3788465074e1abe4a788d1252e24421d3c0650e2217c41038d37074e035c357482380c20aac07082e50a2e139c78988228e47162c62d44658cb61fbc3dd8a6914de4aa45204061a25a0182185c90d1286109448241f382c624520a8cf3d1e820c2c71540ad878e26ec5b38aab1852082c0ad8eec80c3054423280e100c202b439180532502348485f87aa815b01840708517015a360c22181f2815b1194030815101c2145c4cb869d08c2136c85f885d067a02b439885870b4121767db8ddf07aa1a9c307885c8f5717443d5491590361682232c15101c201842328053122a34840f382a908ce075c7ef49158a2e11ac9af82ad044e18bc09286fd8bae352a232c0e100c211946c186270d3a19bc2d245a3a0a228c419e446581c23e4c030430787c6282a030c06101c21a6c18384e703b21ab460c81511f6e1194029837a88cb0c1c2d0815101c2018427381d90d5a1a6c4ab811d02c6079c40d85850c1e357423285871fe90c1e030859502a23edc1c9406180c20c1c2d141d983b21bf2183c30713111c8e029846b1a410c1e27380618cb203841908061060d054607081510e461a7448a85d310ba188c88885a0922b05442cf472382a2167c109c2870ba605ac0cf92fb037d05463678150826b4b1c09a415183ca078c070894502a2213c2e9816b1f721c8c42e81bb0c5e4be47e982ad04262912391c19f0ba620a48048d470476429486d89810b1505464a28151122a17540f28722921b108c215890c922b078c070895d0d3a361419e862f214a0ab4041891504270db475f4151928a03844c686870d1e084c0cf8151133244342d249999f2603824cbc74f08e905460f281e3037e02d40a88e971f720aa423786370c96139a4c6c94503c603844c6869d0a2e361419e90a501b64be41fd8fd2931b25144aec1e312ba26262d289778d2e31424aec4e70d2e0cf44149009033e351c97c823a83b3483c0ec49578e9e11ca4a2c287046b4e541908235060d24be7348dfd07d239ca210c539084124b67a1814b1de9247e1bb8de6916f22dc719839f1e9522de1d0839b1c5d22d61f18bd2904b448c585442182ee3e721c0cde70e410b26028837c84f71acc1c740e1a25a0e0421080e10d1e3edc0f9c38f03e64022070c2c904f603846f190da8b1f402441485f689cb13941008d9489cb3b1c0a38ef684f7038416490db04f60a941c0842109ca25cc356858b20e63edc225427b81c20e0421084e512e61a6c164833d104a163c2e88605215616848d783770c520a6c154827b0e4207b43678f6f116e3acc45a458f81c20e0421084e50d360b2419e819f21b609942c7935f063d163e4b986ad009e163c08f44e58d360b9448f442181c210842d0858318b5108607081e507021a6c17285950cde18a44cc82ac87030b24070869b09ca0b942ca833d0842064a164c0e10d360a1c19b83330c1e0b2441282d30702247c4b98c7511b642a40f64523a01214b4291491f8cde18a4855438189ca13842ab90ab0c5e0e0248dc785101209040334809a6663dea36ec6dd1c691cc6027880c8dbb3d341ce8f5085e70e747a0427d84fa0804179427d9eaa1b747b840d3909e005462d406781a6080413e873100cd0ae64c48c8281c3169415c869d01c20b9440442b985721692377c97b22710ae607082e50d2e19bc32586ee81c30384190849d0572139247dc3e31475235e93f837c880b101451048a5a2aa415419e48a3805a008c08f48858b0e179a070d39501c120a605c80c3037d20964cd829b0b19208e804838e90370a6c32982d506260a6c32989968f6f038c3d8c1bf01860a3a3d7cd111ff6179a0bbcbf302ee2fe213dd0550b0209ec78b935e8f1f2f8c6008bd313262fca38dc71b20c11e1601b803500011cd671f8e770b6239c2379ce271c61192671d8e6d0b623992319c0ad06791616381833c8acf106c055454185be208a11ac0e100c216920f9c41b1acd0496235836d024907660ec84c1094e24ba0ecc945095e3262030c7350d2e0b940f9806103b219bc32585ed1f3e43cc60541d983e608d40ec8bec846b34bc99881be83b307cc17286ef0d2e4074059864b046a0cf480481d901c606fc061819d1eda39f489786cf1ebe2fcc4da92bf17f22c145ae89d71b8108d617285410ddd07ce26d89a680c31a5c17289a503e6018417285bd0ce6326c4eb90f90f5d0186172859f0c96407405986970ace0cf480481d901c606fc05e80c3266206740cd828f1eda39f489786cf1a863d7c95f80610252161423482351fc20f8c587458582463a5a2b3c2e50b3e1506325901d0166159c381935f26fe0a6c50981e3022a3fec1c741f383e6150465541f38d2e0b9419e81d901c606fc0cd81f30f1e3cc22a0c2e50b3e4074059864b05ca159c381935f26fe0a6c18883131426078c08a85851ff63afc10e8541011220947af41f383e6336a2b3c2e50e060a6c1898f6a88430b9414d864f06220c4c3f0899683271acc1ca41518c6615942b381359d7e)) (q (ReplayFast.packedGroup 6 0x7cc052805b060e165410980611b721a5c36b84650b2a0a243cc8d790e050a262ca828920120e4480a82bc88cb014c46b43078b3e016c03081f30d2e1b5c1838469055a07942324469814a07cc02d830703ca11a22becb5711be2e1441c8b6a88d3018434b86d70afa455a183c6970f6e16120f9c1f30ca2078c05280610caa0a6c9bf935f00b60c1c57a8603084e11a42c681ee8ca301840f984b9a6be016c32a84b908821cc225cc29b215507ce052805b0b4a1a6c2e884b903e60cf40cf86511af21c0c45586108e07036c1fe46a995ce1aa44ce4651814a169434d805b09720cf42e8819f063e17ac30845239e42089a13ec27d108512e62d280a500b60a1c11384b91af21944156916b0a45194625c85a5050e02941838cb1009e35e446b83fc8a4702b41fe44b98b4a0a1c1138283060e016c0308651071a40b40ce84b9055a18d42748de9093512e60528307097235e48b5804f0a4515f604180890a471f441fe44b9860e0294030865122d6013c1548af5001512861548d10860f029428e8db90b49029602d8061014a4d7c9bf829b0caa0c1c34b86d72046163416c85810b4511a632a824d8536408c2c684a0814b029402d83070b3e018434b86d707160ddc381833d22d61edc11b85231b19018e2348063061601943c58e4d1c560ad425c40639f363e647848e531f063d042098063049912e67278df51ca60fa441244698a9a038495a43078b4a029602d80610d36029432686d70b2a0c1c14d93fb0b1a11240f74307814a165438882872012057e7db8390814b016c0308723050e02949bf829b21561954220880c814b1c8c14490070e46016c14382830512089c064819d014a01842748de9119242aa052d0090e46016c1438227014a0ab4056815f00c102b60299260814b1c8c02d828705060a2411380c9033a455403080a5023a04546f49201144211a410c84411192126c94790050bee00bc1a2885b116a1b74056857d0dba17c43a084b9098a379a056c0ad060d11a6234860f1ab91d0646981eb12111b7645b86dc82a31d043af81511e7d1d7e3c2800f0a6237941208fd900cd1d066dd800e860f0c1c4b188fb07c628e44fe8a3f0c8e170c6a947238d36016c19e819f037e02d441480610e224d7c9bf829b0caa1c8c7f18139059e11049d8835111711c8e32a8ec905b11c4634d805b0b091bce29787d6866f0cdc379839f07423dd2379ce470736391219bc8091c91016e19b806100b60b942a085a10b4a0cbc0da81af0b120e342c180c918b64c14133405b866e016a357c94d06c22472302c2ff011e4b4a2c5c5370a6a40b22bec065089512e66208b0d188e07ac37944858afe4fb2232c6510afe408a231c65120250e9e1f891930475016e02d82e50b4a17442d0858321b50e061c0839b1c7639141118df680b70cbc02d869d05ca16941d3868726390e9e03082a500b60b942d085a50ca21a742c1857f0c224fb431b868f0926359a0afcd6908823d6a02dc2e51052402423184e922761ab423182ab054a150417282df00c216842d285f900b6078c0f28c5b0afa0e9a02dc37720a60cbc19090731f6e46bc27583d702be1c8436e805b04022022231c06108820aac15282e505be16842d2865108c6359423a84652265118e34786890b16436a225c8db03d62552091c1231ad1057e71a892f1c1a36bc4c288d3020a2c1a02dc15f0dba112c48d805b028e0db4505444b925e36bc50543a7a2fa1d0401843819c8e37ec1118e3c86db3b849b88edc84f70e3413d4235897208d213dc267019108d655d84bb119d07ce2e880050c21064e2df85bd14cd0496016837c81c30384211842b1479038652f8425146902b646084c509822982030d12d00c202b407082e503e6064c80f812518b107ce03081b900c2038434b82e5015a138428f811b18b20ab49c5862f0d2206d43e38e86815b03841728977015a167a0afcf1f02be386a0ecc2df2702206a070c5a5015b02b403081f301c2064c0ec82e5203e046c09282ad250218bc9e541f3815a01840f9869b05ca19bc311862924aa0ab408d837683e702b434d806103e608d408d836d08e108d6056869b12e60ddc3568b9283e702b403081d98a3e14841bb40ad815a018407082e518b2064e0dc84e081c301840dc84e6815b1a6c056806101c231640dc87670d5a1a44307833d03b21654820819283b31a6c07080ad00c231640dc87670d5a1a44307833d20de07cc82181d883e71a6c07080ad00c231640dc87670d5a1a44307833d20de045c0f981d99f6e09ea070c69b015a018417282ab054a20b42d089730d5a41bc8398fb70afe161c2258636815b018428f851b09c202b4030851f0a361d9c34d80e120860ab4314866f070103860c38060815b018428f868905ca0a942d0857f0b0e160c31b8d1118b63c62030d12d046a1a6c03082e501c20aac056849d03b2145c87b847706db18b4221805318320dea056c061054a0aac11a869b0a820b9416f80e10b4202b402983a708c6078c143906f1f724474232836d1d4a44d471b880a88cb47dc02f90a320b2469a231c0e100c20b9411a82a5015a0e9c34d92810ba2306435686cf1a8602ec6ba43a78b421a2428e84630e464a02056c06105ca0b7c39080e100c20aac17282350d36150416f882308ea11dc74b862d0886111460c869107aa) (ReplayFast.packedGroup 6 0x3aaa033ce8700ce48a2234c5e513560be45a6431f863e11a20bcc50902f115f628b857d16fd17c62678441218611ca15cc2b919c9179617e82f51339175e018842701da126a2e7c049023d06b60d6831a8b8f17344ba45858cb2218c5f342bd822a047401887c9057915f694c830a8a4718540c444e98a26142455844b9a7060fea234cccb0b922b32033c04d0145016e02d806688bb18e425e843b20c5097674e8c1483ff07fc54b81ff04b911462e8842386de4d92207c363231a103a202c65d0fde3fb476085c515d10f1e28891c886db0db42f88147078d0e962358380853b32b44b081291689093614e824c874723c472588f68703228c164431f8b9a1714567430b848e06f2178c11d03c10af608e936280b7016c2e288ca85732e341058ada81473a1c05180b7209d0a7617b82fb1699093654582f5152d07b60f6824d19d10a2637486451da61d34228428397122ef41818b3084bb0bf44be424d8b8a172c62542359c0a2ce2108d0e31f0907fe17f82fb135507b62e385c5187507867dc9126831318ec812415f887620f20a8d1791971038674d8f0104463bf205fc63b0c7a31ca048c09112c1029605285c90b8e171455240a5814a2b642e78c38814b172c2e68aa880cf016c466406399ba33142938cac80c312c42618c1c80b717242e6894c806744b4031803300b64d7c052806700c20a1c144406180c60184019805b014a4d7c033811126fe167c05f81e307163fec84a92f2817f48347db916d0d4d019e3428066814b00cc031935f017e029434d818720dd029603080630caa4d7c14d937f00b6058c0528730817f018c030805b0b4a1a5c775859f05361212052c49505b1018e01981b900c5019e0c2863280c7016c01980630c5e0ab40c2806680c700cc02d80a500c61a6c837828702d6062481b81af04ba0c7a031c0a50066016c03085a50d2e3bac07080870106080c03190371a2e0aa4242406380b601842d28033014a1a5c9e786d906ee03847718151040615cc05a80bd018202fc407808300523bac199806282a3022404183e310ad018e1bb849d08f2435c245806281c300cc03080a500b6034c1c5859e81a7078c0f28aec814b034c02d80a50d360cf435980e10b2a057a070c05b00660294113872101c20ab4512913b09d202b46f340e180b600cc08d8187227613a46dc891e814b00cc02d80a5055a045c08d8111044e01842d286970c9a3bac57a8187030a363407084871171038643c83fd0bad0296126829701a6089c019805b00c216942cf86971dd60cf424e81af036a1bcc180907920aa1acc00a91570046045c029804b014a1dd40a880e117ea2fec5ed8b5903c22a720a8c3d7145209f435a40e18a4213fc0ab8c0720c21ee488b8aa1057a2d72052c0a501c20e0467540e181c210ac0ff88151241038667180e10ae21f043b58777074610141d240e186c21abc6408a4916e22ae4032870a814b33342348ce3014a0ff41df80e118da0d842b884b90f721f043a5876b07460e942fe92a308b903866348cd7159e082c8b040a5814a15c492d80e081a7089c14e8fb70066016c06982ad1bba075c126811711ae018434d860f1f9e0544178872082a34fb4775913b1bcd034e14e907300b600cc11382a91f6e4b1c02582b9018a04f434d80611d0218d41418629273609348aa82690c16183c7e786910a024054915849d09d2165445a80d302a23ecc0f68c3d08464ad20f6c54d042221a40f64151a35605442b887c10ed61ddc1d183a5084608d44818065146508d685a8c1a82a3054411a40d3a356034c1858469014a204c2b887650f820e943bb845d216a08a456342b98d3640b40cf8c5c853b00cc02d8061053a0ab408b81e703ae169434b93ed1dd50a76126805b00c20a7415481e71d02012c80a83fd23560ae4390869705e33bac24e878e857309341548e81053a079c02583fd04d2016c03085a50d2e3bac24e848f057203843b2876b0f761f942b882f101a509de13b8f02897315c43e0876b0eee0e8c1d2840508560c2c22e916108d2082c56944698afa285222eca5d00ca2502202ccdb190e142c22e8fd912bd0e0621581ff129d0c2e5b58ab30452319a178d13f19d50af617b82f081c30e8c1d2830b00ca038215cc2b9057a39ec1c0842b0ffd0e068178c72857b318c1ad8c2c85731bec052835d06c210ac0ff88fe849b00cc02d8a24846b0d741b08aa284230f8c41241ed98e20d6c61b415196be0d741b08229182d034e1fe83e3185902961ae8361182100ce02d803300c202943a180d30b4a0a1c2d085832269034e02d80330c5e0ab485f8067a02a4032019c0a50d3a016c030803326be4dfc033865505363f0406993fb0b1a112412681ee81a744cc27e4067806612e40304033814a1a7402d82bd080a0cf40dd80330d66034a019c0a50d3a016c20281bb057a13dc8d3833d03664154379852300c217e43a183211f6e4a0427e90ab055208449639079063e1c840199017047a09940a8833703da1b740338de7070208d20a8c49d02a209f415c415187820542202c0a5057a016c0308287044e06cc8168743060f0e342d042bd814a016c03087430b49029602d80b301490a2684a8623056507ce344868700be375420240a580b601840f986970c9a1b5c052935f26fe0a6c2f290230b1a4ca44b582d8814b))) (q (q (ReplayFast.packedGroup 6 0x17923b2c6530ec9163634d85970b450cd632a935f05360b542c6878f0ba606140c390a506691e3e14d865505aa0b648b2935f26fe079c7db81d70f1e0f5440f81851eb1207e24a883e8f1f17440c29015103d163614d865505b20b548b2935f00664dfc2c6844116c2084c40693ad0f1d222621d845a804b0a6c060864f004a1b5c22086850d1a18dc68a9206804b009c444864f00492226444935e90f319dc54641a3853621e482181e30345222614d864f0d2e00cc41b859903450a2631d828890f30a6c839885da5de41443f082d7018604fa40ac29b2086045c088816325dd068e0d192e9102337ac97741a385ae0b540d18dd0891349541bb42cd89120b32407c2a32659202e31886351a49186e21d83c68c3322c41bd847285130a2430c861b102215aa3fdcc4f06c632223ebc80b1f691e3e80a8f588ecb46dc07692ee8ebf1124694473f810e020c11d40258536009405e8e0f1f7d1cc614d858d0b1246da388d2c3146218421c3c6550536078c82188a30b1a0e1c385d05105b11bbe97c918505a9142e06180c50bed12fe31a820c88e315bc2b8855f0b8a1c42227c0a5021d0dc6290809906e102960f081b9014a1a6c01981e1089e1274385851f02360f3c2388df90eca18b411c444f8066078425f851f023649dc2d6865b0fde1fb43dd878d0ddd0f3e34d85d106de3f42052c1e10372113c05281e503c600cc0f0870b04f2407c28f811b1f720f3c93b83570b5a376432e87ef0f76142c88c470b895212fe22786610fde1eec83084be8a17172c62640a583c206e422781e10a161d9405284bf207242c2285c1e1089e029484d85610eca12fa227c1e1089e142c19c833b077a078c0f2808715da00b48c1450b813a4f3c8528f7889531f5c90d444f83c206e425487ed0fde0784019850b093a113c380c36f1a59113e32c88c7216217fc32182991a66480433c844f176d142e25487ed0f1a1fbc3dd80330a162d84377d061194e256c5a08cd9244e3302285c4a90fde19e428587010dde2a02380c7bb20c234cc5ca46ef8c8649ec572450b8a162edc5608ad28cf31eec8308c828953198432e86430951184e1db8ff28bff1d7c3988b6a897f205462444a9966242c425f84a9160a2d8459045758b9a06220f0c1e1021d1016173865083c3078401984050c2e190c2d6899116c2261c58c8575216219843f7878308b2041446d45758c8616b45b08b1911b62be416184bd0e01101632e87ef0f7641840f084050baa00cc2ba851d06de2d842018e9702022d044ad87fb194d15d64f98c83198245a44ad44058aea17fc93e84048bff1854309864315022cc44c8870b0b9a143c0c444058aea00cc0f0840516c23b5c2ff897b13e633646e38cf48bff10142ba803303c22d8476b869b1832275c5ca89f30bfe1bba202c97b0aea1cfc20283d11fda27544e48eaf18d9101633c867d08091cfe32e87ef0f061eec2ba80330cb226fc2cb878f0e7e1da62e685228e7f231c4bf8acb17aa23422bac03303c21a742ba86730b7e19fc93e86170c8626443858b191c32236a33fc36f179a219421a93b3217e0ff22bac03303c21a7431d8ae513e647cc2e682ff07a219fc641836f179a2194292843713e62e542ba8cc08cff4d044ad46218d3a3f0c43245ff8b7e17342ff8ac889db1cfc28791e483c3043c27681e10cfe18820f0c1e110ba00cc2768a41161e203c32185970cba310c3fa81eb0ed22f42276c4ed021d21a65e182fd13e1218e5de82fd13c921768ea852290b71b2c29142138b2e084a40dc2ff031113b60f084ed1036217430a85610cba256c42d8cf490372cc440d8cd890bb172c860909b0c86130c46d485b89861bca423c70d26f513b627687c78b2e00ca276c5cb2372485c2768cee8c432c3c3218fc90ac231220f0c1e1161e190c93e8c4883c30784087431989b20c620f0c6210c8600cc2e590c10cba15843f787bb0ae20d8c4dc852312f6078c0f28c8311360782310c0330b961884291870b03c6079442381e10f8d20f61b193389073433c97047db8c721d443a987db0de920a628a8522904b241c48b835b11ed0e8e8a083a28e77110c39d475785f21d5a411c251111115d617c857488b7144422d481b8ac2477240accd910be320a407c5cb0b8a3132291c3d10a45202e1b1835d17c5202617b8adc8527038c14944f181a213c23b7c76f096212b447e476f8ede24c23ffc0c720991f96318862b1921107e20f8d668fb7184c88a47d7896a4a1a3e3c9911632236c6db84bd0c2a387a3dfc7bf2192267a291c5231fd91efe17b82f912fd1e3e63f878f18ed1ede22c8b728f1f441c55e46a1a0e6028a27fd04f2415028e27f8e870096028a1e2c6a107890c163e485688327064c182478b82b20adc11d47098f924f7a107c709041d1c0e17e8d0e8d431a845e386a10e051dd661d8cb7078633923b5c5db21cd16de2db90608ad33fd42b444ff89fe48821b9d01f02363a5c1b9836b1d1d1d9608d851f20e63a1c0da8ff08ebf130c46e474b97b200ca3a0d1a326a91cc625e88de8e47229c26189c08e2330fc2e58cde8e171f6c17b896e8e0709bc54b46f38fee1e0441746dd854a3dba15dd04905761ee235ac39900651abe1b18cbc8ca307940f181348c8b0c945938b230f7e2c7a15dd035057518ce0ad8854864b262c19245e5823a) (ReplayFast.packedGroup 6 0x15c0cb876d0ef610b4305c3dd07c2405c79f40f580f63d047a2840b019602ec05c80b501be504c7158f3900aa182c79f834d0e9201f40358f2301ea3cea2b5c0051e8d03d607a8e2b006a3ce42428f41019602d43af8a370d761b0c88487150e3e15aa3afc0f51b1234ac9878655091e12547a188b9029a3b0a3a4c4851e82032c3bd842d0e3f0a441f48f470caf001479e460b9c5600d479c8f41090a02e427885e1843e088c10c8f34890b3d042428f43074214ee06f8e2a890b02ec2428583203a14ea242c0bb1b12195c3058f3d14ae0d146a18573090a123c77a85e10e1b038c79c45e18bc21b7606d8e9e8bc33d047a385fd048a3d1402b840d019602ec03d888310461c3479d85e1130245b4421460b8c163d0232bcf4110fe3cf4305c39d203a38aa304d0e11e6917de783821f044615e644f8f348ad7024c0b98dee8a7738ac7a0839d14ae3cf2254c26f1d750cf6850833c888f1664019441d9c3a15aa1b6cd4507790d661708fe501650ac632782e10562068a1aac3a110e10b6e96282da85a7147c08d8e9685974c7c34842b9a30a0a6c9af82df03a61bbc97c86551f190976170864f006605b42cc81a282db1c7c01940cfa5c6113c9f740af8d32156c12e80af019e16548208033173e146c4da8a2f160a2fcc601863316b9033e057825d019e3032057c60b015d047e3238b44815f1a642ad851b015e178c74485970bed02be08f82a50d32156c34788870366047c96e80cf0b361d0416f859722ca146c3448b7f0bb205b420e80af2122229c15c8609055641cc46c813d0f721d7c3a482cb0af22d12165cc4106da254a0b6c70927be0e0c32b411fa2ca033c34c855b0a362dfc443860b05960ab408f81bb067a3cdc20e8014823f0ab40278fe31b3e047c16982651175047e156804f1fc6367c2cd85f925c60c5c10890ab043e047c0b6882c85971a643058597053e0a6c1aa82cb004610741cb84eb11910d560d992fd06790b2e34c855b0c1618a431a9165019e146c3448b7f101a0a6c2cd92e3062e3c8496388a31f0a3b44726814d12c1097634c855b0d120e6422382ca819f196416580cf110e1a642ad851b0c121a3c5bf860b04ba0d540f090ce86ab1a6416f829b067a4284855425d910e1a642ad851b0c161a3c6a288a70a021b2c1aa85970a1609740de43559802465c60340cf8c16196406782cb8732160c2d040cf8d32221c5bf80cf148229a4526899314b1033e34c855b0a36221c3478d9f0c1217e42a282cb22ca3dbc3da80cf05560b7c29d92dd1e9e1024219877f0d7a12a427284eb005641cc9d388a68597367c8b287b50d32156c28d88871b3e182432c86890bf215147b786dd05561e14067853b06aa08047548f7d081610cc3bf877d0d7a442451b84e51d120b2c1734355910e1a642ad851b0c1215142fc80cf0a763dbc15586590d123d4c750840b08661dfc3be86bd221228dc2728e8906b20b9a067ce491bfa39d471a80cf0482016403d840b08661dec03e876d1c4a065c0b48e1a859705a416583551e550d660b482cb1e4a0d561aa83591e9d1ed67a88f7b040239ca3c2c0011dd23b947068ecf081603443c284330efe1af43da8ec70bc6506a223c8c321ae3bac326802d088e126c0ce8d130279153e287854e80ff01fc5f841b5836a0322483d0af15b90106011804101660d3483a805e8083010403980bb20b207ca481c033021d23fe2e4923891f70b841af48f7a6fa156a472c0e7214d12a63c28068812312a404848dd9846310c5878fe9148122d601982e6905b39347bf8f831ece34fc79d460981b6469a1e5c68b079517ae7b98f490402397a033c51f252a20b422280668233046c08c851f0d42046c80f8119116a079428f8597127e0dea2f4c6092055046646e8119089e17a480a80a903cd17a615090150d0a4bd428f85d11fde017c200928d00821a9c059861105560b7c2f585e91aae3a1246ec44f202a4a342e891e90a3e3fbc7dc81f5088218d431693e108ce22bc6b18e8322de1ffc9dd481b8abe173440d48d99b2231f42b8415182a2328a46bc4930bcd234e2498ffe919f146c2ad48cd862e017a41ac31704ed057626c812e803b00749c5883502b908e6025823903cd230e2c18de2917f10241ef87a68c5f18bc45f88c28beb3a8ca0191630be922fe13a826d119918be137826d11d50d7e01982e70cda00cc45f83170c5e18ac31682e706be192c4698f69119d234e18b805f077e443c36848cfa25a14f4356852b233212ec9e948bf80660b9c336866906be0a94467864b006622fc75185e6917f192c28d88be846f08dc14648cf80660b9c1af82a50c9600cc74485e6918f4e342ad48bf9d72156a45ec0c722090d7e019835f225a0c5c98348b7806607021aac4f706a9207e7888d4f029a052470a418b903e062a45ac51f1d2d22ce98988b181860a4a1ebc6951f81049600f812486ab0d541eb435f854a00cc173866506bd073e064830d033e073a405c62710151c6e1df871a808701cc36a80428477357c8a3823a915f14846dc4271917a22bc13888b28eeb193c0d142b993d62e3465b87750572056c79446258c4a1f92151d2c50062083488e82a2915704e44078d2703f1229e83d8fd2903f066c989480f8caa203a3afc8bf06da28fa151c2a30ebd1e3e98184008e23074438845e5822a)) (q (ReplayFast.packedGroup 6 0x131c45f8479034d090e06e822d80ae4cea039c05707360e8479e8e2b00a201ca021c0dd03223d0c7a08057045a0e6c1d08f3d1c56119c2368042845b06447a18f4101ba402c7a28547045908fe99d8e2a846322a48a98f22845b003447a40dd83223d0c7a080dd075a3cf400683b51c564efc3618715042e22fc79f9383202e160c1ee8f47081a1e9a10bc5470a723d120eac3d51e7d03765b083991e8211340068057076a0eb47158f3d0f7a00e49df901701421aec79f83e30df203720c8c3b10321073686a8e2a834f1b3c79f41919e8211ac79e80138026060600688fc8027015c1ce80131c5505a69df83df06823ccc35d403d801a14e401e40dd86820d9201ed2bf1e8900367a0800d02b2003402b8d891c5600f406e8ec3026e061485f85d503020644496816907e61a442ac88b6832300cc8684181801a037476190bf0092061409b8e2b007a015c0c0819d21a23f8c31081be830338ac1d8892c82d342fc0c2813707b645ac3cc40dd9c5600f479e8147029a3bd47a1819d091e0ec49878f23073a1b3c5a98f3f08363d1427a8bf2807b003402b8d89007a3b0c0a3814d1dea3d0c0ce848f1b2e0eac0a1880b1ffa4a9201ec345026e06141fb83f9218a067449683ab0ec5003601e8f3d001a3bd40b48e2b01ba24b20b4c03d1e7a03d602b86d480231b54715400d801a42cc7618e9f261e3c8c0ba819d027e039401e8f3d00220eac1d780f51e85004668f86cf1e8a004479f400d833a00f479e8057001a04f4846801f1d86123c7a1814d1fba38aa07ac14d1c55021e12c84190619003601e8f3d001a3b0c02b86d51c560534037c48f1e850036407819d00de00f479e8e9f00ae1b5407d80f5010a021c0448f231e6a3cfc0068173037a0ccc14d8788801b38ac01a800d0ad503ee6c48349069620fa07ac051212a0b6a037c03d1e7a0d140378057007a3cf436a8e2b01ea3d0c0a68ec3075a046c16440f5807a3cf46c480f51dea067407d8399068a365c24783930286049e4058ffc81f703ec037803d1e7a049c79f8089068e014c0698d20824f01bc0b98e9f00ae00f479e86d51c5600d479c83e1081201ac2fe856a81f703d477a848f216503d602b803d1e7a1b5471580dd828e3b0c23587e280df3a7c02b803d1e7a1b5471580351b1201bc1cc83b71e8624b40a6819d1d8606fc0de90b30a5e01447f185450d3a110432a879706de23dc4068f3f043e13c2037c057007a3cf436a8e2b01ba01bc49640dd80ae00f479e86d51c560e9476181471dea01be0ce8033037901ae06893d9012500f602b803d07320e740388e2a807b3a7c1f48357008a00f4035909500dd01ae05c8e2b00aa0fa4068807b212a3cec035821f1a3a1b3488487150f4e10bc2a285f911660374175818d232208b412440dd8676087c68e86c51e7602e46c481af04fe0374124825104623d1c3488d931f9610640c08ec31e8a3cfc0e68f2281bb3cec068807b0eda06540c88ef521d63c8a035d0951e7602e4715805507d2034403d805700d605cc47186c50d9a1c5421785f9051e408411e876d032a064477a8d351e4501ae84a8f3b017238ac02a83e901a201ec02b80dd0ef61c5407a80fb051e08f43b6806b032a06447a28ef5034e3c8a07dc0b901a201ec6c480fb1e8e09443b6819503223bd40b48f2281f73f2c3038557015d03d684a8f3b1c56015403d805705d606342d4825119f63d1a06ec7a7085e15142fc87b080df3cec042808701123c8c79a83fd05da212201ec0451c563a7c79c80dd0ec2011479c8e9f07d200f41ab806f010e022479a8f3f07fa088c1a0885709e20d9425b83b11e8503761f486c90efe13cc110821f044615e47a3406f9e7238ac1f4807b1b1201bc761804f01ea14bc859865501ba12542478ff50942175a07ac0551b123bd449683b101ea03ec7a387d311860d4415493ec81eb065c0938f4509162fb2037cd89029a051c7a18ef50762365c2479125005a03e47fe8392808b011403740cba24a3bd205cc40d08163d1c7e58f4480df015c037409587d21c3a02bc057017602dc05c8d4701c63a7c79c80f503aa1b2405b80b90176351c74f80df1c5600d47a080cb1a3a1f1404a8f3d1e7e0f7474c41d583aa3b0c05b80b90176351c74f80df1c56015c24286bd146e051c0a68ef51b2e3d0a0eac2a900ad03d610f82231e6a075410b40dd8916126449640578dba037c71580dd1e86015c05b80f5125a053476184991ba103d607a80b50176015c05c8de91e72037c71584850bc23c1a0d2c4091e7d03d602b8f4107ba0f841f48f3f26fa3cf206ec057017602dc2a9853e80af3d0405d8d891e8a015c2a38f4307620364442839481b30ec424684871d79015e7a2805701b23cfc1a680f51d3e037479c8245047e3d1c79a8263012e227a07acf451e82102c0d286cd0e2a03d438641a59e8a015c29d80d91e7e3d04205870d069a121412280f51e8e1dfc13186bd07ba28b413584f281b33d0420582910efe1df43b085fb22121c347a08243048a08fc79d8f4701b23a7c32b90d911c613d40b981a51e45036606c8e2b1e8e12147a080051e7a00e41ef834115e216dc1b34291890a3d04065842d07c20f7c74f8f3d01ba3ce4122856a80af015c36e40f5890a3d040658433052217e46978f4680af3d047a2840b090a032c03d80f51dea) (q (ReplayFast.packedGroup 6 0x5e02687d08023001c76180e501ce032a004c0091e720144715801700a6001c761804301d23c8c0738ef5001a00443d2821f04461822008c06f261d002602880071d86010c0738ef5002e0044023821f00120e640378345241a0e3a004c051008e087c715801700a6001c761804301d23c8c04280e71dea002407280111e82034401d800d00ae01f451b83dd07c21af479f83472606488c0e98f451e6a102c04382571e8e3cec0cc807e808f38ac0038ec30086039c77a80e5001a1e9403791248087005c0038ec300760034023804300a238ac8c58a3680a303d400b4047808e005c00680071d8600ec7a08f431e7e0f8402880f51c5501461d0807c808f3d0406880071d8600ec00680471c56014479f87d51a9101460288016808f0ee400bcf41000e3b0c01d800d1e7a238c36486df002e0e6c02340179e823cf447186c90dbe00340038ec30076005c023cf430212001c76180e701d23bd474a8f22802f238c36486df01a211544038017012900467a080d1000e3b0c01d800d00ee3d0c0088f3d0736115447180950d92005c096401180ee3d0c2fc8f4101a2001c761803b00ae0d140088f3f07c21024049806b0d9a0e641d087151c5610c402383d90a8e4b947a240118086015c00880071d8600ec00681db00f901de7a0807700f603440038ec3007600341d9848b091e3d1477a806d01ce1b9c884908511c6024c0858f3d07ba1134023884480f701dc2fc8f4101a2001c761803b01160ecc3678f3f07c2102404986c50d9a1d6c38a8431077215141d986cf1e7e3d040068f3d07fa436429c8f450a4e240203bcf41000e3b0c01d800d1c56340c79e807700fa0f8479f805180a20eac36740779e8200347158d031e7a17e4068839900860d1443f8f3f07fe3d146a483e10d921b3486987150862151403692a50b2a139a036c0071d86003423c848f278a3bd2028c3b708f2001c761800d00864ed42478f451dea065c97f90010d7e28dc1dc8e2a80870e6402b8051008603aa028c39900ae3d14036807700a101b680b83990d9e11e420a805707e23d0474f80d1081601b477a807700dd01b603d80071d86003402b80e7032e368c11e86da80a338ac1cc86cf08f2001c7618037001a3c8c80b83dd07e23d040378e9f01a23bd40ba81910125010e1cc93b501ba3d0a00cc7e3003100d61ee83e106f2013474f4013868a0eb41c7841b1e8a03149528f411c5636247a183a117da11ec0098ef48033006479e85451e82015c01a90bb1c5500d600680351e7e0ec43674035a77e169c45f4019800e3b0c00c8ef501ce3cf47a08f43001a00d471593bf0d76421408640359e7a3d047a1839b000e3b0c22a800d076a23c200cc19d0306067479e8f410a8a00346c48e2b277e1b0c38a88bf1e7e4e0c009c5870afe3732003c0430032001c79e80131dea03b47a0816500a2439471580350b9e3a7a009c0071e7a006402180571b12004c7a285551e8205948b98e2b006a01b474f4013a2a63c8c0098f43001a015c10a90010d7e07340038f3d001a4efc7a0406da3e23f04050405189fa42ca003c00700a238aa003cf41000e3a7c3058035801a004c7a183a1146e1b0c38a80cd00861514216840d08123d1c79f80890bee02e479c400780263d0c00c800d00ae47c405083f107ba3d0479f840900a238ac06a83a1006a1dfc3be86bd0bf601a4036800722d608cc1e6800504f9014602880571fb903ae03b8e2a806b00647a080570142004c7a180430a8a03541d0803481bb0e847a040138762004c79e846b01b9004e7a083b10025006600c81851d3d00d61ee83f1034a10b200cd1731c5600d40778f3d00a205cc021800d02fa06c40dc8f2300323bd429790b31e8203ec037807d07ba0f840ea406f9e8238ac1d0806e803303ac0c78e2b019a015403d800d1e82058485e80190262102423c8f3f075a1b3a0b0cf411c5600d4066800d0d8a1ae46a48093146e3cfc1ee839907420d1c7a182950d9d00660c7800d217a05c43b686e5003208f418482af062a3cea077c17300ae07340068d031e8101f651b80cd1a01010e03e8f3d075a010a03ec05702c206347a2807d1e863d040778ef50086003410a90010d7e4efc1da8e2a81df015c0ce90d501dd06368b9818c832334e4454418d80ae06847a080ef9c5603bc0df416580ae0f741f480a11d3d01f67a0804300fa0edc79e407d80fa45cc715407d801a015c02a80d5277e1ae485e817101de0f040df8f45031a06740cd819f08163bd47918f3b115203ac372807d0612237c293816481df00340b98185034d010e021800d00ae03bc79e8191267638ac27084791e824efc35c90bd091e3bd445481619e4605f40b041a79a063a7a0c8cf43008644ec7a180430ece06440778f3d001a015c23c8eeb0d2e3d041168e2b277e1ae485e84991dea068445481c302fa3c8a0c8c057047e3d147a181910a8e3d020c8c00d1e8603bc79e839f11e903be02880430fa1037602887d080e7210c47c4043801a3d040c88f4301ba01cc47a81a7068a3d041218e2b03223d0c06e80431dea01cc00680570a8e3d1420d81a1071e11e40778f231152400435f8a371d3e06140df40ef82fa03ba0d3c2431c563d040c88f4301ba010c77a8073089a003479e93bf0d7242f40d3821708f208c20d3c00d277e1b0c38a86bf0e0e) (ReplayFast.packedGroup 6 0x6640c881190c4e3bac6ed87c100f61e043bb90fb00662c846c78b192096266c46d88dd095620ba070c199032225dc17180e116722844540803d025903860ce86970cde18a4156804f21c225dc17181911dd6069485990bf00f623045038a5114c604a425580e0834b1a5c7db89771dd648341cb419d8d2e19bc31480330c46189c0dc90ab2096145c37e419b96720114534419985c625dc0c88b4321f60114539419192ee064463f86970066166c3378629055a0b8c4bb8203033606e40cc86271b060674026882b06ae4eb40d281a71666279c4a48ad50f2230d20d3c4710f861cac5358c4313e22b841378604834b2cec61f89ef12a21e4456f419d8d2e3bac1718b80833725dc66a8697033225dc77582e3167a266c4aa812909563c2a0ccc69712ee3bac65241918d2e25dc7758ca512ee04640cc8ce119aa06e44f8851303221f043bb8f6112a906666c787870e9a33840c8d06119dd046634b866f0c524522030c8c5023206442518ed700c206643b7819b09622074026419b90f609cc08d90f8833316fc29141918ac219cc03089130aea244c251844f05f6064476587be832323b42588bb48233256c2588ca680c301840d2819b0a0e066424e8191023212c4611411992162404320819d1bad01860cc849d032206740308191033206945be8df3098a12b433e865910a624a408c85a4834b06640308191034a2df42c241a58336141c430419d86ae34b20cdc19b00c20b0c32e87ef0f76418464784b1126d066e64684b1126906667468a9b00c24a6c22985050586375a0c8c191096222b428484b1127506464e98509192501864eb920f24ba064424e81990962322c283870100c1066692e89330a0e1c0448241918cb2140c491418d8a2e406c9b784d9083e0c8a06fc15901be1b540e34187830e380c72441879a8213920c2c71d0dc5021e17b8677010d060e26884dd11f5060633b82f51a1105f617e87eb1cad05d617a8f9482e329ec0528a7e82df407c169410b8c9a0a9c3e4857b23be14a408584630b3d05a61cc853111f6135419b41658b1243ea0b0c63b0fcd04c62e5883c802716f4009412da20e1f7c47f4127831e1a9208fd0ad1ef100de17080368217189c22088fb0cdd042626d81091076259a084ca410a2a25b407dc4db203e046c139806681eb496434686d681df166c01940eb85c21dd2074c4411fea0af203cd14300f10396765874a81bb147c1b940a18a0e028206ac2af089d03462ea83a6819b18ec35740cb8cea117205cc5d1113902862e09244812b1444207409389be00ca020c041264d02366698b2e80f34c0403c408b8f061e74021408990da35b41ef87d8810f172437b408186de19fc85f83ca80ff1b4c539407d8c5e09c203dd0fb008901de76a866d1dc901ce3368e4080df0b84327829b262202cc6de406d8d8e36e2035c5610fb101a61b7851d09b2133c08d816320e642e47418fa1211e3a1202bc2a11d7d0156082936680a3461c726404d84e6078c17840478e9e20ca022c1eb0009010e21d8374807b2d0c59e85db168100ee28c8d72806f193c0f28359007600dc01e81a2806f0a6c0f28359208600dc98b81e3041a167c2c981c08077166401d403d83ca078c821873102224c5c1f7834f15d900ee01b82b10b3e199c3ba81e506b2193c0f1904305364c5c10684270fca1b840d58ea30a7d00de0f283590c9e410c3498595279641043ba80371e42061c1c34037853628c424782d8806b43ec002401985be4d7c0c2833c8027176c13a860080231ff4516400d91020b72004c63f023d001e25b9198800b001400383ad1e79001e0048f43000a0e640038ec3008a38ac01b90151e7e003422a81691e8100261d88005808a38ac0028f3d05e60602002c045000a11e40098345000a11e41c79205254a362400880091b2e049c745400988363d140228e2b1e8203547a384070ae6015480a8f3f0102003477a81970032002479c85fd048a208c7b28f3b055e1aca00cc0451c5603547a390151e7e020479a88430496211c441400988363d1477a8197008a38ac06a8f47018a031c02a90151e7e02040038ec3001a002435c86bd217a44a44728f3b055e0ccc18a400988363d1477a8197008a38ac06a8573000e3b0c01b8055202a3cfc040800d00ae4b540048f3b04a2208c2fc8425241a2a5410f808d1d3d002606280c706663414866822f047500160038ec3008a38ac02a90151e7e02040068057000a3d1c2088f4101aa0064004887f091e3d1477a806d01ce065c37390d31b6244a403f9109047a091479d8f351e720ccc145821f045e1f1474f400980123d040228e2b001a3d0c1d080351e8a151c47a40359e8201147158f43074200ec00c8009068a405479f8007001a015c0d0849311de06fc94a80348077006400480451c563d0406a90151e7e00147a38411000e3b0c01b800d00ae0f7401d8f43074201a43618715044210b479c85471e8a068420d8b7500e500ee0228e2b1e82035480a8f3f0822001c76180550102003402b887f091e3d1477a806d01ce065c8698db1225201fc11e82451e763cd479c8333102e0a2c0548fc6803300f4004c005068a011480a800d1b1200249528019071e004c2c3857f08be031c31b892b18ca210a004c0071d86406c01d8e9f001205cc0ba812502de3c8a01dc0072036))))) (q (q (q (ReplayFast.packedGroup 6 0x158413a81290b8a1134101925d0d2a2e0c1148acb1f8210740019248840733048cb82f51705058613a816123f905a617e93a30ea2395a094cc2b238e330c2e2812917e6296413a93ab0fba4ab440941299986296413a8c2b06c643a42cc83c8808b2ee410f828d198601142e482fb14b209b419587510252070417d8a5904da011419587510f7617240b48c6124ba18f40ead2010de905a608d81830a3e11dc1ab8571197104a66d68dab0dea0704512925c808b2964136804514b209b41708b25025232ec0098cc0825324ec2e48a590b322fcc0328cb9040e1c4c3dd912d0ae20d5c0b4404592761a5452c8743008a32ec32585990cde2fcc032912d00e501162b98775192624ec52c8b25025201140ea8efe83b729641578203198a111c0ed81eb1975080e15780a51971076e1728447006907560a180c32829074e1608da6839b07ac46d41a3998e296c0f58b2682f7142433a80b51142056c0bd852519da018c31d851709b24dbc1398cf9020217146bb8d67179505ee0ad82f90a1219d405a88a1039a14e494c827321aa04042d5915f02f641146508ca90e0a068a0e6c15b02e622846c08d7f039a33b40e0915f04e633e40808480839b056c79880b505be3a2c14e8ef2838f18f4402419185f606420e1c28706da316a0d3c1a7113106ae1ab816e834f069c44840f18ca603c41a98030834f41843e78d4c834718ec8a240a78556034a049c09301c100460e185a10022029c18c936b0381029e008831926d6070c6798321172233840d58cd480230e64821936b0346188c31381c319e60abc236846b06d60dbc0d3869b0b1a35748b2906f000a0ae403080a71caa3d74758860f1ede00420d3c1c7034e225432841c78d3215f20d3c1a71885070e3ba864f0d26410480e80b303860a6c0cc82cd0e15070e3499041091e18920dac02501d506ae4f8854503c206ac63f8bc304aa19843f7935f0f0604046aa8cba8357151403481e115c2009454182f90cee421c2df8cee80d306d422781ab1d9619640d581c3089e06d42e6821f038e1fbc3dd80688357070c22781b50356173410f91b913e2194c0e686cb13ae148a0e6c29b006641cc16f938116c24bba0e1c5cd043e070c8ea87bf0a45071e330849d20763b5a0e1c1b50236147c10f86a080d3147c08d90731d0e15c404c83571a5a01a45ff41b5a4ba173422781c326be04040da82f70bfe198484d87ef0c3a1e0c3db41c3a5b606d692e8768835705cc0f082ff0b9a087c29185090a1e0a6c0d5803326be0b7c9c081b5067e3f220dad25d0a0207848dc86150cba1fbc3dd857106ae442c3b28cd483570bfc2e685230a1e14240d5833f0cb906ae3fc875909da1ac44d141a7834e172c0d581b505fe20a20dac1a713ca172c286885a8357069c4bf85cb0a2a216a0d3cadd14d22f044f6826d0d621c9c302417b82f61e6c27d41a5835e06d20cec31117ad025e80a8025016a067480d81a5099a0c5c3908097021e4b8c173933b1f0a39341d08f82834b06742ea8517080106760ce80b50e5a04d427e81c0833b406c0b3c1c1026b046c05a803302ce147c80d8135013a062e0c593230e8a0ef20b3c441068a4b0209ac4412582147c05a914b06f5044e66881eb165902d6012906b02260e2410180b5017a06f2089c38903c604d41b58ebf24ee1a3434785f10882449c85b906b022600942b4864d05ce059c143858f0c21059e09a836b0226110485b85690c9a167209ad10b0d1e04d439f905705560e0c32841358712133c09a80e1050e167209ac02520ae442c346816705ce013c0f18b6120ae1ef4813901707060f8c09a810f10cd059e15588368247174c14388a6822700945b08689221647dc02f86b30712295a012c4410caa0a6c0128b61099e044c1b581230c563da41ea805f07121954828860d00a604e47f280e882470a6c01281130caa11041c4830482271954220910b0d120e241c1856881631a6c40c4025816200942d040b183ca06740d280b10556203a058c29b02ce19542208ff5024606940ce813905ba175428e880f066202c480d81c08163175428e829b022602c20d2c1670246175428e829b1fde3aaa091c19d08820a6c0b38d9d0caa00941bd812308ea045483481a48247110414d81671b3a067432a868f024604540d2c8b9055602f439f8033228e0b52091c167053611046ce837b0245067614d81670b0221020b3c68908820e2c1c6901525e6059c23a912d0166342c806416788821a248a5868706f63fbc220868922960dec80a862b0ca2078c988900d0556027415140e9a02a02cc83e805e81a3400c059402581a20a6c92c84d10882366432a835905c2009407440d181a2134414d865508821a2423687c90ad21664029861881a31344903868d208102c622084752036027498b80b102ce4c4c0688400833745940594199892235aa0c8c55f0ae904b659a8cac81c30b9407041198b06162413d40f789d603dc8be40efa25a1ab2070c0ef0322046434b866f0c4625dc77582e3033200cc10190fb01c204b40dc8fc1009a066c46a8ddb0f821ddc0ce807b1642264446d847d1631067652888c11ec22932096c6970332064477582e3025a29a45088a5114c6376c3dc878d1182489c52c412d92ee0b8c87d8191025a0114598412d92ee0b8c87d819103361a5c337897705c6) (ReplayFast.packedGroup 6 0x1840618bec804f00dc1708026803700546038015180200dc1708a2f006641843a687f5181a006c3308025256100de01b804f208500de01b85a10ca60a6c0389165016600540e888590b0218dc7dc80b7006e00546008bed181a23cc061c6411b9d02de00a885900e20a6c05b81d10336410c08b8037041a16042d040b78caa01c401b9043016e00942d081e522ca16040599022816f410c928807185360ab40388033053602dc32a82d51c1e203c01b910f01664fec2f285a080e30a6c05b865505b201c482181170336125440640b7a08600dc14d87650b4101c601b829b00660ab402785a103c6194c8db82d501da383c06881a9006243748ec8dcc806f00cc03880b70e86009401b40b78536193c156881100e245940598d9f03c60a6c156804f0c9e005401980b70d161a3480886930cce152c15e859f0b02083407886ef084214e40bb8f5f093d02de8b280b30536193c06a80bd018602dc06287e10b02073c31b40d58c9e0a6c01980d522ea0b5a06ac64f0cde01c48b280b305360ab41678dd1033216042cf85d30e2101c601980d50c9e0a6c03882d904c222ea038cfb700660354440807101661ffc327829b1002179a06ac64f05363c5416a407580662e7a013c015181900862e2863b04ea05f200dcaa1180e158418e8b9e802b008400d801526220d1487a829b0066009c03a80d51c1e368206ac015068a00cc14d90f50036008406c80d502d1036603a83452622009c87a829b00a61eba03ac34521ea0a6c01980750156031c3ff8a0905b9035606387ff071a4f5203ac01f024a00940f34027a1ea0a6c01980b3023e0b743ff8391071e11e40944021802a0d1487a829b0066009c010813901f202ac36786370ffe017a010d31100421254074883e804f0054013857f2549009e00a834521ea009c3158631004a49d2013c62b053636f200dc01503ae00ac988834521ea0a6c00d8021092a03a431b40218156031409f401b868a43d414d803300360e441c781f508f20b640948020803700ac013834521ea0a6c01984150ffe017c00d82dc804300ac0138021068a0a6c1c8838f1d560df200ac075005a008c14d8029069a005402f834f01a9005603a834f004600b4014829b0066400c00a80d101ab34441f6864f0b4100561a6802d00520a6c16382c51a2216bc84786a711021ffc2d585df031e00543524075a25a06f401981b50ffe0354162829b00ea03641c740758da216bc80a8075201a177c89590d7024e16aa0dec1b5006606f444080710d5619c41cd86ac837b06d40cf80d5036a0b1487a829b037a0714177849a838b035417085a5037a124c0da8033038a1a2c347855b263107160da803321ae07148089318838b425430841bd80660e3c54280bb038a00cc80888cf037906d687a829b036a1b3c1c7839300be03142c4857f1cfd06d606a82e1060e05a61c892f305363ff42c48495277504a62b982af22da1b4408f92f300ea40342d982c50bbe16bc120912b0b56063c44586a50392072c13285f3264a177206ad12d21ea0a6c059812901aa168487a829b0d2616548208393091e121c0f741298b3e02cc87a829b01ab3ff42bf8589138e2d548db81a9092a04fa039cbc121262eb2037c4db01c101160398cc500de2fcc06a825d177216640398cc501aa01bc5f9859b064201145658cb9036a04a463040d581aa01cc662806f0b322fca06aca59164a32ec0ed8bb900e633140378bf317060c0c17a933f0e721d4c8a8859b198501ce03980d5159601a465c40d581aa190c5928bdf0c2e01cc659806f17e602d465c8c6124ba04a425a8bb90cc24d7c41087ee82a707947dc40d58cba1fbc3dd8169197101ce1108cb880df29640378cc5045a19843fc8759073200cc5dc80730d622b2a039c06f073200cc5dc8073164a0a6c52c8cc5045a19843fb86f10fea1c5c49d806501aa277443781530602048410281e92776168206ac06f198a01cc5928cb9042e31840128bdf02de0d5c1014073997201bc06a8cc480df0e6465c86b5177204a4630806f11f6060c36c8229038101be52c893b00ca32e435a8bb900de330c0948c6104ea08b41cc912d1caa01cc26d88b280df165452c8a1b00de0e642cf406f9972296465d822d073201bc59281eb00662ee401a912d02520d7c630864d0cda110435693511c6901be3498207159632e41cc81b505c201bc820901d1f9a3182103ccb914b232ec1cc91070f861c64103826d045d01ce0398e48845f00cc5dc422d893a0e6449d92ad098a13042578c61198a32cc64980e104531d0c27e901b0d2a0b840858223a02a2332094c129042f085c662412994b204a4226822d17e60d84114822313ba2fcc49d80650cda44b405984891c9d08b62cd8128845304a452c8361044608a43c3874d0ade157c2ca8cba845312741b0936d1275088e3498595208232ec592855f03d615bc3e187191436081210bc221196612d410b866084430b0c32e82178fde1eec0b4d061198104a62268cc30252331452c81690d024974161865d0ff208563ac8f9482d3330c52c8275025233142e28215185605a44ee82fd0fb6395a10ac129198a217c1b1833f0407375c66041699986296413a8129198a171449d84bd0cc220c43fc83570eb23fcc84e8aca825348046618a5904ea1714094816913b904a66618a591982)) (q (ReplayFast.packedGroup 6 0x4c48308ba4827f049c092d01f024903f60f08a79024e03f4006813f27ea006c3f7863901f2011209fc12701fa003409f85cb02ed04fe31c8a7903c2006c3f880fd024e003409f89bc81fb078400d87ef0f7603f40c190611351060e07e897f03c2006c3fc87590d6225b207ec1e100361fe43ac87ef03060664358819d203203f20cec513149906660f084e910f2006c3f78a790c7240f437a4183975a144c54c801b0fde34cc5a74169a0c22f120b1c00d024d04fe6918044825f1414061412d8b961cf2092c4d900cd048e1ad807482174594059832f260d03c626f80e080f70abc03d8cf280cf046c94a8e9100cd02be2a88557015e316a074c04502a20f9a04fc63b0f3d026e5cc8ced013e03345e582f50135033609180cc813f01140748bcb013e0bd45cc40e9813a003408d81831bf1027e66e850317963224048808b0ea20cac134873281372f2c53a8cf90b8a042c043c2150f85020e02289f9006600346448ced12c202445ea87870e9a00a2040ce2309ea3992029c37700a6049428c85d50f1d01b6006925c80c704e4075405ba2e60842006c00d09ba038402d8a1714aa046c0e0405b801a295408d84dd01c214745b0853925321a54185400d801a0204031844f010e01141b7851d16c216b403690df064a027c32d87ef0f3a016c2ea83fb077e13e4651405b8b5a437c32d87ed0f1a1fc43f78ceb01060c9431c80450cea25e407886f51946016c913831e80db11440ac8b61010214e40068063089e021c28e8083013e01b2031c081010e01141b7851d16c2276c4b0806319ba32b42558cad01d216ec2ea86a9013618ec67640e9a4663ada040c0810d16175433f40818a3a0dbc20188650c5a136439d800d09de10140404087801a2f6428e836f023611d4222843708ee12740068b61008a14e404f80e9079e3a1c04e812f19ba140c0968cad19f233b414e8aeb1732120c31d8779010d04be22793e70fee1e046b88ccc81d30c5c074409f813e018a074c2e7019e3e1a04fc44f02a1026e33a86f50f5a337482389f8810705a43224029a0c233da006c00d0baa0dbc5b0851d097200342ea84230136056428e836f08063a5c0148e9108dd00a608a829b08c24bb41f6400d8a3a0204014800d08a24a348b680bb018a41cc025809f1d96046c27f400d80520674040836f0a3a2d84006916d018a167409f8ea300af0a6c9bf82df02c646da006c02906de14741fd80e90d0e1a2c0418199034e015c28e81b5047207d4329836f0a3a2d841d8880b001a04ba0dac36f076234b202bc36f0106015c85c41a7833a1672014ca91217e110c011802d0052067422884230d0e0fbc2ce419d96c21664075404985360b7c3b2400d8092027c832813f05be00320ccc635258a012485c413f9ba204fc2228474832318c425f418f8fae01d20c1c13509cd05f61ab835d063201d20aec01506bd048e03c8014821738742b840f386c201d2076c01506be060c27e810b20350206040815c80330a1c34d85d3003100c6018884f111900c60f1937f01da00c42dd80f305720b7c9af829b14261e2c05940f383c64dfc076803105be16ec00a812305720da46cd817d02d60a1c0ce89710f320fea076c25d05be4d7c9bf85bb002a00b407980ed02460ae43c580b309de084c0c792d90b39063e8148581268505f612e859c82470ae40918c4482ef171c4db4171875230f48308c4882d30abc087410b91f619a408541398b320052094c39b00e9047e1b18288819b4b8c18b8ef0815306e404e85d5015234f439988bd00f3027430987aa80eb00cc00a852b0066005408f812900f2088c6c588fd006603344ca811f00ea0c3c1408be30c7a04e45a38b5b0b2a2ff43e54139806603344ca8171027205a408289b482e3047c0198a2f00ea0c3c5f78b9b0b2a30040b08c0a82d303340198b9f0e8e26d209cc0cd002a00cc57d898315fe04143ab40cd802a00cc03c8129023e4ae42958317225a14f203cc01500662e7c03c811f0b2a0334600863b145e2c1460582750b8a4edc5ae40cd82720c8492e821b019904e619081c0819b047c36c811b225a23f447d8e8b106901e6601807580662e7c0b48171002a2c1403a8c07027215cc094811f061e28bc0f58013006a302c47d912d0d2604d403c8c011f9e2f8c0668bd282e300cc5cf82f516b901d64da817105fa01d20b8cc070ac604e41878c010b7e06220b4c139180201d41878191154104e62b98015145e2c140f5801500661404094811f006a23ec89680790d2235cc335925d17f240ec83b407980f214ac29e4129945e04a408f86870d1e4f2c6058033027209d45cf4139825200cc00a852b180218ec2ea85bb00ea2f4c5ae8fd50a0e0112094c033173e2a846038a2f18021bfc5ae40898ac20222093c033002a043a08fc0150e41045e46585c3129503e633a85090de903c64c7817121e21e82074c36f07f90366751830c81ab083c43a40d18b360052061c01b0fde18e40ea401b8cc2018432e863f01a2030c06a901b004a185c31c801b02362d844f88b911f2201148ed8f2f19dd030e068802501860344012866109862344034894e81a3034406ac3890035034632e863f1f7a1982061cccd00d22b4a05bc88103e501fe0d3869e80e3069c4114037834e3d92013c07f212e2a6413a8a06802b009c00a8c010036) (q (ReplayFast.packedGroup 6 0x4467941b580221fea0d7c0110e8106ae0088468834f00440ff419d802207b20cbc0110539062e008824c83070044354417780220f120bac0111a0d05c60088d6082d300449664163802232fa0acc011104d055600888a082a30044264413f8022132a09ac01116f104ce0088c9882630044586412f80223082093c0111861047e0088b16822f0044530410f802229d2083c01115a1040e0088bca81fb004467c40e98022313a065c0111731030e0088cac8177004466e40b98022322205bc01115ed02960088850813f004453f408b8022287203fc01113f101e60088a3e80db004456140618022281202ec0111495015e0088cf68063143425b811e805700445a2401f80222baa00dc02b003e00b44554019817602da008c011003227b4018801115ba339c02b8061088200646f88639008a006c8d78c3d1f6e023c1e1812707aa3ab426782ab026611ca00dc06900ba015c018800d0036240a034c5090089018603081268037006c3f880111be218e448386a280c3018402e8057006200647db80111be200348d59087235e01141ea8ce715ba333461e84d91d69017601880a480af00c400c801112f2004402b805d1be2004441c405d8032004488d4057806200444834031803200c402e801b0fde1e0c0088c7713da253c867805680bb00440188c77003227b459c8643129e433c32d87ef0f06015e5ea80448063006401880570022224c026812680af015c0088ccd13da253c4258011024e02d40a84057802227b4666850f19ce18e463b84b50cc21fbc3fb87830f9a1e0402b8c3d1e364f245a4894f020a4db42a7882f08b20f7c675861d26c216d202bc011199a31dc093839913da0f744a784b50cc21fdc3c086f10fde1e0c287801110962f54082936d08fa153c0aa832d08b2102c02e8197087a0d9c29987a30eb9006602b8011003201b46738ceb00f2004459c83e50fde1e740dc8ccd024e01140348c77001a04d461e80e9194501a60088b3907ca1fbc25a80690de630f203cc01100ae06e400d935f1d961fbc045810116c501b60088b8f00222b7417b8ce30372049c0088df101164b8403691d280af0064018810f00361fe43ac8011178233ac0ba8b8e803300445c780570372006202bc057003201fc008801b0fde37c431c812700f204fc5d4809f0dea0bd45e0409f80223c6a03fc011008a2c4c03f8907024e0034008812f18ed01fe00d87f1002218e48d5813f1a4604bc6094057803206e40874019824e0044666805700fe0064022801b0fde1e743c187bb002237c431c850303c60794045809f01722e3c63b82f5008605c437a40b980222f0204fd01f02de147c08d83b71d4d022e008849d00c240ec49e407f821e011404f80111672339c5c78c77053210ec426859719c1015e00881270732015c05c85bb0cfa46ac0458a7d022e0f7400683710c860a649f98fbb008a422406587ef0fda197c083810308761e0c81a845726f20d0c0f381c900fd02e602b8127002237c4051925d046a02960088809171d028e839851f023600340514057824e004400d87ef014a3b2c0068b1300ad0296052801b0fde19640088df1006218e492e893d0dea2c4c9af82df02224e040d7916525be0cd427190951edd029600d87f90eb200c42dd91ab0a420294394869b05be35ec9c083351029029600886b115b9022e5c585c3150d015e0088df10c7246ac8e986f4806329a4008c011089e006c3f787bb014a41843f88045006218e45a58dc48023113c00d87ef0f76418404580110886015c44d80b185be1942052c031089e006c04580570fde1eec2e581ab0ae1004622780310b96022c02b8659003600943f787bb053615b46c8855d01620294008859c8163022c01885cb00361fbc3dd80b9016215b42ae8d910536446434485010c6e148c32988688173147c88c936a816300c42e5801b0fde1eec830856d0aba364467780a985360b7c052c653033618da018c44f006203f4624409f821602c2045c08b089d027613a8a4c8117006c3f787bb20c200c4045812d1891022e00d86790fdd00c622780570baa049c14d800d00620274451935f011607041b4802d22b213dc05c8a4522d6188c26983d3182a165c2bb92e70a1621aa045c44f0062049c0068057013a228c9af83d100361fbc3dd90610fe2022c022409d86d23fca018c44f00361fbc3dd90610061022e4f9850919ea027c5e240318062146402b85d5015240541fd403180ae049c006844f014a02740e0804524ba196402b812700361fbc9af82df042600c404580c30e460be42ff40a9875a049a04ec0d301520b7c04e85210556062a052c01b0fde1eec830889a811704043c18f8f16de27142a48c8080d3140c25a808a80af04c4572813100ae01a4052801b0fde1eec2e681271b22165c677413180d2029407ec01b112e1fba02bc069014a19649af859d0ca6015c159831327723742034c44f00361fe43ac806901fa29e4013832a81fb113c00d87ef0f7605a2034c0fd00d2058c2278a7923de01140978abc80d3058c227801b0ff21d640c187bb00d205640bb86b1148204c4526415980d213dc7f3806906ae377c522815925d5058e0b181a7033a01120d3c13f00d10676227801b0fe229e431c8dc51559066628f811b0d41060e3f7801b089d05de093810f00361fbc3dd8125175a) (ReplayFast.packedGroup 6 0x78c008901f01ba09e408d816f1d16054c15280ff06ae055c02281f524f203a2008c163034a002400e80c301d201fc05d80cb01e212ac9ab40018012007434e803309b2145c4638155032e013400480e500fe00cc00680e9008e46bc00f808f00020aac74940098012072402b8011003e043c43b80ca802302e40e48009002203a409687c10ee614440da80cb0cee17e402f80bd1ff20be403f81b901e2015c0508044804710ec02240118b72004403f81a501960be40b180bd0dd21d3401481c88023175402f810b279e0ce400880d3005e00b4011918280230cec39f4009821e03f4048806d001202bc03c400980120774004805f26be040492e8083006231b40838133087207249c0801108b100c605c800900be4d7c0808083003e030c6c781c9270200463c3874d220e01240de400980be020c43e805f010600249c083348013072402f808302c6497401980bd1f6e00c40c190ab052e165c6d992c7037a0044025800907ba0114938815f00f500c602f9165016600cc45785970023017c04181c50392017434d88a5000a02f40468011023e027c01880b680bb017c041806101160bdc02e4079802200aa036c09100be03f4041806d0066134c0dc90ab053e0a6c03c88c9036604f2036c0fd00be00cc04180b900da0abc0e28597013501b6015809101fa01b40cd84f680db017c07e80831f6e4dfc8708057012202e40e4837f019a01b409a812f04160d8c7ab40cd80ae072402f80470872116c07440918172024407e40af8f8e017a04dc1c9037a157c00f810f0056030c0f584a502564404074800309ed024631e805f05be00cc05e81630056032c14c8597039201140de855f1b2210ec004908080630bdc018813080bf017c07e80b9012201fc08180bd02c62d443a88e6f021d024605e8091013602e407481030196058c17a81c70eb23e54087409b819602440e4809b00ae043c43b801e812303f402fc0cb01da174c0678015053604540b580910d32432c0668d7b023a156c05784d300be28841ea80c70b2e00bc01681f9224a0b7208ed23d035a017a048c115008a03b40e48163020602e404d809101d20bd430d4115808a16e405e80b900fe070c0bc40cf808a16e405e80cf022a06940d5802b040601fa08ac0ed0b7206dc081925d017a033c0b182f50f9503b6081818b0b72007c087826d0172058c05e80ed01eb141402240ed82d23f12062c5cb039102f60e480b58b7e015a04bd1af02ed009602b816300d5007605e801d02ce009200ec025016a00740198096804b00740e480b5004a00cc45a8a25034a069c06240bd806602d61c4801d016a072426781bd207603b433d80bc81db0074267903b034a07240de855f001a02d40b880450cea0622062d19700ad02f60d2801f103601fa00ec64d09a203840128441003a047405e800d016a07fc40640bd817a1344012864d003a11040768345018a1fca076c01d240e1a3415586d6817b0074220838907160e3405e92070d1a1a2436b82a71ffd02f626880250c9a00741c684410712045408e80e1062e375458880bd1dc6126c29f80ed0e85007632684d124b203d46b4900f0d12007492c868909a235a43268441016a49d2062c0c5211a4cba012c655004a11040c6811d101a0aac0cd418d8caa0094220801524ee415c344927482ef023c14681771a6208aa0b5c0450a3e02e421d851b0a4203a40b58675039202e404883c682d7032c17a810281e303f421480ba819310ec04a407980660ed401983830836089c2c5855122da03c402b8537037603241c48493092e0eb40b591af00f24bcc9a885e903be099a03cc1bb065e21cc376881707c609f403c406f87462092023c047006603c405c803301e206e40e2810500fd011e03781c5037e011c04181012036145c34e8033086a1364419818d26de091c313862d0c62105c6e6854300ae0eec06382191a321cd40a48da4808f040401980470a2e04040198541001a20cc139862d0df9080e0ad81d483ff405c46641f58176149c06141278a06141c09341518732054209fc399027d01d61ce807483e70e7c03a406580ca01d20f7c4bb00e907b6215807483d30e8403a41e7895e01d20f2c4a700e90786259807483b7374c469419183221b82024c04926bd036699180d883af0bd467e41918c5a0642072c06f01c9010e282804283ab19dc3f440a3814600ca0e7c015019d070e08281c4837f003401941a5808a142403f419f86ba01d20b5d0151489045e05d81030e0601fa057c0af01064c62057c0830d32067c2e9831a810700cc041805680bb045c03c805d0b9600c2041c1c9050e1a6c2e980af0c22176404181a51b35020e05781c302d6031414389710d3606fc0068597065e168c0f286b326be0a6c7f182d905a2020a0dfc1c300be11fc0df416b8392165c05781c3050e1a6c2e9861125ce176428581bf09ee1c6c02f40af98b605ac197869b0ba60a1c2cb85d903923a7482d80b30d2202bc10992bd206e069610485b682d7165c74e816b0d36174c1438597034a031c062919d20be1a4405781bf0d224af481b81e30439069642782870d36174c83f810b034a4af4165825f206d01ee074851d01710046008807a83930044676409b8022026a066c0110199020e008808280530044014417b802205ea0e2c01112c10236008808c837b)))) (q (q (ReplayFast.packedGroup 6 0x25544af88ed129e1dac4ad401b8002001400a85990066003c02480d119b633646668bbd1446439a003c001000e001401c80d1008212dc64340078002001400a8599003600e441b84d727f60124007931724621a1401980d10536193c0038f8520a20ed47b7828d1a22029a020c001000a00542cc8033007201240038041175a31dc63f82751bb6471419440418002001400a859909ae00cc024829b0c9e001c25b8f8520a20b640d483b5228e3dba019c0010072001400a80d10536193c0038a730066410c46081010082135c2cc8a4d096e3e1482882d9024229a45358ddb029e1bc43e0404180020046002829b0022410c08880150c9e166442e4011800a012400840398002001400e80628067003c53140259cc6390c2fe8e5c800b013c82e8005008200e40038955004a00cc9bb8f028067010401c800504b63292002c047009e01040fe8005006600042cd816d000e0a4c8b28050808f010401c8a6a808300042cc8033809e414c000804b008e165402d8007225a00cc00280411efe014c02888bd0155014e000859514e6001c8968e4d00663e0c0f48f851186350c45e8b3e8097016c003801d0096010602d8007225a0104726404780b6001c8968e4d008e001c02d912d1c9a017c00e87e28073001c2b98039225a016c726805300bf4a940234053800e00e402d801d225a39340298f828073003c02f803903420e1429f40398002017c0b68317000215cc02f806d09ae20dc0b6801d009e07f40028007001e3e247c28f87070a0ed452b84131c9a3dfc7c180390a8e31b40d1836306aa01440f5915b07962c2202fc00f0a7200042b983b127060384027800700be05142f78f2d1f023e1c27a804480bf01841d8800700be3e14781847b1f0d01b62f6806b8b360002030c061001e14e2030c00f0762326c003805f1f0e24947c2405f8002038418b405b80660c5a027c00f009e00cc991404f8002013c02d405d91da09d44af405b801e4c8a003c001000e015e019804f87620382024c25d0001001e000800702720004003829b0602193c16b82d50002005400780eb09ae04ec0e887e1262e48c4063804f0a7e0642003c0070022046c62c901f015a0ab2008c00f0381001e0078283000e00445bd81e5225a48448cc84e100ca3952008c0072422004400093ef000e00749e980f3001e0a0c0f0912d01663954727866706ee070401ad3cf08c900460329198800f003c141801116f600749e98007000216649f89211006a07ac35b859b001e0124146838301a60702024c0010b32484487d84d7076a3dba017c8e115f90046000859921f648440078283233212ac1da80110002166c00788b280230ec47b7400f800200bc014859921f6166c007801124224fc49f7800503d601249f58a7715fa2d0c026c087220d012600080290022003c017859927e2484487d800503d61adc9f7855f0e862dec34a84df0cde18a43118fc1055a040402693d308720254587402f8002003c00880290e861a548968b7b242202cc8cc81e700ca395426d93d327de03cc72784651f820dda007c011001d00ae0f88a6a8023024c000400f80520c5c00080290e861a5400882b7016600ac01784db1c9a0124154800f00a701d4025c7e31efd012600086631c9a36f4023cf7f008301d47c1402f800219bc3258e4d1f0a07cc9528f7e805700040148011056e02cc3a1869509be1664337859b0c5222f44478237051a0ab402692b911460e5a014c0010d2a410426f8014802300043a1802b0022009615683eb00510046000802b004a078c3a1869526ee016c26d84df225a02cc7e0813700a600bc008402b918200ac8b9802f80a20594002402b8002009434a8dbf1f820ab431a86290f6619bc26f837700de3dfa012c0010e8641cc0a08025005223040008f6700fa165487d800500a2166c8964029a2ca09da012d03303a20094002917300a100960008fb70e8641cc0a088c100b6136c26f8763225a02cc01284f700210096000874309be29cc4618b3e803f29442938a62802315347bf40098a3e000407085170381000600f8009003a00040088a248003032c004801f02c60724000816f06ae0094006812502060bd40228057035e049c0354025803e002408d901f03c6054c94a801d09ce007c0008015036e1692008c15d20e6004200fc0cb005603a403f8029003e0094004802f008a457c88e817a805f000400481c90c7606ac0d28163018a1bac818801d018602ec9a28044805300ac00f80250002058c0e4863b018a00240178015062e01048af8116804b00ac0128001035606740e4863b034a058c3418759000205d419540258002040a00fc02b004a007c00081c90c7601fc04b80e8804b00ac0b88001034e06940e4802501d20724004817d005100be00081ce8057032c0178009001a0054015807f000206ac0e4863b016a06940ea803182b60112017c001001200340e7402983820006004801d006600340e4800105be4dac0b1802903b205c40de855f030606940c44029810600040048029088616742b280a88053000416f800926d600cc0588045010a02940bd81588023002400680dd033100060048033001a000402b8011014606940e4863b02c606bc0c186eb206200740618045001200740fa83e701d100460048033001a06bc02b8001039218ec0e2801d0106) (ReplayFast.packedGroup 6 0x156a004c01d008e021c0248051171219dc0228009087e03040338b3101a20a6400e80151662021c0069267199a3354619810b19fd00e603281ef002e397a01bc065008100d605a80b1096e0332002c1d30009007e0518004802f01fc002400b810e012c002800b010e44b4042807f0ae60ddc2c185890afe005c00f804f007200dc02c80831fb603ac0708ded04a6034c10f823d202e00d472d8e3b0c92035415782b51c2e03dc0a1403583d23ebc7b18fa9039608942d884110069016672281e91ee900e67a581e91c5d00de00f8087225a002c1bb8583048200e47338e6d01ae17f40158e09006e016c72d4037800a021c896800b06ee007c73385831cda103402c804f00fe005c04f857300e239ac07f8ffd03a6385c0ca8149006d016e00d805a809f001400f807f010e44b400583770b1202142c18e691e9a013c08382011eed013e0028085010e002c1bb8583003e01fc7d885891e9a093c7d6840d0ae609a40418fdb1bc2087c0e590171f5608942d88035a66e1c9200fc00500fe021c896800b0b1202142c18091003e00d403a8e491c6a39dc0418fdb04a6087c71f9017039639c43608771044900d600f808700161534896804f00ca01ba00fc087001604a400f845501e1005e35686ab025219c2005c005010e44b403f805100161ab43558129202a19c400b900c801700140288087014e01fc00580470022030c05d838b0a32091c06f8d47010e45b423283fc8017001402880870016029c01a400b8036001403f8087225a04541c5838d0b12180c04280a7279e020c028805b00a63f3c2dd9201001614b406d809907ea4c14963811903b601140d8808124ba02fc0f680ed019a3dca05fc08314e602fc4b285eb021203ec14480b8801744ac00540918a9a024413a86fb1872048c6394115810e011a084c093021247fa087c2a5000904367f98dd5279d042e281850718650426049859113fd03b60f680ec820f0ddc539854d229900ee069803a80bf416402f400f801e272201bc0e7056a00da040c12903d202047354103814e0012080c01b09d503f600789c280a7006c029805b01fa3e8c7338065016903f600d80fc81ff106c31a88d681fb023c07d8fa703e6397207dc0b101e602e2078c18f18ed024604980f30246024202ec41b0013002400e839710062cda003c00700b900be003802e81db001c5004019800e0062039c00700e503ae003888e81d3001c991403b800e36d2000c03b0001039600388b281c7001c11b40e1800e22f206fc3d70001037600385f481b3001c90840d3800e22c2068c00710c5033e0038868819b001c14140cb800e2dea063c007061503160038a788187001c74440bd800e05fa05dc0070bc502e600393ee816f001c9f840b5800e4662059c00727d502c600393d2815f001c7eb40ada5720002055d255000102a650b8000814f19a400040a58d2a0002051c665000102863268000813f192c000409b800e2e9a04bc0071359024e0038bac8123001c5d1408f800e0c5a046c00711d5022e00388ec8113001c47440878b320002042c5950001020e003828c80ff19b4000407d800e2a6203dc00715f901e60038bc880ef001c5e0406d800e2f0a034c0071779018e26d800080730804014401f80564594705800100c63b3401c801f0b32006c0f1802903f608047624063800e000400f859b046e354445992b9004100e60038001003e166c01c4027800e009a01cc28d004e3b3200fc00100c60014336801f00721f8a00fc001000e018c9888e0b000a19a433685950b123b14034801d001201140558567117a3b9c2ad8ecd0402007a034c063068a470a031c00100ee3b7c0f9912d1c150086003802080c3001c07180d880bf001c68d405788aa04340c2813e80a7001c896801b00b623049088e5d1f4e052c0a68f0f0a5e3b62027c001000a19b4739404b803a011a024c001003a1374023c15d000900a65348007144e00a400d8a110c76012c520805124ba011c024404b800e18ec513802914c6006c508850d0b9601260c08a1e80534064014402b85560012014c001000e29a402580491482001401488c10056067c47d805b003a4844526837703de3e92015c001000e29bc0248a4114d2172c31d859900a6293402780fb00d63fdc539802b0111014e0248a6914de290400085990b3601140158326809f000402481088097000426a8a5109b6293421c849d0092290453789b114d101260038001144e00a40288049149a1664025863d009e037c50f9019062e484417a853d0f964ae4833404f800e289c2e885d514e6281c0158754809300040038051149a230401480050a321a540f7912d11f6016c26a92110d5a3f0402485d126a6009c7b940498002001c0149211000a23ec26a805b0092013a028c001000a007400688fa809f000489688c103de1ab476d92b927ad012e000859b0325012600091730a7a35ca023c5bf14dd00560038001000a0054896805b14c623ec141894700ca0074636866d008307bc72f4039801200749528b868043178c149400f80d2003c63b401b80020b84002400f949a001c5d6800f008a19d4010400f803631b4000800f05c201140038001175a2c64643859518fe18cc5b94033800e07fa00dc54500230704003c057000100160008011000200cc002804901a200542cc801b000e)) (q (ReplayFast.packedGroup 6 0x460038029000a000c0048021003600740148275002e1714007863b00460044012872f06c61f049318044804700a413a80170b8a18ec002814d00460044012c00b000226f417e8e57008a03e43a84023801e157c01180948043002c00b800f0052157c00d808b00f6025c254810500fa008425b806900020114064809a804300a4045801b00f612a403e8097001e25a404d800d81be0042004c0070052006c0028003001a00840048025010a01ec32381eb095201f404c809b00e61444493872f0f52051c3e087370eee187c15f4025805209d4012802705f60132013c02900362a040eb8a8c804b17e4014801b013200940318b0f0f521f7401e8da8804b00a413a801303ae2e52010c0290036022c00ec8db0026256a004c003029a0024014801b010a018c009805c801300a400d84b7001201a4598801319b10026014855f003602b401180950012026c03d85d5095201f2004c029001200742ea80c4803b00a400d8b0f00263122006c0070052157c00d80050006003400e803500a22d0c4af8e79029a2ba404c801f808a0324626401d8032002a006c00b001a00660358078802b01ac4af400d800e00a4002800305d200d40288ae90132313467a80231361001e0028007006a33c2003c06d0052003400a80070ea23e52003c02919c2001c03787a9188601045708cef10ee2e4200ac06d05ea2e42006c02919c2001c036806f12aa000c0a6800905f62b8404c804519de22246214009808a19d42828160800f002c037806d19c200a406789f10a2601ac67885c51f2a0a143a84005806a007400a80050a8a006c00c80290012390c0038019003a003401c401d800a151400d805e802b002c03580050a8a0392006c0050a8a006c7718061001600142a2801b0032012c0048e4300d6002c00688c1009600142a2801b0032002429e8087003e4e1c01b808904ea2542006c00b009600142a2801b0032002477184b700c201ac0238e42800b002c035800501ca021c06e801b01d207f4005800500d600a400d808700960334716802502250016018800d003a0054010800500360064019804b01423854015810f1bfe029470b8455013900160058031001a005400e8021003600cc05080870202001401684490ad10086005804b00d6006c00c849d015214d429b8021005e009c708402fa0e604f2010c00b017e000200ec00b00d6006c041803b01c2008405f800b00d6008400d803301c602b200ac00b010e00fc017800b00d609a4014801b002a02dc00e80b8805f002c01f8019029204840358029003612740438049005638040c382b5005d00fe090804b003200e624e8042801b002c0188479003205443ca8793210a42f400640378052006c0e68e2d0076001c714400d801600a4050801b010e023c05a853d001a38549c3844b1c59003600d80b5011e11e400c81211152388401b9153001900de005801b016a023c00c85372122413c0b98111075a381c01f8e5a8063002c00d80190062023c01b80b500724e340158e151c0e039c02b83ad1cb500de00d808f0032127401b81210086027425280ca808700ac40f40378036023c00c8043094a032c01b40438036023c00c849d0086027470a40398036023c00c80b51cc224c423d80379d16385200ec5c5003900d6035800a8063029c64d84a5128d00769248d908033005c014800b0036021c87d800b0032021c0368e350032006c00e4019801601ac00c804b1cbd006600d800b0052021c00a80b704ea392405791031cee38d42ed81eb1681002e00c85f90016167a00cc05b225a006c00c8085006200a400a8039011900c60458085006a44b400d80d9016a02ec0f7806500ea024401880bd0146041400b8e0c8063014c05540198016016c896801b003200c405b853d006e02040558070806f006c00c8031016e255401ac055005100c600d8035006200a400a805512bd00c6014801b006e03cc02785d100b644b400d853d0126015447388ad11b600c442a405580b644b401c403780b644b400d80b9006d013e05a806503de013c05980f500aa02f404c8053802e03ba01ac05b225a006c04e80510a7a1744049800e803300d402980290036027402c80630032019c05885cb0575014e896801b0122014c06c80b5017601940f78075802e39a2029c09100b644b4014807501e6396c00b8fa503d2014a03ac05b225a00de00b8037129d00d6014801b016e016c896803500fe019403a809121da396a01ac01b016e016c8968091006a396c0328954806b048c04f4009801200d205fc1030219014e00480528177002407d40b18012063a039c00900e5029e0048c6c814b002438440a380120e0204fc00903ed027600480b08133040c9e7409382063f3a048c00906ed021600480928103002407e407f8012246203ac00918dd01c60048c7a80df002463f40678012306a031c009163101760048c8280b3002463b40518012321a00cc00916e5000608185d50152000428c80c3017606846a38019018d013e7f390ff2619012e00d808e8093006c87d40478012024c04e8c86801f002400740438012029400d88c70a36003a020c79d0f06010c022401d83d601ea00ad2b700f1002600d80090a8a00740248047075a34b4008400d9cc238545158e068013002400e800d19350026004800d80c6002c28b810300ba) (q (ReplayFast.packedGroup 2 0x339a000c00b002200640058011002a00440038009001600742af800100d627da000c00b001e00140018105006a005c00684b719b6000400f400d801e35f40068c4c803b002c014801d1cf201ac574401d8016006c0358b4280230024003802900360014001802104ea004400e82e9150100760148e79004d) (ReplayFast.packedGroup 0 0x22ca002c043800b000e0004014801b167201dc0358ceb0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33914 : (runProg 6 (evenMask 217) (s33914,get4 s33914 0) p33914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h114 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s33914 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,(R Z5066 u84 84),Z976,Z976⟩,⟨(R Z1974 u104 104),(R (R (R Z5697 u63 63) u114 114) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6735,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1212,(R (R Z5221 u63 63) u127 127),Z1212,Z1212⟩,⟨(R Z2210 u35 35),(R Z5783 u117 117),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u62 Z3193 62),Z6890,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z440,(R Z4850 u76 76),Z440,Z440⟩,⟨Z1553,Z5447,Z1553,Z1553⟩,⟨Z2348,Z5906,Z2348,Z2348⟩,⟨Z3454,Z7244,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z682 80),(R Z4952 u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1764 u114 114),(R (R Z5564 u93 93) u109 109),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u116 Z2643 116),Z6284,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3696,(R Z7735 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4092 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1078,(R (R Z5119 u84 84) u109 109),Z1078,Z1078⟩,⟨Z2036,Z5723,Z2036,Z2036⟩,⟨(R u57 Z2948 57),Z6770,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z295,(R (R Z4732 u63 63) u127 127),Z295,Z295⟩,⟨(R u121 Z1276 121),(R (R Z5257 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,(R Z5805 u114 114),Z2244,Z2244⟩,⟨Z3318,Z6967,Z3318,Z3318⟩⟩,⟨⟨Z493,(R (R (R Z4867 u63 63) u76 76) u127 127),Z493,Z493⟩,⟨Z1606,(R (R Z5480 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z6020,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3522,Z7289,Z3522,Z3522⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4982,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1836,Z5601,Z1836,Z1836⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z6472,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,⟨Z3738,(R Z7767 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4352,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z5745,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),(R Z6829 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1370,(R Z5279 u114 114),Z1370,Z1370⟩,⟨Z2260,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2260,Z2260⟩,⟨Z3357,Z7052,Z3357,Z3357⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4885 u76 76) u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u1 Z1666 1),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2452 u127 127),Z6104,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3595,(R (R Z7592 u28 28) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5014,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1876,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1876,Z1876⟩,⟨(R u62 Z2780 62),(R Z6548 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3782⟩⟩,⟨⟨⟨Z159,(R Z4537 u117 117),Z159,Z159⟩,⟨(R u71 Z1172 71),(R Z5176 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2166,Z2166⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6853,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4820 u76 76) u93 93) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1424 90),(R (R Z5306 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2290 u76 76),(R (R (R Z5856 u63 63) u114 114) u127 127),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3417,(R Z7158 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z621,(R (R (R Z4903 u63 63) u76 76) u127 127),Z621,Z621⟩,⟨Z1726,(R (R Z5534 u93 93) u109 109),Z1726,Z1726⟩,⟨(R u57 Z2512 57),Z6212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,Z7654,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z856 65),(R Z5038 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,Z5670,Z1928,Z1928⟩,⟨Z2848,Z6660,Z2848,Z2848⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R (R Z5088 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z5705,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2909 116),Z6740,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4671 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1228,(R (R Z5231 u93 93) u117 117),Z1228,Z1228⟩,⟨Z2219,(R (R Z5788 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u126 Z3198 126),Z6895,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4854 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1564,Z5457,Z1564,Z1564⟩,⟨(R u62 Z2358 62),Z5960,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3500,(R (R Z7252 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z693 80),Z4957,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u99 Z1799 99),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z6412 u28 28),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,⟨Z3713,(R Z7740 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4120 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1098 u18 18),(R Z5127 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2044,(R Z5730 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2957 121),Z6807,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4744 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5265,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2248,Z5814,Z2248,Z2248⟩,⟨Z3322,Z6988,Z3322,Z3322⟩⟩,⟨⟨Z503,(R Z4871 u76 76),Z503,Z503⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5489,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2403,Z6032,Z2403,Z2403⟩,⟨Z3531,Z7337,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R Z4987 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1844 u52 52),(R Z5611 u114 114),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2723,Z6492,Z2723,Z2723⟩,⟨Z3757,(R Z7803 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4380 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5154 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z6835,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4777 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1375,(R (R Z5288 u109 109) u117 117),Z1375,Z1375⟩,⟨Z2267,(R (R Z5839 u114 114) u117 117),Z2267,Z2267⟩,⟨Z3375,(R Z7108 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z550,(R (R Z4889 u76 76) u114 114),Z550,Z550⟩,⟨(R u65 Z1694 65),(R (R Z5515 u93 93) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2475 u64 64),Z6128,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,Z7601,Z3610,Z3610⟩⟩,⟨⟨Z811,(R (R Z5020 u63 63) u127 127),Z811,Z811⟩,⟨Z1888,(R (R Z5651 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u62 Z2787 62),(R Z6556 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3789⟩⟩,⟨⟨⟨Z163,(R (R Z4552 u63 63) u127 127),Z163,Z163⟩,⟨Z1182,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z1182,Z1182⟩,⟨Z2175,Z5771,Z2175,Z2175⟩,⟨(R u116 Z3115 116),Z6859,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4833 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1450,(R (R Z5311 u63 63) u127 127),Z1450,Z1450⟩,⟨(R Z2294 u76 76),(R Z5860 u114 114),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3425,Z7167,Z3425,Z3425⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4913 u84 84) u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1739,(R Z5542 u93 93),Z1739,Z1739⟩,⟨(R (R Z2556 u114 114) u117 117),Z6232,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3656,(R Z7689 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z917,(R (R Z5043 u114 114) u117 117),Z917,Z917⟩,⟨Z1937,(R Z5676 u117 117),Z1937,Z1937⟩,⟨Z2857,(R Z6680 u104 104),Z2857,Z2857⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3992 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1047,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1993 7),Z5710,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2928 u104 104),Z6753,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z268,(R (R (R Z4691 u63 63) u114 114) u127 127),Z268,Z268⟩,⟨Z1232,Z5240,Z1232,Z1232⟩,⟨Z2225,(R Z5794 u109 109),Z2225,Z2225⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6900,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1584,(R Z5465 u109 109),Z1584,Z1584⟩,⟨(R u62 Z2365 62),Z5984,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3506,Z7261,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4965 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2658 99),(R Z6432 u104 104),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3722,(R (R Z7754 u28 28) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4313 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1106,(R Z5138 u84 84),Z1106,Z1106⟩,⟨Z2054,Z5736,Z2054,Z2054⟩,⟨(R u121 Z2961 121),Z6812,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1352,(R Z5269 u109 109),Z1352,Z1352⟩,⟨Z2252,(R Z5821 u109 109),Z2252,Z2252⟩,⟨Z3333,(R Z6997 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z515,(R (R (R Z4875 u63 63) u76 76) u127 127),Z515,Z515⟩,⟨Z1639,(R (R Z5493 u63 63) u127 127),Z1639,Z1639⟩,⟨(R Z2426 u63 63),Z6059,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3547,(R Z7359 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z788 80),(R Z4994 u109 109),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5618,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨Z2735,Z6500,Z2735,Z2735⟩,⟨Z3761,Z7814,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4416 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,Z5754,Z2145,Z2145⟩,⟨(R u121 Z3058 121),(R Z6842 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,Z5296,Z1386,Z1386⟩,⟨Z2271,Z5844,Z2271,Z2271⟩,⟨Z3384,(R Z7128 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z570 u28 28),(R Z4895 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5521 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u80 Z2484 80),(R Z6152 u104 104),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3615,(R Z7623 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5027,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1897,Z5660,Z1897,Z1897⟩,⟨(R u126 Z2812 126),Z6580,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4588 u63 63) u127 127),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1197,(R Z5190 u84 84),Z1197,Z1197⟩,⟨(R Z2185 u122 122),(R (R Z5775 u114 114) u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3124,Z6870,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z421 65),(R Z4839 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1470,(R (R Z5423 u93 93) u109 109),Z1470,Z1470⟩,⟨Z2306,(R (R Z5867 u63 63) u127 127),Z2306,Z2306⟩,⟨Z3437,Z7179,Z3437,Z3437⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4923 u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1751,(R Z5548 u93 93),Z1751,Z1751⟩,⟨(R (R Z2586 u18 18) u52 52),Z6252,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3668,(R Z7696 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z942,(R (R Z5050 u63 63) u127 127),Z942,Z942⟩,⟨Z1957,(R (R Z5683 u109 109) u117 117),Z1957,Z1957⟩,⟨(R Z2874 u117 117),Z6708,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4028 u76 76) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),Z5714,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),Z6758,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z291,(R (R (R Z4719 u63 63) u117 117) u127 127),Z291,Z291⟩,⟨(R u57 Z1248 57),(R (R Z5246 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2233 99),Z5800,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3304 126),(R Z6912 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z484,(R Z4863 u76 76),Z484,Z484⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5472 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2388 126),Z6000,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3515,Z7268,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4973 u93 93) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1818,Z1818⟩,⟨(R u116 Z2700 116),Z6452,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3732,(R (R Z7760 u28 28) u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4332,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1121 82),(R Z5143 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u57 Z2086 57),(R Z5740 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6819 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4759 u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1360,Z5274,Z1360,Z1360⟩,⟨Z2256,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),Z2256,Z2256⟩,⟨Z3351,Z7042,Z3351,Z3351⟩⟩,⟨⟨Z535,(R (R Z4881 u76 76) u109 109),Z535,Z535⟩,⟨(R u80 Z1651 80),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6080,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3575,(R Z7578 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z800 80),(R Z5008 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1859,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1859,Z1859⟩,⟨Z2744,Z6520,Z2744,Z2744⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4512 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2159,(R (R Z5760 u63 63) u127 127),Z2159,Z2159⟩,⟨Z3071,(R Z6847 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),(R Z4811 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R Z5300 u114 114),Z1391,Z1391⟩,⟨Z2279,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2279,Z2279⟩,⟨Z3390,(R Z7140 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z606,(R (R Z4899 u76 76) u117 117),Z606,Z606⟩,⟨Z1713,(R (R Z5526 u93 93) u114 114),Z1713,Z1713⟩,⟨(R u80 Z2499 80),Z6188,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3619,(R Z7646 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5032 u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5665,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2825,Z6600,Z2825,Z2825⟩,Z3825⟩⟩,⟨⟨⟨Z194,(R Z4608 u117 117),Z194,Z194⟩,⟨Z1205,Z5209,Z1205,Z1205⟩,⟨Z2189,(R Z5779 u117 117),Z2189,Z2189⟩,⟨(R u62 Z3181 62),Z6884,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4845 u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1510 62),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2316,(R (R Z5872 u63 63) u127 127),Z2316,Z2316⟩,⟨Z3445,(R Z7228 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z660,(R Z4931 u114 114),Z660,Z660⟩,⟨Z1760,(R Z5557 u93 93),Z1760,Z1760⟩,⟨(R Z2635 u52 52),Z6272,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3677,Z7719,Z3677,Z3677⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5056 u63 63) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1969,(R (R Z5692 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2878,Z6725,Z2878,Z2878⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5069 u84 84) u117 117),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1975,(R (R Z5701 u63 63) u127 127),Z1975,Z1975⟩,⟨(R (R Z2904 u52 52) u64 64),Z6737,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1217,(R Z5222 u93 93),Z1217,Z1217⟩,⟨Z2212,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2212,Z2212⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6891 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z444,(R (R Z4851 u76 76) u109 109),Z444,Z444⟩,⟨Z1554,Z5452,Z1554,Z1554⟩,⟨(R u62 Z2351 62),Z5930,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3456,(R Z7248 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z683,Z4954,Z683,Z683⟩,⟨(R u99 Z1793 99),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6292,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3708,(R (R Z7736 u28 28) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4100 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R Z5120 u84 84),Z1079,Z1079⟩,⟨Z2041,(R (R Z5724 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2954 121),Z6771,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z296,(R Z4736 u76 76),Z296,Z296⟩,⟨(R u121 Z1277 121),Z5258,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R (R (R Z5806 u63 63) u114 114) u127 127),Z2245,Z2245⟩,⟨Z3319,(R Z6972 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z497,(R (R Z4868 u76 76) u109 109),Z497,Z497⟩,⟨Z1608,(R (R Z5482 u109 109) u114 114),Z1608,Z1608⟩,⟨(R Z2396 u109 109),Z6028,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3524,(R Z7322 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R Z4983 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5602 u114 114),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z6476 u104 104),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨Z3750,(R Z7771 u104 104),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4356 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),(R Z5148 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R (R Z5746 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6830,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4771 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,Z5283,Z1372,Z1372⟩,⟨Z2261,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2261,Z2261⟩,⟨Z3359,(R Z7097 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4886 u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u1 Z1669 1),(R (R Z5507 u63 63) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6108,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3596,(R Z7593 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u80 Z808 80),Z5016,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1879,(R (R Z5646 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u62 Z2781 62),(R (R Z6549 u28 28) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3783⟩⟩,⟨⟨⟨Z160,(R Z4539 u117 117),Z160,Z160⟩,⟨(R u71 Z1174 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2167,(R Z5768 u114 114),Z2167,Z2167⟩,⟨(R u116 Z3105 116),Z6855,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1427,(R Z5307 u117 117),Z1427,Z1427⟩,⟨(R Z2291 u76 76),(R (R Z5857 u114 114) u117 117),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3420,Z7159,Z3420,Z3420⟩⟩,⟨⟨Z623,(R Z4904 u84 84),Z623,Z623⟩,⟨Z1729,(R (R Z5536 u93 93) u114 114),Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R Z6216 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,(R Z7662 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5040,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1931,(R (R Z5671 u63 63) u127 127),Z1931,Z1931⟩,⟨(R Z2849 u63 63),Z6664,(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,(R Z5091 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R (R Z5706 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2911 116),(R Z6743 u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z247,(R (R Z4672 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1229 u84 84),(R Z5233 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u99 Z2220 99),(R Z5789 u109 109),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u126 Z3201 126),(R Z6896 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z462,(R (R Z4855 u76 76) u117 117),Z462,Z462⟩,⟨(R Z1577 u63 63),(R Z5458 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2360 62),Z5964,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,(R Z7253 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z703 u94 94),(R Z4958 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 Z1805 99),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2651 99),Z6416,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3715,(R Z7742 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u18 18),(R Z5128 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2047,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2047,Z2047⟩,⟨(R u121 Z2958 121),(R Z6808 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4749 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5266,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2249,(R (R Z5815 u63 63) u127 127),Z2249,Z2249⟩,⟨Z3323,(R Z6993 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z505,(R (R Z4872 u76 76) u117 117),Z505,Z505⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5490 u117 117),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2412,Z6036,Z2412,Z2412⟩,⟨Z3534,Z7349,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),Z4989,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1846 99),(R Z5613 u117 117),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2729,(R Z6493 u28 28),Z2729,Z2729⟩,⟨Z3758,Z7804,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4392 u93 93) u109 109),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1145 7),(R Z5155 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u109 109),Z5750,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3046 121),Z6838,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,(R (R Z4778 u76 76) u114 114),Z334,Z334⟩,⟨Z1377,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1377,Z1377⟩,⟨Z2268,(R Z5840 u114 114),Z2268,Z2268⟩,⟨Z3376,Z7114,Z3376,Z3376⟩⟩,⟨⟨Z555,(R (R (R Z4890 u76 76) u114 114) u117 117),Z555,Z555⟩,⟨(R u65 Z1695 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6132 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3611,(R Z7607 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z823 1),Z5022,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R (R Z5652 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u62 Z2789 62),(R Z6560 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3801⟩⟩,⟨⟨⟨Z164,(R Z4560 u109 109),Z164,Z164⟩,⟨Z1183,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1183,Z1183⟩,⟨Z2177,Z5772,Z2177,Z2177⟩,⟨Z3116,Z6860,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z398 1),(R Z4835 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,(R (R Z5312 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2297,(R (R (R Z5861 u63 63) u114 114) u127 127),Z2297,Z2297⟩,⟨Z3427,Z7169,Z3427,Z3427⟩⟩,⟨⟨(R Z647 u109 109),(R Z4914 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1740,(R Z5544 u93 93),Z1740,Z1740⟩,⟨(R Z2581 u52 52),Z6244,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3658,(R Z7691 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z926,(R Z5045 u114 114),Z926,Z926⟩,⟨Z1945,Z5678,Z1945,Z1945⟩,⟨Z2858,(R Z6688 u104 104),Z2858,Z2858⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4008 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1049,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R Z5711 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2938 57),(R Z6754 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z269,(R (R (R Z4692 u63 63) u114 114) u127 127),Z269,Z269⟩,⟨(R Z1233 u84 84),(R Z5241 u114 114),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u99 Z2226 99),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3301 126),(R Z6907 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z473,(R Z4859 u76 76),Z473,Z473⟩,⟨Z1585,(R Z5467 u114 114),Z1585,Z1585⟩,⟨(R u62 Z2367 62),Z5988,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3509,Z7262,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z720 7),(R Z4966 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5581 u93 93) u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2659 99),Z6436,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3725,(R Z7756 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z35,(R Z4316 u93 93),Z35,Z35⟩,⟨(R u82 Z1108 82),(R (R Z5140 u84 84) u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2055,(R (R Z5737 u63 63) u127 127),Z2055,Z2055⟩,⟨(R u121 Z2962 121),(R Z6813 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4755 u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1353,Z5270,Z1353,Z1353⟩,⟨Z2253,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2253,Z2253⟩,⟨Z3335,Z7012,Z3335,Z3335⟩⟩,⟨⟨Z517,(R (R Z4876 u76 76) u109 109),Z517,Z517⟩,⟨(R u80 Z1640 80),(R Z5494 u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2427 u63 63),Z6060,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3550,Z7367,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z794 80),Z5000,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u99 Z1853 99),(R Z5619 u114 114),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2738,Z6504,Z2738,Z2738⟩,Z3762⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1158 71),(R (R Z5165 u84 84) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2147,(R Z5755 u114 114),Z2147,Z2147⟩,⟨(R u121 Z3059 121),(R (R Z6843 u28 28) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4802 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,(R (R Z5297 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2273,Z5845,Z2273,Z2273⟩,⟨Z3385,(R Z7129 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4896 u76 76),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u65 Z1703 65),(R Z5522 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2487 80),Z6168,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3616,Z7627,Z3616,Z3616⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5028 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1898,(R (R Z5662 u63 63) u127 127),Z1898,Z1898⟩,⟨(R u126 Z2813 126),(R Z6584 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3822⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4600 u114 114),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1199,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1199,Z1199⟩,⟨(R Z2186 u122 122),(R Z5776 u114 114),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6874 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4840 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1472,(R (R Z5425 u93 93) u114 114),Z1472,Z1472⟩,⟨Z2308,(R (R Z5868 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3439,Z7185,Z3439,Z3439⟩⟩,⟨⟨Z652,Z4924,Z652,Z652⟩,⟨Z1753,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1753,Z1753⟩,⟨Z2613,(R Z6256 u28 28),Z2613,Z2613⟩,⟨Z3670,Z7701,Z3670,Z3670⟩⟩,⟨⟨Z943,(R (R (R Z5053 u63 63) u117 117) u127 127),Z943,Z943⟩,⟨Z1959,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1959,Z1959⟩,⟨(R (R Z2875 u117 117) u127 127),Z6713,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4032 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5112 u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5716 u63 63) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2943 57),Z6760,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z292,(R (R (R Z4720 u63 63) u117 117) u127 127),Z292,Z292⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5248,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2238,(R (R Z5801 u63 63) u127 127),Z2238,Z2238⟩,⟨(R u126 Z3305 126),Z6913,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4864 u76 76) u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5473 u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2390 126),Z6008,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3517,(R Z7278 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4975 u93 93) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1829,(R Z5590 u109 109),Z1829,Z1829⟩,⟨(R u116 Z2709 116),(R Z6456 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3733,(R (R Z7762 u28 28) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4340 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u94 94),(R (R Z5144 u84 84) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5741 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6821,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),Z5275,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2257,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2257,Z2257⟩,⟨Z3352,(R Z7043 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z538,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),Z538,Z538⟩,⟨(R u80 Z1652 80),Z5500,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2449 u109 109),(R Z6084 u104 104),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3579,(R Z7588 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u80 Z804 80),Z5010,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u116 Z1860 116),(R Z5632 u114 114),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2772,Z6524,Z2772,Z2772⟩,Z3776⟩⟩,⟨⟨⟨Z141,(R Z4524 u109 109),Z141,Z141⟩,⟨(R u71 Z1167 71),(R (R Z5172 u84 84) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,(R Z5761 u109 109),Z2161,Z2161⟩,⟨(R (R Z3092 u52 52) u64 64),Z6848,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1392,(R Z5301 u114 114),Z1392,Z1392⟩,⟨Z2280,(R (R Z5851 u63 63) u127 127),Z2280,Z2280⟩,⟨Z3412,Z7141,Z3412,Z3412⟩⟩,⟨⟨Z609,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z609,Z609⟩,⟨Z1723,(R Z5527 u93 93),Z1723,Z1723⟩,⟨(R Z2501 u104 104),Z6192,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3620,(R (R Z7647 u28 28) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z851 65),(R Z5034 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5666 u114 114),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2826,Z6608,Z2826,Z2826⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4620 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1206,(R Z5216 u114 114),Z1206,Z1206⟩,⟨Z2196,Z5780,Z2196,Z2196⟩,⟨(R u62 Z3183 62),Z6885,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4847 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1515 62),Z5431,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2318,Z5886,Z2318,Z2318⟩,⟨Z3446,Z7232,Z3446,Z3446⟩⟩,⟨⟨(R Z675 u16 16),(R Z4933 u117 117),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R Z1761 u114 114),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z6276 u104 104),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3689,(R Z7723 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5059 u84 84) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1971 u104 104),(R (R Z5694 u114 114) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2882,(R Z6726 u104 104),Z2882,Z2882⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5071 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R Z1976 u104 104),(R Z5702 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z2905 116),(R Z6738 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4660 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R (R Z5227 u93 93) u109 109),Z1222,Z1222⟩,⟨(R Z2213 u35 35),Z5786,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 Z3195 126),Z6892,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z453,(R Z4852 u76 76),Z453,Z453⟩,⟨Z1558,(R (R Z5453 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u62 Z2354 62),Z5942,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3458,(R Z7249 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z689 80),Z4955,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u99 Z1796 99),(R (R Z5566 u93 93) u114 114),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 Z2646 116),Z6404,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3710,(R Z7737 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1080,(R Z5125 u84 84),Z1080,Z1080⟩,⟨Z2042,(R (R Z5726 u109 109) u114 114),Z2042,Z2042⟩,⟨(R u121 Z2955 121),Z6775,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z297,(R (R Z4737 u76 76) u93 93),Z297,Z297⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5262 u114 114),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2246,(R (R Z5810 u63 63) u127 127),Z2246,Z2246⟩,⟨Z3320,Z6976,Z3320,Z3320⟩⟩,⟨⟨Z499,(R Z4869 u76 76),Z499,Z499⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2401,Z6029,Z2401,Z2401⟩,⟨Z3525,Z7328,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z745 71),Z4984,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z5604 u117 117),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u116 (R (R Z2718 u84 84) u114 114) 116),Z6480,(R u116 (R (R Z2718 u84 84) u114 114) 116),(R u116 (R (R Z2718 u84 84) u114 114) 116)⟩,⟨Z3754,Z7772,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4367 u63 63) u127 127),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1139 7),(R (R Z5151 u84 84) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z5747 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z6831,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4772 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,(R (R Z5284 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2262,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2262,Z2262⟩,⟨Z3372,(R Z7102 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z545 u67 67),(R Z4887 u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5508 u63 63) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2454,Z6120,Z2454,Z2454⟩,⟨Z3608,(R Z7594 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5017 u117 117),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1883,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1883,Z1883⟩,⟨(R u62 Z2783 62),(R (R Z6551 u28 28) u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3784⟩⟩,⟨⟨⟨Z161,(R Z4540 u117 117),Z161,Z161⟩,⟨(R u71 Z1175 71),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2169,Z5769,Z2169,Z2169⟩,⟨(R u116 Z3106 116),Z6857,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z387,(R (R Z4824 u76 76) u93 93),Z387,Z387⟩,⟨(R u90 Z1433 90),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2292 u76 76),(R (R Z5858 u114 114) u117 117),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3422,(R Z7163 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z625,(R (R Z4907 u84 84) u93 93),Z625,Z625⟩,⟨Z1734,(R (R Z5538 u93 93) u117 117),Z1734,Z1734⟩,⟨(R u121 Z2547 121),Z6220,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3653,Z7663,Z3653,Z3653⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z5041 u63 63) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1935,Z5673,Z1935,Z1935⟩,⟨(R Z2850 u63 63),Z6672,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1044,(R Z5092 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2913,Z6744,Z2913,Z2913⟩⟩,⟨⟨Z259,(R (R Z4680 u114 114) u117 117),Z259,Z259⟩,⟨(R Z1230 u84 84),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u99 Z2223 99),(R (R Z5790 u109 109) u114 114),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u126 Z3202 126),Z6897,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4856 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1578 u63 63),Z5462,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2362 62),Z5968,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,(R Z7254 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z705,Z4959,Z705,Z705⟩,⟨(R u99 Z1808 99),(R (R Z5575 u93 93) u114 114),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2655 99),Z6420,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3716,(R (R Z7743 u28 28) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4200 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1103 82),(R (R Z5132 u84 84) u114 114),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2052,(R Z5732 u114 114),Z2052,Z2052⟩,⟨(R u121 Z2959 121),Z6809,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5267 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2250,(R (R Z5816 u63 63) u127 127),Z2250,Z2250⟩,⟨Z3326,(R Z6995 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z512,(R Z4873 u76 76),Z512,Z512⟩,⟨Z1637,Z5491,Z1637,Z1637⟩,⟨Z2414,Z6052,Z2414,Z2414⟩,⟨Z3545,(R Z7353 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4990 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R (R Z5616 u63 63) u127 127),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2731,(R Z6495 u28 28),Z2731,Z2731⟩,⟨Z3759,(R Z7808 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4400 u93 93) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z5751 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u121 Z3047 121),(R Z6839 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4781 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R Z5292 u114 114),Z1379,Z1379⟩,⟨Z2269,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2269,Z2269⟩,⟨Z3380,(R Z7123 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z561,(R (R Z4891 u76 76) u114 114),Z561,Z561⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5519 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6136,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3613,Z7608,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z825 1),(R Z5023 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1894,Z5658,Z1894,Z1894⟩,⟨(R u62 Z2790 62),(R Z6568 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3803⟩⟩,⟨⟨⟨Z166,Z4564,Z166,Z166⟩,⟨Z1193,(R (R Z5187 u84 84) u117 117),Z1193,Z1193⟩,⟨Z2180,(R (R Z5773 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u116 Z3117 116),Z6862,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z5418 u93 93),Z1461,Z1461⟩,⟨Z2299,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2299,Z2299⟩,⟨Z3428,Z7176,Z3428,Z3428⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1743,(R (R Z5545 u93 93) u114 114),Z1743,Z1743⟩,⟨(R (R Z2582 u18 18) u52 52),Z6245,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3661,(R (R Z7692 u28 28) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z938,(R (R (R Z5046 u63 63) u114 114) u127 127),Z938,Z938⟩,⟨Z1948,(R (R Z5679 u63 63) u127 127),Z1948,Z1948⟩,⟨(R (R Z2872 u117 117) u127 127),Z6692,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4012 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u93 93),(R (R Z5108 u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5712,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2939 57),Z6755,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,(R (R Z4708 u63 63) u127 127),Z270,Z270⟩,⟨(R Z1234 u84 84),(R Z5243 u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u99 Z2230 99),(R Z5796 u114 114),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3302 126),Z6909,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4861 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1600 u93 93),(R Z5469 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2368 62),(R Z5992 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3510,Z7266,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z722 7),(R Z4967 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u116 Z2697 116),Z6440,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3726,(R Z7758 u28 28),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4319,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1114 82),(R Z5141 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2056,(R Z5738 u114 114),Z2056,Z2056⟩,⟨(R u121 Z2963 121),Z6814,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4757 u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5271 u114 114),Z1358,Z1358⟩,⟨Z2254,(R (R (R Z5824 u109 109) u114 114) u117 117),Z2254,Z2254⟩,⟨Z3337,Z7023,Z3337,Z3337⟩⟩,⟨⟨Z518,(R (R (R Z4877 u76 76) u109 109) u114 114),Z518,Z518⟩,⟨(R u80 Z1642 80),(R (R Z5495 u114 114) u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2432,(R Z6064 u28 28),Z2432,Z2432⟩,⟨Z3572,(R Z7568 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5001 u63 63) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u116 (R u99 Z1854 99) 116),(R (R Z5624 u63 63) u127 127),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2740,Z6512,Z2740,Z2740⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4468 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z5757 u117 117),Z2151,Z2151⟩,⟨(R u121 Z3060 121),(R Z6844 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4803 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,(R Z5298 u114 114),Z1389,Z1389⟩,⟨Z2274,(R (R Z5846 u63 63) u127 127),Z2274,Z2274⟩,⟨Z3386,(R (R Z7132 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4897 u63 63) u76 76) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1704 65),(R (R Z5524 u93 93) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2490 80),Z6172,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3617,(R Z7633 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5029 u109 109),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1919 u109 109),Z5663,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2818 126),Z6588,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4604,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1200,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1200,Z1200⟩,⟨(R Z2187 u122 122),(R Z5777 u114 114),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6878,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4842 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1504 62),(R (R Z5427 u93 93) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2310,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2310,Z2310⟩,⟨Z3441,(R Z7217 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z657,Z4926,Z657,Z657⟩,⟨Z1756,(R (R Z5551 u93 93) u109 109),Z1756,Z1756⟩,⟨Z2626,Z6260,Z2626,Z2626⟩,⟨Z3674,(R Z7707 u104 104),Z3674,Z3674⟩⟩,⟨⟨Z958,Z5054,Z958,Z958⟩,⟨Z1960,(R Z5687 u114 114),Z1960,Z1960⟩,⟨(R Z2876 u127 127),(R Z6721 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4048 u63 63) u76 76) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5113 u84 84) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5718,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2945 57),Z6763,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,(R (R Z4725 u63 63) u127 127),Z293,Z293⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5252 u114 114),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2242,(R (R Z5803 u114 114) u117 117),Z2242,Z2242⟩,⟨(R u126 Z3306 126),(R Z6922 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4865 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1604 u127 127),Z5474,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2391 126),(R Z6012 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,Z7279,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4977 u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1831,Z5591,Z1831,Z1831⟩,⟨(R u116 (R (R Z2714 u84 84) u114 114) 116),Z6460,(R u116 (R (R Z2714 u84 84) u114 114) 116),(R u116 (R (R Z2714 u84 84) u114 114) 116)⟩,⟨Z3735,(R Z7763 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4344,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R Z5145 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2091 57),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6824 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4765 u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R (R Z5276 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2258,(R (R Z5832 u109 109) u117 117),Z2258,Z2258⟩,⟨Z3353,Z7044,Z3353,Z3353⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4883 u76 76) u114 114),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1654 u94 94),(R (R Z5502 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6092,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3589,(R Z7589 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5011 u63 63) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u116 Z1864 116),(R (R Z5637 u63 63) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u62 Z2774 62),Z6532,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3778⟩⟩,⟨⟨⟨Z155,Z4528,Z155,Z155⟩,⟨(R u71 Z1169 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2162,(R (R Z5762 u109 109) u114 114),Z2162,Z2162⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6851 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4816 u76 76) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R (R (R Z5302 u63 63) u114 114) u127 127),Z1393,Z1393⟩,⟨Z2282,(R (R Z5852 u63 63) u127 127),Z2282,Z2282⟩,⟨Z3413,Z7146,Z3413,Z3413⟩⟩,⟨⟨Z615,(R Z4901 u76 76),Z615,Z615⟩,⟨Z1724,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1724,Z1724⟩,⟨Z2507,(R Z6196 u28 28),Z2507,Z2507⟩,⟨Z3632,(R Z7648 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R Z5668 u117 117),Z1924,Z1924⟩,⟨Z2828,Z6628,Z2828,Z2828⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4624 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1207,(R Z5218 u117 117),Z1207,Z1207⟩,⟨Z2202,Z5781,Z2202,Z2202⟩,⟨(R u62 Z3191 62),Z6888,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1516 62),(R (R Z5442 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2319,Z5890,Z2319,Z2319⟩,⟨Z3449,Z7234,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z679 80),Z4935,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1762 u114 114),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u116 Z2640 116),Z6280,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3690,Z7727,Z3690,Z3690⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5062 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1972 u104 104),(R Z5695 u114 114),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2888,Z6727,Z2888,Z2888⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1977,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1977,Z1977⟩,⟨Z2908,Z6739,Z2908,Z2908⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4669 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,(R (R Z5229 u93 93) u114 114),Z1223,Z1223⟩,⟨(R u99 Z2217 99),(R (R Z5787 u63 63) u127 127),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u126 Z3197 126),Z6893,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z455,(R (R Z4853 u76 76) u114 114),Z455,Z455⟩,⟨Z1559,Z5454,Z1559,Z1559⟩,⟨(R u62 Z2356 62),Z5956,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3498,(R Z7251 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z691 80),Z4956,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u99 Z1797 99),(R (R Z5568 u93 93) u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6408,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,⟨Z3712,(R Z7738 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1086,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1086,Z1086⟩,⟨Z2043,(R (R Z5728 u109 109) u117 117),Z2043,Z2043⟩,⟨(R u121 Z2956 121),Z6806,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z298,(R Z4741 u76 76),Z298,Z298⟩,⟨(R u90 Z1317 90),(R Z5264 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2247,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2247,Z2247⟩,⟨Z3321,(R Z6987 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z500,(R (R Z4870 u76 76) u114 114),Z500,Z500⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5488 u114 114),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2402,Z6031,Z2402,Z2402⟩,⟨Z3528,(R Z7333 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),(R Z4985 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1843 u35 35) u52 52),(R (R Z5607 u63 63) u127 127),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨Z2722,Z6484,Z2722,Z2722⟩,⟨Z3756,(R Z7787 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4368 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z5748 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),(R Z6834 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4774 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1374,(R Z5285 u109 109),Z1374,Z1374⟩,⟨Z2264,(R Z5838 u114 114),Z2264,Z2264⟩,⟨Z3373,Z7103,Z3373,Z3373⟩⟩,⟨⟨Z548,(R (R (R Z4888 u63 63) u76 76) u127 127),Z548,Z548⟩,⟨(R u65 Z1692 65),(R Z5509 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6124,Z2459,Z2459⟩,⟨Z3609,(R Z7596 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5019,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1885,Z5650,Z1885,Z1885⟩,⟨(R u62 Z2786 62),(R (R Z6552 u28 28) u104 104),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3787⟩⟩,⟨⟨⟨Z162,Z4548,Z162,Z162⟩,⟨Z1177,(R (R Z5180 u84 84) u114 114),Z1177,Z1177⟩,⟨Z2171,(R Z5770 u117 117),Z2171,Z2171⟩,⟨(R u116 Z3114 116),(R Z6858 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5310,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2293 u76 76),(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3424,(R Z7164 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z626,(R Z4910 u84 84),Z626,Z626⟩,⟨Z1735,(R Z5540 u93 93),Z1735,Z1735⟩,⟨(R u121 Z2548 121),Z6224,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3654,(R Z7688 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u114 114),(R Z5042 u114 114),(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R u82 Z913 82) u84 84) u114 114)⟩,⟨Z1936,(R Z5674 u114 114),Z1936,Z1936⟩,⟨(R Z2851 u63 63),(R Z6676 u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3976 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,(R Z5099 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5708,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2917 116),Z6752,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z267,(R Z4684 u114 114),Z267,Z267⟩,⟨(R Z1231 u84 84),Z5238,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u99 Z2224 99),(R (R Z5792 u109 109) u117 117),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u126 Z3207 126),Z6898,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4857 u76 76),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1579 u63 63),(R (R Z5463 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2364 62),Z5980,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3505,(R Z7260 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R Z4960 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u99 Z2656 99),Z6428,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3719,(R Z7744 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4252 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1105,Z1105⟩,⟨Z2053,(R Z5734 u117 117),Z2053,Z2053⟩,⟨(R u121 Z2960 121),Z6810,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4751 u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1341,Z5268,Z1341,Z1341⟩,⟨Z2251,(R (R Z5817 u109 109) u114 114),Z2251,Z2251⟩,⟨Z3328,(R (R Z6996 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z514,(R Z4874 u76 76),Z514,Z514⟩,⟨(R u80 Z1638 80),Z5492,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2425 u63 63),Z6056,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3546,(R (R Z7357 u28 28) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z787 80),Z4992,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u99 Z1848 99),(R Z5617 u109 109),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2732,(R Z6496 u28 28),Z2732,Z2732⟩,⟨Z3760,(R Z7811 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4408 u93 93) u117 117),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1148 7),(R Z5163 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2141,(R (R Z5752 u63 63) u127 127),Z2141,Z2141⟩,⟨(R u121 Z3048 121),(R Z6840 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4782 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,Z5295,Z1384,Z1384⟩,⟨Z2270,(R Z5843 u117 117),Z2270,Z2270⟩,⟨Z3382,Z7124,Z3382,Z3382⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6148,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3614,Z7619,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z827 1),Z5026,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1895,(R Z5659 u117 117),Z1895,Z1895⟩,⟨(R u62 Z2792 62),Z6572,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3805⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4576 u117 117),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1195,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1195,Z1195⟩,⟨(R Z2183 u122 122),(R Z5774 u114 114),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3120 u122 122),(R Z6869 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4838 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1469,(R Z5419 u93 93),Z1469,Z1469⟩,⟨Z2304,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2304,Z2304⟩,⟨Z3434,(R Z7178 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4922,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1749,(R (R Z5547 u93 93) u117 117),Z1749,Z1749⟩,⟨(R (R Z2584 u18 18) u52 52),Z6248,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3663,(R Z7693 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z940,Z5048,Z940,Z940⟩,⟨Z1949,(R Z5682 u109 109),Z1949,Z1949⟩,⟨(R (R Z2873 u117 117) u127 127),Z6700,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4024 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5109 u84 84) u93 93) u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),(R Z5713 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6756,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z289,(R Z4712 u117 117),Z289,Z289⟩,⟨Z1235,Z5245,Z1235,Z1235⟩,⟨(R u99 Z2232 99),(R Z5798 u117 117),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3303 126),Z6911,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4862 u76 76) u114 114),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5471,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2386 126),Z5996,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3512,(R Z7267 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),(R Z4968 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u116 Z2698 116),Z6448,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3729,(R (R Z7759 u28 28) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4328,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1115 82),(R (R Z5142 u84 84) u114 114),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2083,(R (R Z5739 u114 114) u117 117),Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u122 122),Z6817,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4758 u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1359,(R Z5273 u117 117),Z1359,Z1359⟩,⟨Z2255,(R (R Z5826 u109 109) u114 114),Z2255,Z2255⟩,⟨Z3339,Z7041,Z3339,Z3339⟩⟩,⟨⟨Z519,(R (R (R Z4879 u76 76) u109 109) u117 117),Z519,Z519⟩,⟨(R u80 Z1649 80),(R Z5496 u114 114),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2434,Z6068,Z2434,Z2434⟩,⟨Z3574,Z7572,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z799 80),(R Z5006 u114 114),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u116 Z1858 116),(R Z5625 u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2741,(R Z6516 u104 104),Z2741,Z2741⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4472,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5169 u84 84) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2157,Z5759,Z2157,Z2157⟩,⟨(R Z3069 u127 127),(R Z6845 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4807 u76 76) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R (R Z5299 u114 114) u117 117),Z1390,Z1390⟩,⟨Z2276,(R Z5847 u117 117),Z2276,Z2276⟩,⟨Z3388,(R Z7133 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z599,(R (R Z4898 u76 76) u117 117),Z599,Z599⟩,⟨Z1712,(R Z5525 u93 93),Z1712,Z1712⟩,⟨(R u80 Z2493 80),Z6184,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3618,(R Z7644 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5030 u109 109) u114 114),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1920 u117 117),(R Z5664 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6592,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4607 u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1203,(R Z5208 u93 93),Z1203,Z1203⟩,⟨(R Z2188 u122 122),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6880,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4843 u76 76) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1509 62),(R Z5429 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2313,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2313,Z2313⟩,⟨Z3443,Z7223,Z3443,Z3443⟩⟩,⟨⟨Z659,Z4930,Z659,Z659⟩,⟨(R Z1759 u114 114),(R (R Z5553 u93 93) u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2631,Z6264,Z2631,Z2631⟩,⟨Z3675,Z7708,Z3675,Z3675⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5055 u63 63) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1968,(R Z5689 u117 117),Z1968,Z1968⟩,⟨(R (R Z2877 u117 117) u127 127),Z6723,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5719 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z6769 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R (R Z4728 u63 63) u127 127),Z294,Z294⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5254 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2243,(R Z5804 u114 114),Z2243,Z2243⟩,⟨Z3317,(R Z6961 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z488 u76 76),(R Z4866 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5475 u114 114),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2393 126),Z6016,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R Z7283 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1833,(R (R Z5597 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u116 (R (R Z2715 u84 84) u114 114) 116),Z6464,(R u116 (R (R Z2715 u84 84) u114 114) 116),(R u116 (R (R Z2715 u84 84) u114 114) 116)⟩,⟨Z3737,(R Z7765 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4348 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z5146 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z5744,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z6825,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4766 u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),Z5278,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,(R (R Z5833 u109 109) u117 117),Z2259,Z2259⟩,⟨Z3355,Z7047,Z3355,Z3355⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4884 u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1659,(R Z5503 u117 117),Z1659,Z1659⟩,⟨(R (R Z2451 u109 109) u127 127),Z6100,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3591,(R Z7591 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5013 u109 109),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1871,(R (R Z5639 u114 114) u117 117),Z1871,Z1871⟩,⟨(R u62 Z2777 62),(R Z6536 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3780⟩⟩,⟨⟨⟨Z158,(R Z4532 u114 114),Z158,Z158⟩,⟨(R u71 Z1171 71),(R Z5175 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,(R (R Z5764 u109 109) u117 117),Z2164,Z2164⟩,⟨(R (R Z3094 u28 28) u64 64),Z6852,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4819 u76 76) u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u90 Z1421 90),Z5304,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2285,(R Z5854 u114 114),Z2285,Z2285⟩,⟨Z3415,(R Z7147 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z620,(R (R (R Z4902 u63 63) u76 76) u127 127),Z620,Z620⟩,⟨Z1725,(R Z5532 u93 93),Z1725,Z1725⟩,⟨(R u57 Z2509 57),Z6200,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R Z7649 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z854 65),(R Z5036 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z5669,Z1925,Z1925⟩,⟨Z2837,(R Z6656 u104 104),Z2837,Z2837⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4635 u109 109) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,Z5220,Z1210,Z1210⟩,⟨Z2208,(R (R Z5782 u63 63) u127 127),Z2208,Z2208⟩,⟨(R u62 Z3192 62),Z6889,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z436,(R Z4849 u76 76),Z436,Z436⟩,⟨(R u62 Z1520 62),(R Z5446 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2320,Z5902,Z2320,Z2320⟩,⟨Z3451,(R Z7238 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4936 u63 63) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1763 u114 114),(R (R Z5563 u93 93) u109 109),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6281,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3691,(R Z7733 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z969 u67 67),(R Z5063 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1973 u104 104),(R Z5696 u114 114),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6731,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33914 ok33914)
