import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s33404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900805692213133336) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 13690830906) (lf 1351717) (lf 1351717)) (node (lf 972891882211803272) (lf 6272568599774962565128) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 893021) (lf 882793492593016864) (lf 893021) (lf 893021))) (node (node (lf 79790579942186610048679940) (lf 954848888546983964) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95119232770189) (lf 1753194) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 972852292208869384) (lf 14430134419) (lf 14430134419)) (node (lf 3211559) (lf 972878685991010346) (lf 3211559) (lf 3211559))) (node (node (lf 3288604689) (lf 1026915279751708712) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 137998641971220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1859683) (lf 7674728317161321299980) (lf 1859683) (lf 1859683)) (lf 3309929)) (node (node (lf 10330573015638421454868) (lf 11543199788) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15235375299) (lf 1130500274902138922) (lf 15235375299) (lf 15235375299)) (node (lf 1941677) (lf 738672809240461334) (lf 1941677) (lf 1941677)) (lf 14362402856))) (node (node (node (lf 1335429) (lf 125351036780568) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 125351439925306) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388921925) (lf 7969714090555602108424) (lf 44535388921925) (lf 44535388921925)) (node (lf 3252619) (lf 7010510435711887654948) (lf 3252619) (lf 3252619))) (node (node (lf 1155211) (lf 9150359765465805717532) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 138001460928574) (lf 3154468903) (lf 3154468903)) (node (lf 990909030104334484) (lf 6493920523659648335884) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244337) (lf 96764003139632) (lf 3244337) (lf 3244337))) (node (node (lf 1812127763) (lf 475176) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 137998776467478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 125909316706469) (lf 7453178241490100633620) (lf 125909316706469) (lf 125909316706469)) (lf 3187075)) (node (node (lf 51129505521691) (lf 9150503889449974857772) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907840311491) (lf 138000521297968) (lf 125907840311491) (lf 125907840311491)) (node (lf 15973843120) (lf 882787997316579350) (lf 15973843120) (lf 15973843120)) (lf 918834388870463542))) (node (node (node (lf 2483101701) (lf 112155286781976) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 126457259802696) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301325) (lf 7969741112153366380552) (lf 121510062301325) (lf 121510062301325)) (node (lf 3293453) (lf 7969876235535350530084) (lf 3293453) (lf 3293453))) (node (node (lf 112711552966797) (lf 7527172387765978988572) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 137997836664840) (lf 1450033) (lf 1450033)) (node (lf 8120901705) (lf 7010456379322219577356) (lf 8120901705) (lf 8120901705)) (node (lf 3195205) (lf 130854232637544) (lf 3195205) (lf 3195205))) (node (node (lf 83418980732527781374738436) (lf 112157300195368) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094124061) (lf 1130494776672829472) (lf 4094124061) (lf 4094124061)) (node (lf 135255904018658) (lf 828753600833699860) (lf 135255904018658) (lf 135255904018658)) (lf 100064618266635)) (node (node (lf 990879889489084556) (lf 1116987273641803820) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172895966150788) (lf 138002265882694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056371) (lf 7969714100451206758426) (lf 2056371) (lf 2056371)) (lf 13422362635))) (node (node (node (lf 13221798021) (lf 1026937269984591896) (lf 13221798021) (lf 13221798021)) (node (lf 95669055742090) (lf 126457528238156) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436416017) (lf 909828288926007304) (lf 5436416017) (lf 5436416017)) (node (lf 3326231) (lf 972878685722574886) (lf 3326231) (lf 3326231))) (node (node (lf 1695883) (lf 14362574876) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 1130511268005314572) (lf 1466515) (lf 1466515)) (node (lf 761941) (lf 6272631652368769122316) (lf 761941) (lf 761941)) (node (lf 3244369) (lf 1071964470836527172) (lf 3244369) (lf 3244369))) (node (node (lf 118209782145171) (lf 125351439925288) (lf 118209782145171) (lf 118209782145171)) (node (lf 12752191664) (lf 137999715713060) (lf 12752191664) (lf 12752191664)) (node (lf 13282128667113555558440) (lf 81370840350740) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 125353386082328)) (node (node (lf 10805813393) (lf 8412670160794827784246) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 7231754255613330292744) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712130775) (lf 84669375234074) (lf 16712130775) (lf 16712130775)) (lf 15301959780)))) (node (node (node (node (lf 548869) (lf 10469212184) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 117661971939386) (lf 125905692565667) (lf 125905692565667)) (node (lf 972891882211803272) (lf 7674521149379438624776) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2056413) (lf 936836688792567840) (lf 2056413) (lf 2056413))) (node (node (lf 79791760605869320014209030) (lf 85769020833820) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130304007577741) (lf 126459138850916) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632852) (lf 909801898499457032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326247) (lf 882798992432857130) (lf 3326247) (lf 3326247))) (node (node (lf 10805715085) (lf 100059450884136) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 1130488178931875862) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 936825695286984716) (lf 15504023779) (lf 15504023779)) (lf 3342703)) (node (node (lf 10404224881745549475850) (lf 1116987273641410604) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 55531042021443) (lf 138000118366250) (lf 55531042021443) (lf 55531042021443)) (node (lf 1957999) (lf 765694407004733462) (lf 1957999) (lf 1957999)) (lf 126452897726504))) (node (node (node (lf 1335431) (lf 94561892663320) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 8486421118188385828936) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114947140) (lf 828752500516749320) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 3350935) (lf 6494019616045590200356) (lf 3350935) (lf 3350935))) (node (node (lf 1155085) (lf 7822239228152575868956) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1130480481410842632) (lf 7449468967) (lf 7449468967)) (node (lf 135254427492562) (lf 666609715362562060) (lf 135254427492562) (lf 135254427492562)) (node (lf 3408183) (lf 972881985465417790) (lf 3408183) (lf 3408183))) (node (node (lf 10403094675) (lf 136347495383080) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 1130494776270176282) (lf 1515703) (lf 1515703)) (node (lf 125909249589412) (lf 6051252713483388846100) (lf 125909249589412) (lf 125909249589412)) (lf 3416479)) (node (node (lf 85837127663781805736280084) (lf 8486457131592242069548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112713432342661) (lf 138002266783818) (lf 112713432342661) (lf 112713432342661)) (node (lf 974965) (lf 909809595080851478) (lf 974965) (lf 974965)) (lf 12214951990))) (node (node (node (lf 4630618117) (lf 126450682773528) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 9150611991234194735176) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898132676) (lf 828755799051681800) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3244303) (lf 972867686445547556) (lf 3244303) (lf 3244303))) (node (node (lf 7527046286980976582794) (lf 9150485866255372320796) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369121227842879504) (lf 137997836943368) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12691900403601361141784) (lf 7674539165976971395084) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260743) (lf 7674755366246876266558) (lf 3260743) (lf 3260743))) (node (node (lf 14295408787) (lf 1026937269984591912) (lf 14295408787) (lf 14295408787)) (node (lf 4228341815) (lf 1130507970812559392) (lf 4228341815) (lf 4228341815)) (node (lf 135255904018598) (lf 101165002440724) (lf 135255904018598) (lf 135255904018598)) (lf 9328459800)) (node (node (lf 10805829783) (lf 7527172402059630149686) (lf 10805829783) (lf 10805829783)) (node (lf 1468229558448218118) (lf 1130517869235929162) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1126035161941164210) (lf 6272640667264605274138) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 112159515033676))) (node (node (node (lf 188423) (lf 1753112) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 9150611993433217990732) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448521) (lf 1071957875511640072) (lf 14027448521) (lf 14027448521)) (node (lf 3244315) (lf 7674728331454972461094) (lf 3244315) (lf 3244315))) (node (node (lf 1433759) (lf 10469851164) (lf 1433759) (lf 1433759)) (node (lf 12416606357) (lf 137998105378828) (lf 12416606357) (lf 12416606357)) (node (lf 6241820701) (lf 747674508655378444) (lf 6241820701) (lf 6241820701)) (node (lf 3490133) (lf 114356189265990) (lf 3490133) (lf 3490133))) (node (node (lf 963870385950048390) (lf 136347495776296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 1130534359360454692) (lf 1597507) (lf 1597507)) (node (lf 58830516477995) (lf 936830093333495828) (lf 58830516477995) (lf 58830516477995)) (lf 85771235426332)) (node (node (lf 2885984291) (lf 1035945574254034998) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 7969624018563054534664) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577650871) (lf 828753601639006240) (lf 16577650871) (lf 16577650871)) (lf 868359)))) (node (node (node (node (lf 548875) (lf 94560953106456) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 116555346772026) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486246156249423882) (lf 693629114103578632) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 974911) (lf 909815092638990368) (lf 974911) (lf 974911))) (node (node (lf 109960357789828) (lf 7379472334386467536924) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693907596) (lf 136354877866086) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330785989) (lf 8781623031379431981064) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260715) (lf 101166881488944) (lf 3260715) (lf 3260715))) (node (node (lf 11879456905) (lf 12214255656) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 1130496975025029142) (lf 105015642841255) (lf 105015642841255)) (node (lf 15504007331) (lf 7969669061156398088212) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 87421711769747) (lf 8486403088396713525292) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042086981) (lf 1130534359763107882) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911055) (lf 101165136658454) (lf 16040911055) (lf 16040911055)) (lf 819749693805658123))) (node (node (node (lf 1597579) (lf 117659287257112) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 116561655005256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323595) (lf 738665112659066888) (lf 130306155323595) (lf 130306155323595)) (node (lf 3227913) (lf 765702103586127908) (lf 3227913) (lf 3227913))) (node (node (lf 42334217805837) (lf 918820090991296540) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 1130491476527284232) (lf 12819243183) (lf 12819243183)) (node (lf 135254427492502) (lf 666609717644263436) (lf 135254427492502) (lf 135254427492502)) (node (lf 3391803) (lf 114361557975110) (lf 3391803) (lf 3391803))) (node (node (lf 12013723795) (lf 1026930672914726952) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 1130507970409906202) (lf 33539064422427) (lf 33539064422427)) (node (lf 61029942616135) (lf 7010483405318030360596) (lf 61029942616135) (lf 61029942616135)) (lf 3539325)) (node (node (lf 121506840682651) (lf 125355869110316) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377247941) (lf 1130511271360757822) (lf 125908377247941) (lf 125908377247941)) (node (lf 679987) (lf 6051252716781923729434) (lf 679987) (lf 679987)) (lf 1105978))) (node (node (node (lf 10000343173) (lf 117661166534680) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 116561923440716) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 765686710423339016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3178773) (lf 828759099599880230) (lf 3178773) (lf 3178773))) (node (node (lf 1215997189231296518) (lf 8486421093999130017820) (lf 1215997189231296518) (lf 1215997189231296518)) (node (lf 1450159) (lf 1130488178260787212) (lf 1450159) (lf 1450159)) (node (lf 136903762026697) (lf 6272613637970259607564) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162443) (lf 1071961172301643838) (lf 3162443) (lf 3162443))) (node (node (lf 14295408773) (lf 1753128) (lf 14295408773) (lf 14295408773)) (node (lf 12819292335) (lf 1130517866417356832) (lf 12819292335) (lf 12819292335)) (node (lf 57731273498665) (lf 855765300040679444) (lf 57731273498665) (lf 57731273498665)) (lf 9060171800)) (node (node (lf 12819095703) (lf 8486403093894271664182) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 1130534362313244752) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023543) (lf 7010528444612839030810) (lf 2023543) (lf 2023543)) (lf 1035944471588290644))) (node (node (node (lf 1237127) (lf 16643981336) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1026938377012543572) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399313) (lf 882780298453483528) (lf 14027399313) (lf 14027399313)) (node (lf 3490077) (lf 972868784883286054) (lf 3490077) (lf 3490077))) (node (node (lf 1187857) (lf 9150620974244193681436) (lf 1187857) (lf 1187857)) (node (lf 12349489300) (lf 1130491477332590612) (lf 12349489300) (lf 12349489300)) (node (lf 14832738461) (lf 7674638245168773726220) (lf 14832738461) (lf 14832738461)) (node (lf 3490145) (lf 1071975465952804952) (lf 3490145) (lf 3490145))) (node (node (lf 48929945346069) (lf 7822239236948668891180) (lf 48929945346069) (lf 48929945346069)) (node (lf 5570617411) (lf 1130507971215212582) (lf 5570617411) (lf 5570617411)) (node (lf 7315742821) (lf 7969687076654419230742) (lf 7315742821) (lf 7315742821)) (lf 954848892238331932)) (node (node (lf 12013838499) (lf 136351656640566) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 828743704423596040) (lf 57729796874249) (lf 57729796874249)) (node (lf 1693419988264583272) (lf 7674638256163890004000) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 16643981323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286634520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841275035683) (lf 15435874362) (lf 25841275035683) (lf 25841275035683)) (node (lf 113263389532298) (lf 6272613635771236352008) (lf 113263389532298) (lf 113263389532298)) (node (lf 3187075) (lf 1071944679627227168) (lf 3187075) (lf 3187075))) (node (node (lf 106507) (lf 94568469331996) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 137997837049864) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 5903624713299868942348) (lf 121510330671253) (lf 121510330671253)) (node (lf 3457325) (lf 7969876242132420296752) (lf 3457325) (lf 3457325))) (node (node (lf 14027202705) (lf 109955995090984) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322647) (lf 1130511268676403222) (lf 135802505322647) (lf 135802505322647)) (node (lf 107598678076773038304280644) (lf 6272586620770541846548) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3449251)) (node (node (lf 86871821664394) (lf 112161729380396) (lf 86871821664394) (lf 86871821664394)) (node (lf 112713432342723) (lf 138000521019440) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040960177) (lf 7674701301061115166742) (lf 16040960177) (lf 16040960177)) (lf 11543863340))) (node (node (node (lf 7158066364012550996100) (lf 918834384642424856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 9150539933640156676168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 828753600028393480) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178765) (lf 792723701350400036) (lf 3178765) (lf 3178765))) (node (node (lf 95118293082253) (lf 1026906483658801180) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 1130500272620437512) (lf 16040452267) (lf 16040452267)) (node (lf 8120901717) (lf 675616916899020812) (lf 8120901717) (lf 8120901717)) (node (lf 3277119) (lf 111063023288394) (lf 3277119) (lf 3277119))) (node (node (lf 7748434236364146507923) (lf 954875276826345512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455804051482) (lf 1130517866014703642) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 61029808136231) (lf 7674566191972782178324) (lf 61029808136231) (lf 61029808136231)) (lf 3441023)) (node (node (lf 121506840682637) (lf 8486529189186280128556) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670172896167502018) (lf 138001460822078) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2023635) (lf 7231844337501482516506) (lf 2023635) (lf 2023635)) (lf 9060565050))) (node (node (node (lf 11074117765) (lf 1117002666804314136) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 9150539935839179931724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 7969786148149640167432) (lf 16040714443) (lf 16040714443)) (node (lf 3211543) (lf 882806693175001126) (lf 3211543) (lf 3211543))) (node (node (lf 1433745) (lf 8412670146501176623132) (lf 1433745) (lf 1433745)) (node (lf 1450129) (lf 1130496974353940492) (lf 1450129) (lf 1450129)) (node (lf 1117012018962530504) (lf 7453205258689818394636) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3375437) (lf 909834883848290372) (lf 3375437) (lf 3375437))) (node (node (lf 1252013892092182534) (lf 15435874344) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819308705) (lf 1130496975964553252) (lf 12819308705) (lf 12819308705)) (node (lf 66527500738633) (lf 7969876226739257507860) (lf 66527500738633) (lf 66527500738633)) (lf 116557561364504)) (node (node (lf 2214830097) (lf 8412634131997808754742) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874311) (lf 5682227753418909384712) (lf 57729796874311) (lf 57729796874311)) (node (lf 974951) (lf 101165405093914) (lf 974951) (lf 974951)) (lf 126458199597158))) (node (node (node (lf 40134925950981) (lf 819740897712603164) (lf 40134925950981) (lf 40134925950981)) (node (lf 90673421238059478307602444) (lf 14227947604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430150867) (lf 882780300735184904) (lf 14430150867) (lf 14430150867)) (node (lf 3244321) (lf 972868785957175334) (lf 3244321) (lf 3244321))) (node (node (lf 5435957261) (lf 918828887084204072) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1130500273425743892) (lf 1499191) (lf 1499191)) (node (lf 729121) (lf 936849886958714892) (lf 729121) (lf 729121)) (lf 3424613)) (node (node (lf 18143619751945) (lf 900814488306401324) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624713411) (lf 1130517866820010022) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 7674566193072293806102) (lf 7315693613) (lf 7315693613)) (lf 100059182333963)) (node (node (lf 15235080355) (lf 117661166534714) (lf 15235080355) (lf 15235080355)) (node (lf 114912455598217) (lf 7674512142180183867400) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712122584) (lf 101165808025632) (lf 16712122584) (lf 16712122584)) (lf 136348770959466))))) (node (node (node (node (node (lf 90117) (lf 918820090991050776) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 1026932871938015290) (lf 55528357437477) (lf 55528357437477)) (node (lf 114362699776136) (lf 828744803935240200) (lf 114362699776136) (lf 114362699776136)) (node (lf 761917) (lf 7674728328156437577760) (lf 761917) (lf 761917))) (node (node (lf 79791760533807327459983364) (lf 10469310492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 16644751480) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 74773770584072) (lf 1744981) (lf 1744981)) (node (lf 3227943) (lf 101166479114282) (lf 3227943) (lf 3227943))) (node (node (lf 5436088337) (lf 1035922479140667432) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 1130514567077117972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913040483) (lf 7969876222341210996748) (lf 6913040483) (lf 6913040483)) (lf 3359083)) (node (node (lf 10330573015638421438472) (lf 1026915279751823404) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1017928978064244931) (lf 138001058709546) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15906676941) (lf 828753600967917590) (lf 15906676941) (lf 15906676941)) (lf 14361624587))) (node (node (node (lf 1597573) (lf 126450682626072) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1117018059967332410) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 720650714149552136) (lf 44535388921869) (lf 44535388921869)) (node (lf 3285391) (lf 7969741127546529169444) (lf 3285391) (lf 3285391))) (node (node (lf 1269899) (lf 819740897981153308) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 16845283398) (lf 4228243499) (lf 4228243499)) (node (lf 990910679573102740) (lf 828743704692031500) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260721) (lf 7969930285327948841008) (lf 3260721) (lf 3260721))) (node (node (lf 3422773267) (lf 125351036928040) (lf 3422773267) (lf 3422773267)) (node (lf 9076626847213796245654) (lf 1130534358420930582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 130307497435301) (lf 7674539170375017906196) (lf 130307497435301) (lf 130307497435301)) (lf 3219847)) (node (node (lf 15944730714125) (lf 963886880033243180) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 1130534360165761072) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857723101360) (lf 936831191234428950) (lf 130857723101360) (lf 130857723101360)) (lf 954863185889493046))) (node (node (node (lf 4630585349) (lf 116553870163992) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 13422641224) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323533) (lf 747672311913824264) (lf 130306155323533) (lf 130306155323533)) (node (lf 3326221) (lf 936838887815823396) (lf 3326221) (lf 3326221))) (node (node (lf 6346382602072256233604) (lf 7822320292945868685340) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055115281) (lf 1130514566271811592) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973286937) (lf 7231817308207136849932) (lf 5973286937) (lf 5973286937)) (node (lf 3162439) (lf 7969876249829001691198) (lf 3162439) (lf 3162439))) (node (node (lf 10182981044251920580612) (lf 1117004865827602472) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094009373) (lf 1130496975696117792) (lf 4094009373) (lf 4094009373)) (node (lf 1108016365720846502) (lf 7969741118750436147220) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 85770966892568)) (node (node (lf 990878240020267148) (lf 12214288438) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172896167501956) (lf 138002668585030) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859795) (lf 720660609754202138) (lf 1859795) (lf 1859795)) (lf 13422911560))) (node (node (node (lf 7231862348606289805445) (lf 1035944469373550616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 94569476931722) (lf 13691076684) (lf 94569476931722) (lf 94569476931722)) (node (lf 1513254010118275088) (lf 936849886690279432) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3424537) (lf 101166210678822) (lf 3424537) (lf 3424537))) (node (node (lf 1302663) (lf 1035945572509204508) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 137998105100300) (lf 12282388643) (lf 12282388643)) (node (lf 761933) (lf 7969732107153134878732) (lf 761933) (lf 761933)) (node (lf 3342673) (lf 972888576092618822) (lf 3342673) (lf 3342673))) (node (node (lf 118209782210711) (lf 1117018059967332392) (lf 118209782210711) (lf 118209782210711)) (node (lf 12752191648) (lf 1130514568150859812) (lf 12752191648) (lf 12752191648)) (node (lf 61030211084331) (lf 7674755343157132083220) (lf 61030211084331) (lf 61030211084331)) (lf 125353654517784)) (node (node (lf 88521290514576) (lf 8486457137089800208438) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729796874309) (lf 630578719320277000) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712130743) (lf 936833391868379162) (lf 16712130743) (lf 16712130743)) (lf 15436144742)))) (node (node (node (node (lf 548871) (lf 1026906483658555416) (lf 548871) (lf 548871)) (node (lf 15369281699) (lf 14227767354) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 7969669054559328321544) (lf 1663051) (lf 1663051)) (node (lf 1941725) (lf 972865486348402720) (lf 1941725) (lf 1941725))) (node (node (lf 79174032212100) (lf 1116978477548240924) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 15301689444) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726246480931749908) (lf 7969930263337716285448) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3457321) (lf 93465468256298) (lf 3457321) (lf 3457321))) (node (node (lf 11879456909) (lf 900819985864507432) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 1130491477466808342) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 972854492306014220) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 1270030489893355530) (lf 7527172396562072010796) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 46734412161093) (lf 1130514568553513002) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960551) (lf 7674638250666331865110) (lf 7449960551) (lf 7449960551)) (lf 126450682626059))) (node (node (node (lf 1597575) (lf 900814488306286616) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 918844282260521032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114897932) (lf 7010501413119470108680) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 3547567) (lf 7010528450110397169700) (lf 3547567) (lf 3547567))) (node (node (lf 24740957921293) (lf 100066027552796) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449600047) (lf 1130484879457419272) (lf 7449600047) (lf 7449600047)) (node (lf 118761685926038) (lf 7453151215494289850380) (lf 118761685926038) (lf 118761685926038)) (node (lf 3424567) (lf 104465953521726) (lf 3424567) (lf 3424567))) (node (node (lf 12013707411) (lf 918844280247222312) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 1130496975293464602) (lf 16711622839) (lf 16711622839)) (node (lf 1062975421309026468) (lf 6125039689778361270292) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3441021)) (node (node (lf 85837127663781805736230924) (lf 954857686116761644) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377215173) (lf 138002669437008) (lf 125908377215173) (lf 125908377215173)) (node (lf 974947) (lf 7969930271034297679894) (lf 974947) (lf 974947)) (lf 1026920777309929483))) (node (node (node (lf 4630683653) (lf 7114014744) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 1035937872572366920) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 7010528434717234380808) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3260687) (lf 1071946878650482724) (lf 3260687) (lf 3260687))) (node (node (lf 7527046286980775231620) (lf 7822338307344378200092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369121227842846736) (lf 1130534357481406472) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311441764553) (lf 7969687071156861091852) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293511) (lf 909831585313407038) (lf 3293511) (lf 3293511))) (node (node (lf 10537312389) (lf 1035944469373550632) (lf 10537312389) (lf 10537312389)) (node (lf 4228341807) (lf 1130511269347491872) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720846502) (lf 936849887495585812) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 100064618266648)) (node (node (lf 12819112095) (lf 963880283634466870) (lf 12819112095) (lf 12819112095)) (node (lf 1468229558381068294) (lf 138002266128458) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 991349) (lf 828753601236353050) (lf 991349) (lf 991349)) (lf 117661972357204))) (node (node (node (lf 319495) (lf 125358687682584) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 1035940071595622476) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432137) (lf 855758700689211400) (lf 14027432137) (lf 14027432137)) (node (lf 3277083) (lf 7969876236634862157862) (lf 3277083) (lf 3277083))) (node (node (lf 1695903) (lf 136349911810076) (lf 1695903) (lf 1695903)) (node (lf 12013838485) (lf 1130534357749841932) (lf 12013838485) (lf 12013838485)) (node (lf 6241755165) (lf 828755799320117260) (lf 6241755165) (lf 6241755165)) (node (lf 3178841) (lf 118754235842630) (lf 3178841) (lf 3178841))) (node (node (lf 963870386419851398) (lf 819749694074175532) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4765294659) (lf 1130496976098770982) (lf 4765294659) (lf 4765294659)) (node (lf 13355938164705535475754) (lf 972858890352525332) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 819740903416971292)) (node (node (lf 2886000675) (lf 125356540198966) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 630578721601978376) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117028512710705334) (lf 747685503771656224) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1138794)))) (node (node (node (node (lf 286739) (lf 100059182333976) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 1753146) (lf 15369281669) (lf 15369281669)) (node (lf 1486246156182241290) (lf 7969687068957837836296) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 909375) (lf 7969930276531855818784) (lf 909375) (lf 909375))) (node (node (lf 109960827576454) (lf 7527046286976412385308) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062944631225090188) (lf 16643981418) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237829) (lf 1071931485487693832) (lf 121510599237829) (lf 121510599237829)) (node (lf 3309867) (lf 972878686393663536) (lf 3309867) (lf 3309867))) (node (node (lf 14026940553) (lf 1026920777309929512) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841239) (lf 1130500273559961622) (lf 105015642841239) (lf 105015642841239)) (node (lf 1035953273856082082) (lf 675621314945531924) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375481)) (node (node (lf 711654513434574986) (lf 900814490588217388) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042021381) (lf 138001058758704) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911023) (lf 936849887629803542) (lf 16040911023) (lf 16040911023)) (lf 94567328596012))) (node (node (node (lf 1335443) (lf 11543085080) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 8412670170690432434248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 8781388844198808289288) (lf 114912724082829) (lf 114912724082829)) (node (lf 3260681) (lf 828759099465662500) (lf 3260681) (lf 3260681))) (node (node (lf 80999653353768227677749252) (lf 954848888547131420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 1130493675550572552) (lf 16040468655) (lf 16040468655)) (node (lf 135254360342678) (lf 8781316788803793485836) (lf 135254360342678) (lf 135254360342678)) (node (lf 3440955) (lf 118759604551750) (lf 3440955) (lf 3440955))) (node (node (lf 14161207443) (lf 1035937872303685672) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1130511268944838682) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616103) (lf 7231844334202947633172) (lf 61029942616103) (lf 61029942616103)) (lf 3359103)) (node (node (lf 86322065875085) (lf 126455380754476) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 138001460543550) (lf 117111747289221) (lf 117111747289221)) (node (lf 13651122103079349665842) (lf 6125039693076896153626) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 475147))) (node (node (node (lf 11074084997) (lf 13422362648) (lf 11074084997) (lf 11074084997)) (node (lf 58827026571307) (lf 8412670172889455689804) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854109071898083468) (lf 828759097586614280) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3195157) (lf 7969786164642314584102) (lf 3195157) (lf 3195157))) (node (node (lf 1187979) (lf 918820093004709916) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 1130491476795719692) (lf 11879686289) (lf 11879686289)) (node (lf 1117012018962530504) (lf 7010483400919983849484) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195211) (lf 936856480001867844) (lf 3195211) (lf 3195211))) (node (node (lf 954848892909928580) (lf 125358687682600) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819292319) (lf 137999447556128) (lf 12819292319) (lf 12819292319)) (node (lf 66527500755017) (lf 882786895523250196) (lf 66527500755017) (lf 66527500755017)) (lf 109960491499544)) (node (node (lf 855771900802187414) (lf 900819988146356278) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 57729259987013) (lf 138003205652568) (lf 57729259987013) (lf 57729259987013)) (node (lf 991351) (lf 7453250302382673575962) (lf 991351) (lf 991351)) (lf 116557561544788))) (node (node (node (lf 1368199) (lf 1035953265466703896) (lf 1368199) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 117661972119636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 941365585509941392) (lf 7453367386077380771848) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3522845) (lf 91266445000742) (lf 3522845) (lf 3522845))) (node (node (lf 1140957193) (lf 819749693805658152) (lf 1140957193) (lf 1140957193)) (node (lf 101167016476820) (lf 1130493676355878932) (lf 101167016476820) (lf 101167016476820)) (node (lf 121510263619740) (lf 7969786150348663422988) (lf 121510263619740) (lf 121510263619740)) (lf 3514795)) (node (node (lf 18143619768329) (lf 100067101294636) (lf 18143619768329) (lf 18143619768329)) (node (lf 6644359235) (lf 1130511269750145062) (lf 6644359235) (lf 6644359235)) (node (lf 7315742797) (lf 693636812966674454) (lf 7315742797) (lf 7315742797)) (lf 10470121500)) (node (node (lf 15235063971) (lf 1026920777712959542) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 7010429355525432049672) (lf 57730333745161) (lf 57730333745161)) (node (lf 1693419988264583256) (lf 792721502327144480) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 16644137080)))) (node (node (node (node (lf 1106053) (lf 116553870016536) (lf 1106053) (lf 1106053)) (node (lf 30239321546787) (lf 868410) (lf 30239321546787) (lf 30239321546787)) (node (lf 112163810721930) (lf 828750301493461000) (lf 112163810721930) (lf 112163810721930)) (node (lf 3195139) (lf 6272640672762163413028) (lf 3195139) (lf 3195139))) (node (node (lf 221195) (lf 8412490002516081475612) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 137998105485324) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217476) (lf 6051198665889813790732) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3522861) (lf 882802290967740464) (lf 3522861) (lf 3522861))) (node (node (lf 1204243) (lf 112155286781992) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 137998776188950) (lf 135801968320663) (lf 135801968320663)) (node (lf 107598678076773038304280612) (lf 7010456383720266088468) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473785)) (node (node (lf 1286173) (lf 8412634126500250615852) (lf 1286173) (lf 1286173)) (node (lf 117111478853827) (lf 1130514568956166192) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040730801) (lf 855766399552307222) (lf 16040730801) (lf 16040730801)) (lf 94567328989228))) (node (node (node (lf 1089541) (lf 954863182198259736) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 14362935368) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301381) (lf 7231871349203642138632) (lf 121510062301381) (lf 121510062301381)) (node (lf 3195149) (lf 101166076461092) (lf 3195149) (lf 3195149))) (node (node (lf 112710479126669) (lf 1035913683047759900) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 138001058430984) (lf 12819226791) (lf 12819226791)) (node (lf 5973385241) (lf 6051225687487578062860) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 972891881070067792) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 13690830888) (lf 1220629) (lf 1220629)) (node (lf 11584825526706189451290) (lf 137999044902938) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 108203214782563847118798886) (lf 7969714097152671875092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9059893259)) (node (node (lf 121506572181645) (lf 1026915280154820652) (lf 121506572181645) (lf 121506572181645)) (node (lf 7822338331541218279556) (lf 1130534361105285182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2023603) (lf 720660607472500762) (lf 2023603) (lf 2023603)) (lf 9329000506))) (node (node (node (lf 13221601413) (lf 954875276826345496) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 117661435248716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130855844045002) (lf 792708308187611144) (lf 130855844045002) (lf 130855844045002)) (node (lf 3227927) (lf 101166210400294) (lf 3227927) (lf 3227927))) (node (node (lf 1695889) (lf 8486457122796149047324) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 1130500272888872972) (lf 3959873587) (lf 3959873587)) (node (lf 136354006221000) (lf 7674566187574735667212) (lf 136354006221000) (lf 136354006221000)) (node (lf 3457357) (lf 7969930296323065118788) (lf 3457357) (lf 3457357))) (node (node (lf 1252030384833748998) (lf 868392) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 12819243169) (lf 1130500274499485732) (lf 12819243169) (lf 12819243169)) (node (lf 66527500738601) (lf 882786897804951572) (lf 66527500738601) (lf 66527500738601)) (lf 14362402840)) (node (node (lf 2214797329) (lf 8486421108292781178934) (lf 2214797329) (lf 2214797329)) (node (lf 44535120453641) (lf 5903588682303826657288) (lf 44535120453641) (lf 44535120453641)) (node (lf 974903) (lf 972878684917268506) (lf 974903) (lf 974903)) (lf 126458199326731))) (node (node (node (lf 22541666230281) (lf 85765799608348) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292645) (lf 136353669906516) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 8781532959386884407304) (lf 14295916739) (lf 14295916739)) (node (lf 3277089) (lf 1071947978162110502) (lf 3277089) (lf 3277089))) (node (node (lf 2214731785) (lf 954857684640038952) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 138001058529300) (lf 30239992635415) (lf 30239992635415)) (node (lf 663585) (lf 101164465848332) (lf 663585) (lf 663585)) (lf 3457381)) (node (node (lf 48930482233365) (lf 918828887084318764) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161584323) (lf 1130522264866586662) (lf 14161584323) (lf 14161584323)) (node (lf 7315497005) (lf 7969714098252183502870) (lf 7315497005) (lf 7315497005)) (lf 100064886702120)) (node (node (lf 12013887651) (lf 13422362682) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 7969660047360073564168) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712122552) (lf 855771894828744736) (lf 16712122552) (lf 16712122552)) (lf 85764591550488))))) (node (node (node (node (node (lf 155653) (lf 954848888546885656) (lf 155653) (lf 155653)) (node (lf 10773096719422698307588) (lf 1035940071326974010) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 118760746287240) (lf 7231799291609604079624) (lf 118760746287240) (lf 118760746287240)) (node (lf 1711431637323710524) (lf 7969876233336327274528) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 79791760605864921497911300) (lf 1026906483658653724) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 1035953272982913124) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 7674755336560062316552) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260711) (lf 855777394668585002) (lf 3260711) (lf 3260711))) (node (node (lf 5436219409) (lf 94565113888808) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 1130517865612050452) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181475939) (lf 972854491232124940) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 1269787) (lf 1035922479140782124) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1130507971483648042) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 747680006213517334) (lf 15906676909) (lf 15906676909)) (lf 1105960))) (node (node (node (lf 1138823) (lf 7113867288) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 126450951569466) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 6125057697579801018376) (lf 42336231399437) (lf 42336231399437)) (node (lf 3293443) (lf 747687705076613156) (lf 3293443) (lf 3293443))) (node (node (lf 1400971) (lf 7379517370382741323804) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 138002668888144) (lf 7449468971) (lf 7449468971)) (node (lf 119311441748119) (lf 7010429357724455305228) (lf 119311441748119) (lf 119311441748119)) (node (lf 3309873) (lf 936845486496284720) (lf 3309873) (lf 3309873))) (node (node (lf 5570256915) (lf 126450682773544) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651826838) (lf 1130491477735243802) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 129757741859012) (lf 7969687075554907602964) (lf 129757741859012) (lf 129757741859012)) (lf 3375485)) (node (node (lf 51129237069837) (lf 116559775957036) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111747322053) (lf 138001461477438) (lf 117111747322053) (lf 117111747322053)) (node (lf 15973613744) (lf 82470351978518) (lf 15973613744) (lf 15973613744)) (lf 117659958427659))) (node (node (node (lf 1409392645) (lf 14361772056) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 136352864600136) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 8781397851398063046664) (lf 121509793800333) (lf 121509793800333)) (node (lf 3162383) (lf 972867685371658276) (lf 3162383) (lf 3162383))) (node (node (lf 7526974222789667537028) (lf 109961632350236) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215841098488869093392) (lf 1130517864806744072) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120901657) (lf 693631313126834188) (lf 8120901657) (lf 8120901657)) (node (lf 3211591) (lf 936853181466984510) (lf 3211591) (lf 3211591))) (node (node (lf 10537312403) (lf 117661971939368) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 1130500274231050272) (lf 1564735) (lf 1564735)) (node (lf 130857387704486) (lf 7969786154746709934100) (lf 130857387704486) (lf 130857387704486)) (lf 85771235328024)) (node (node (lf 990879889489035404) (lf 1026920777309962294) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1468213065706651654) (lf 16845176902) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 1859763) (lf 6272631660065350516762) (lf 1859763) (lf 1859763)) (lf 954875280517398604))) (node (node (node (lf 1105927) (lf 116555346771992) (lf 1105927) (lf 1105927)) (node (lf 95668988559498) (lf 136353133035596) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912858317001) (lf 972878683709308936) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162395) (lf 1071957877524906022) (lf 3162395) (lf 3162395))) (node (node (lf 1433735) (lf 125354795368476) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 1130514566540247052) (lf 12282388627) (lf 12282388627)) (node (lf 761885) (lf 738667311682322444) (lf 761885) (lf 761885)) (node (lf 3391829) (lf 111057654333510) (lf 3391829) (lf 3391829))) (node (node (lf 819742003734659206) (lf 126450951569448) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752126112) (lf 1130517866685792292) (lf 12752126112) (lf 12752126112)) (node (lf 59930564976683) (lf 7969903248337021779988) (lf 59930564976683) (lf 59930564976683)) (lf 126452897726488)) (node (node (lf 1335331) (lf 954863183674900534) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 7453115184498247565320) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781975) (lf 972862188887408666) (lf 16577781975) (lf 16577781975)) (lf 15435874315)))) (node (node (node (node (lf 155659) (lf 85769020735512) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 1026937269984591930) (lf 11611185285) (lf 11611185285)) (node (lf 58829040083011) (lf 675614717875765256) (lf 58829040083011) (lf 58829040083011)) (node (lf 16779149532) (lf 87967910117408) (lf 16779149532) (lf 16779149532))) (node (node (lf 900799099506311300) (lf 6715389547731715719196) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 136354743648356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726248130400518164) (lf 936823496263729160) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3162411) (lf 936842187961401386) (lf 3162411) (lf 3162411))) (node (node (lf 14026940557) (lf 918834384642424872) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 1130493676490096662) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789603) (lf 828744804740546580) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 1270046982634954762) (lf 7822320301741961707564) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 55530505183301) (lf 1130517867088445482) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960495) (lf 792716004769005590) (lf 7449960495) (lf 7449960495)) (lf 9329000488))) (node (node (node (lf 1204363) (lf 918828887084204056) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 9150503904843137646664) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 738665110377365512) (lf 114912724082885) (lf 114912724082885)) (node (lf 3178761) (lf 7453250307880231714852) (lf 3178761) (lf 3178761))) (node (node (lf 42334217707533) (lf 8412535038512355262492) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702699) (lf 1130485978969063432) (lf 11879702699) (lf 11879702699)) (node (lf 1108004270019068054) (lf 7674512144379207122956) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3522871) (lf 107764488126532) (lf 3522871) (lf 3522871))) (node (node (lf 14161191059) (lf 954873077803057192) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1130500273828397082) (lf 16711622839) (lf 16711622839)) (node (lf 129757741613220) (lf 6272613642368306118676) (lf 129757741613220) (lf 129757741613220)) (lf 3473789)) (node (node (lf 88521223397525) (lf 9150539918246993887276) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853765) (lf 16845832296) (lf 117111478853765) (lf 117111478853765)) (node (lf 974931) (lf 936831192845123606) (lf 974931) (lf 974931)) (lf 1035927979182309430))) (node (node (node (lf 4630814725) (lf 918844280247222296) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 9150620998433449492552) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707800064226900869260) (lf 765686708141637640) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3293455) (lf 828755801064947750) (lf 3293455) (lf 3293455))) (node (node (lf 385041) (lf 112160655638556) (lf 385041) (lf 385041)) (node (lf 1369121227708629008) (lf 1130484879725854732) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 136903762043093) (lf 6051252709085342334988) (lf 136903762043093) (lf 136903762043093)) (node (lf 3342663) (lf 7969930293024530235454) (lf 3342663) (lf 3342663))) (node (node (lf 117108525670533) (lf 116555346772008) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309039) (lf 137999447277600) (lf 4228309039) (lf 4228309039)) (node (lf 66527500755045) (lf 972878684514615316) (lf 66527500755045) (lf 66527500755045)) (lf 100059182202891)) (node (node (lf 10671579287) (lf 109963377180726) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 1130534361910591562) (lf 1646665) (lf 1646665)) (node (lf 958565) (lf 6494019610548032061466) (lf 958565) (lf 958565)) (lf 14228217940))) (node (node (node (lf 581639) (lf 136353804124184) (lf 581639) (lf 581639)) (node (lf 59926672416811) (lf 1117004865827848268) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724066449) (lf 7969849198544423469064) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293467) (lf 882796793409601574) (lf 3293467) (lf 3293467))) (node (node (lf 1695919) (lf 1026906484061798428) (lf 1695919) (lf 1695919)) (node (lf 12416491669) (lf 1130485979774369812) (lf 12416491669) (lf 12416491669)) (node (lf 14832804045) (lf 7969759128750899150860) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 130849266532422) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 7379517379178834346028) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033730115) (lf 1130500274633703462) (lf 5033730115) (lf 5033730115)) (node (lf 13355929156955920744490) (lf 6272586621870053474326) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 918820095219302428)) (node (node (lf 11208532131) (lf 126456051843126) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 5682263782215928414216) (lf 57730333810761) (lf 57730333810761)) (node (lf 2039929) (lf 7674611234566125731872) (lf 2039929) (lf 2039929)) (lf 16643981319)))) (node (node (node (node (lf 548883) (lf 3892641816) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 125358687682618) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 693629116385280008) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 210014640652350) (lf 936836690403262496) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 109960827576452) (lf 7822194192156302082076) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062946280693858444) (lf 9150621013826612281444) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237781) (lf 5534689831825006821388) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326251) (lf 101166881767472) (lf 3326251) (lf 3326251))) (node (node (lf 11879587985) (lf 1035927976698888232) (lf 11879587985) (lf 11879587985)) (node (lf 100617327796375) (lf 138001058545686) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 6051225691885624573972) (lf 1876069) (lf 1876069)) (lf 3408249)) (node (node (lf 86871888846986) (lf 9150485875051465343020) (lf 86871888846986) (lf 86871888846986)) (node (lf 97926090784102505085681668) (lf 1130507971886301232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407076245678) (lf 972878684648833046) (lf 131407076245678) (lf 131407076245678)) (lf 918828891312324652))) (node (node (node (lf 1597587) (lf 1116987273641295896) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 8486457146985404858440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 6272640657369000624136) (lf 121509793849541) (lf 121509793849541)) (node (lf 3293449) (lf 7010555471708161441828) (lf 3293449) (lf 3293449))) (node (node (lf 81000833945388945089052676) (lf 117658213629980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 1130494775062216712) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 7674521151578461880332) (lf 1777753) (lf 1777753)) (node (lf 3473723) (lf 12348883014) (lf 3473723) (lf 3473723))) (node (node (lf 12013756563) (lf 109958276907048) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 137999044624410) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731273252903) (lf 720657308937617428) (lf 57731273252903) (lf 57731273252903)) (lf 3383707)) (node (node (lf 88521223348365) (lf 11543593004) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311429) (lf 1130514569895690302) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056439) (lf 6272613645666841002010) (lf 2056439) (lf 2056439)) (lf 1138746))) (node (node (node (lf 13221568645) (lf 1035937872303685656) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 8486457149184428113996) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 7231916385199915925512) (lf 14027448523) (lf 14027448523)) (node (lf 3227925) (lf 792724800862027814) (lf 3227925) (lf 3227925))) (node (node (lf 1187975) (lf 9150503880653881835548) (lf 1187975) (lf 1187975)) (node (lf 1450157) (lf 1130493675819008012) (lf 1450157) (lf 1450157)) (node (lf 119311374647496) (lf 7231844329804901122060) (lf 119311374647496) (lf 119311374647496)) (node (lf 3260747) (lf 972885277557702724) (lf 3260747) (lf 3260747))) (node (node (lf 1237015) (lf 136353804124200) (lf 1237015) (lf 1237015)) (node (lf 105015575691422) (lf 1130534359092019232) (lf 105015575691422) (lf 105015575691422)) (node (lf 66527500754985) (lf 7453367392674450538516) (lf 66527500754985) (lf 66527500754985)) (lf 112159514787864)) (node (node (lf 1318945) (lf 9150485880549023481910) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 138004682096744) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147495) (lf 7674611231267590848538) (lf 8121147495) (lf 8121147495)) (lf 1753223))) (node (node (node (lf 1122313) (lf 1117018059967332376) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 1117010369560117332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728595) (lf 7674728314962298044424) (lf 1728595) (lf 1728595)) (node (lf 3178785) (lf 7969930279830390702118) (lf 3178785) (lf 3178785))) (node (node (lf 2214731789) (lf 94561892663336) (lf 2214731789) (lf 2214731789)) (node (lf 11946721428) (lf 1130494775867523092) (lf 11946721428) (lf 11946721428)) (node (lf 761889) (lf 792710507210866700) (lf 761889) (lf 761889)) (lf 3375461)) (node (node (lf 48930482233367) (lf 8412535047308448284716) (lf 48930482233367) (lf 48930482233367)) (node (lf 5570650179) (lf 137999849930790) (lf 5570650179) (lf 5570650179)) (node (lf 7315742765) (lf 828750302432985110) (lf 7315742765) (lf 7315742765)) (lf 1035913685262712860)) (node (node (lf 11476983971) (lf 918844280247222330) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527527676485861384) (lf 7231790284410349322248) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1693419988130267224) (lf 101165807747104) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 125353654567012)))) (node (node (node (node (lf 1138821) (lf 14361624600) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 16643981370) (lf 30239724216359) (lf 30239724216359)) (node (lf 113263322349706) (lf 7231844327605877866504) (lf 113263322349706) (lf 113263322349706)) (node (lf 3219847) (lf 6494001601647080685604) (lf 3219847) (lf 3219847))) (node (node (lf 352267) (lf 8486276978811053899804) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 137998776573974) (lf 4228259887) (lf 4228259887)) (node (lf 990910679573217428) (lf 6124985642184786214924) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3178801) (lf 936845484885590064) (lf 3178801) (lf 3178801))) (node (node (lf 1543675923) (lf 116553870164008) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1130514567211335702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 107598678076771388835266596) (lf 7231817312605183361044) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506553)) (node (node (lf 18143888236565) (lf 8486421102795223040044) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571876035) (lf 1130517867491098672) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906513073) (lf 882787995034877974) (lf 15906513073) (lf 15906513073)) (lf 900819990360948790))) (node (node (node (lf 872488965) (lf 1026920777309929496) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 1117010368754810952) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 747672309632122888) (lf 130306155323589) (lf 130306155323589)) (node (lf 3244301) (lf 855774096133701668) (lf 3244301) (lf 3244301))) (node (node (lf 112711552868493) (lf 85769020981276) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 1130507969201946632) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 6125012663782550487052) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 114361558171728) (lf 3547567) (lf 3547567))) (node (node (lf 46731190542357) (lf 1026932871938015272) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834533905444192282) (lf 1130534358689366042) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 131407143526567) (lf 720657311219318804) (lf 131407143526567) (lf 131407143526567)) (lf 85771235328007)) (node (node (lf 720662262378037388) (lf 9150611975841031946284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412634141899923931268) (lf 138001863196740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056419) (lf 7453205266386399789082) (lf 2056419) (lf 2056419)) (lf 117661167050824))) (node (node (node (lf 11074183301) (lf 1117004865827602456) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1117010369023246412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 882806691161735176) (lf 1712209) (lf 1712209)) (node (lf 3277079) (lf 909828290939273254) (lf 3277079) (lf 3277079))) (node (node (lf 1302667) (lf 954848890023739420) (lf 1302667) (lf 1302667)) (node (lf 1499315) (lf 138001058463756) (lf 1499315) (lf 1499315)) (node (lf 136354006204616) (lf 7969714092754625363980) (lf 136354006204616) (lf 136354006204616)) (node (lf 3490125) (lf 936856481612562500) (lf 3490125) (lf 3490125))) (node (node (lf 1252030384766599174) (lf 16643981352) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12416589985) (lf 138001058660388) (lf 12416589985) (lf 12416589985)) (node (lf 57731139051561) (lf 936830091722801172) (lf 57731139051561) (lf 57731139051561)) (lf 196619)) (node (node (lf 1297054836503805968) (lf 918834386655871030) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 57730333745223) (lf 6272523563778688778248) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798647) (lf 7969876230037792391194) (lf 7986798647) (lf 7986798647)) (lf 14362402922))) (node (node (node (lf 40134926016521) (lf 900805692213231644) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390292621) (lf 15302574180) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 909801896486158344) (lf 14295916691) (lf 14295916691)) (node (lf 3178789) (lf 7969786166841337839658) (lf 3178789) (lf 3178789))) (node (node (lf 3288473609) (lf 117659287257128) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 1130507970007253012) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973352481) (lf 855760901994168332) (lf 5973352481) (lf 5973352481)) (lf 3506533)) (node (node (lf 48929945329673) (lf 954857684640153644) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235326147) (lf 137999850209318) (lf 15235326147) (lf 15235326147)) (node (lf 1941733) (lf 720658410730946582) (lf 1941733) (lf 1941733)) (lf 112159514787880)) (node (node (lf 15235113123) (lf 109958276907066) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013001) (lf 666607518621007880) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905708208312) (lf 7674701306558673305632) (lf 136905708208312) (lf 136905708208312)) (lf 774704900767711256))))) (node (node (node (node (node (lf 286725) (lf 117658213384216) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 112157300195386) (lf 11611185315) (lf 11611185315)) (node (lf 118761216090248) (lf 675614715594063880) (lf 118761216090248) (lf 118761216090248)) (node (lf 2056429) (lf 882793494874718240) (lf 2056429) (lf 2056429))) (node (node (lf 79791760605869319544422404) (lf 1035913683047612444) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577765) (lf 1117018066275729508) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632900) (lf 7969903241739952013320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3309863) (lf 8781505956480817807402) (lf 3309863) (lf 3309863))) (node (node (lf 9731940489) (lf 1116987273641295912) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 1130534358286712852) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181492323) (lf 76972793839628) (lf 7181492323) (lf 7181492323)) (lf 3285391)) (node (node (lf 32437539397651) (lf 94565114003500) (lf 32437539397651) (lf 32437539397651)) (node (lf 46734143692867) (lf 1130511270018580522) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906480301) (lf 828755799991205910) (lf 15906480301) (lf 15906480301)) (lf 1138728))) (node (node (node (lf 1204359) (lf 136347495235608) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 112163608428616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 6493992579054663139336) (lf 44535388872717) (lf 44535388872717)) (node (lf 3318163) (lf 8781397866791225835556) (lf 3318163) (lf 3318163))) (node (node (lf 1663115) (lf 7527091322972686172188) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 138004682154094) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415255) (lf 7231790286609372577804) (lf 135804250415255) (lf 135804250415255)) (node (lf 3359031) (lf 972874283515314224) (lf 3359031) (lf 3359031))) (node (node (lf 10134659219) (lf 7114014760) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1130493676758532122) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 129757741858980) (lf 8781343814799604269076) (lf 129757741858980) (lf 129757741858980)) (lf 3391869)) (node (node (lf 18143888187405) (lf 8412670155297269645356) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 16845832262) (lf 125907840344261) (lf 125907840344261)) (node (lf 15839396016) (lf 7969903249436533407766) (lf 15839396016) (lf 15839396016)) (lf 12214919222))) (node (node (node (lf 2483134469) (lf 475160) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 8486529204579442917448) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 6494019600652427411464) (lf 130305886822541) (lf 130305886822541)) (node (lf 3211535) (lf 7969930278730879074340) (lf 3211535) (lf 3211535))) (node (node (lf 7527046280383705464964) (lf 8486403079600620503068) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 1130522262853320712) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426767385) (lf 7453178237092054122508) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227975) (lf 104460584534078) (lf 3227975) (lf 3227975))) (node (node (lf 117108525670547) (lf 14227767336) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576148527) (lf 138001058627616) (lf 34638576148527) (lf 34638576148527)) (node (lf 135255434215590) (lf 792714905257377812) (lf 135255434215590) (lf 135255434215590)) (lf 9060024344)) (node (node (lf 10805829787) (lf 1035927976698921014) (lf 10805829787) (lf 10805829787)) (node (lf 12027736542807803314182) (lf 138004682096710) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1728691) (lf 6493992588950267789338) (lf 1728691) (lf 1728691)) (lf 13691347020))) (node (node (node (lf 73735) (lf 1117009263874179096) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1026932872340865100) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 101164197412872) (lf 14027448525) (lf 14027448525)) (node (lf 3195163) (lf 882796791127900198) (lf 3195163) (lf 3195163))) (node (node (lf 1695879) (lf 126454307012636) (lf 1695879) (lf 1695879)) (node (lf 12416606373) (lf 1130517865075179532) (lf 12416606373) (lf 12416606373)) (node (lf 6241820749) (lf 828753600296828940) (lf 6241820749) (lf 6241820749)) (node (lf 3424597) (lf 972891874627551302) (lf 3424597) (lf 3424597))) (node (node (lf 963857191810515078) (lf 1117019159478976552) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12349472928) (lf 137999715991588) (lf 12349472928) (lf 12349472928)) (node (lf 61030076604459) (lf 7969930269934786052116) (lf 61030076604459) (lf 61030076604459)) (lf 136348502523928)) (node (node (lf 2617548835) (lf 14362787894) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 7674476113383164837896) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781943) (lf 6272631663363885400096) (lf 16577781943) (lf 16577781943)) (lf 15436177510)))) (node (node (node (node (lf 286731) (lf 1116978477548142616) (lf 286731) (lf 286731)) (node (lf 15369347237) (lf 1035944469373550650) (lf 15369347237) (lf 15369347237)) (node (lf 1486229663507824650) (lf 5903651732698609958920) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 974959) (lf 7674755349754201849888) (lf 974959) (lf 974959))) (node (node (lf 900799099506311300) (lf 774704901707366428) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907620) (lf 15435907174) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530437) (lf 972852293282758664) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195179) (lf 972870984980430890) (lf 3195179) (lf 3195179))) (node (node (lf 10805715081) (lf 954863182198259752) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 1130494776001740822) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007363) (lf 7674521155976508391444) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 1270046982567772170) (lf 109962706092076) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 55531042054213) (lf 138000118644778) (lf 55531042054213) (lf 55531042054213)) (node (lf 1648378493627318318) (lf 882806692101259286) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 136348770959400))) (node (node (node (lf 1335435) (lf 954857684640038936) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 963886881912291400) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301387) (lf 7969732104954111623176) (lf 121510062301387) (lf 121510062301387)) (node (lf 3211529) (lf 7969759141945038684196) (lf 3211529) (lf 3211529))) (node (node (lf 42334217674757) (lf 900805692213379100) (lf 42334217674757) (lf 42334217674757)) (node (lf 11879702695) (lf 1130488177992351752) (lf 11879702695) (lf 11879702695)) (node (lf 1108004270019068054) (lf 7969660049559096819724) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3359035) (lf 107764488405060) (lf 3359035) (lf 3359035))) (node (node (lf 10403111059) (lf 117661166534696) (lf 10403111059) (lf 10403111059)) (node (lf 2039993) (lf 138001058578458) (lf 2039993) (lf 2039993)) (node (lf 1892455) (lf 828750302298767380) (lf 1892455) (lf 1892455)) (lf 3506557)) (node (node (lf 88521223397517) (lf 14362705964) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571875973) (lf 138004682702958) (lf 125907571875973) (lf 125907571875973)) (node (lf 811091) (lf 972859989864153110) (lf 811091) (lf 811091)) (lf 100064887128118))) (node (node (node (lf 9463472261) (lf 954873077803057176) (lf 9463472261) (lf 9463472261)) (node (lf 10920940892388331929636) (lf 1117002666804592712) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8707854109071898132620) (lf 7969759126551875895304) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3326223) (lf 765703203097755686) (lf 3326223) (lf 3326223))) (node (node (lf 385035) (lf 8412634117704157593628) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 1130485979237498892) (lf 11879702701) (lf 11879702701)) (node (lf 136903762043081) (lf 6125039685380314759180) (lf 136903762043081) (lf 136903762043081)) (node (lf 3457353) (lf 972881980096708670) (lf 3457353) (lf 3457353))) (node (node (lf 14295474325) (lf 1117009263874179112) (lf 14295474325) (lf 14295474325)) (node (lf 1432179320012849198) (lf 1130514567882424352) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 57731273498697) (lf 7969849205141493235732) (lf 57731273498697) (lf 57731273498697)) (lf 100064886702104)) (node (node (lf 12819095707) (lf 8412616117599299239990) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 138002668781648) (lf 44535120453701) (lf 44535120453701)) (node (lf 958549) (lf 828755800259641370) (lf 958549) (lf 958549)) (lf 1026937272601968724))) (node (node (node (lf 1122439) (lf 868376) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 14363033684) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 855758702970912776) (lf 14027432081) (lf 14027432081)) (node (lf 3326235) (lf 936839987327451174) (lf 3326235) (lf 3326235))) (node (node (lf 7600842271574581133446) (lf 1035913683316555804) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12349489316) (lf 1130488178797658132) (lf 12349489316) (lf 12349489316)) (node (lf 14832803997) (lf 765688909446594572) (lf 14832803997) (lf 14832803997)) (node (lf 3408225) (lf 972891875701358672) (lf 3408225) (lf 3408225))) (node (node (lf 13745439023113) (lf 7527091331768779194412) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 138001058676774) (lf 5033746499) (lf 5033746499)) (node (lf 1941613) (lf 7674539171474529533974) (lf 1941613) (lf 1941613)) (lf 954848891969896476)) (node (node (lf 11476967587) (lf 12214681654) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 5903624711100845686792) (lf 48933703852041) (lf 48933703852041)) (node (lf 13872496543863466164312) (lf 792721500045443104) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 16644104312)))) (node (node (node (node (lf 548899) (lf 109955994943512) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 15301640250) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 6125039683181291503624) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3162371) (lf 972865487422292000) (lf 3162371) (lf 3162371))) (node (node (lf 1138699) (lf 963864888726618140) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1117018059967381604) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 5682263784414951669772) (lf 119311307415701) (lf 119311307415701)) (node (lf 3391789) (lf 7674728336952530599984) (lf 3391789) (lf 3391789))) (node (node (lf 14027071633) (lf 100062672109608) (lf 14027071633) (lf 14027071633)) (node (lf 105015642742935) (lf 1130507970141470742) (lf 105015642742935) (lf 105015642742935)) (node (lf 57731139018789) (lf 6125012668180596998164) (lf 57731139018789) (lf 57731139018789)) (lf 3424633)) (node (node (lf 85772310036618) (lf 7822338316140471222316) (lf 85772310036618) (lf 85772310036618)) (node (lf 97926681079912863791333380) (lf 1130511270421233712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960209) (lf 101165136936982) (lf 16040960209) (lf 16040960209)) (lf 11543085063))) (node (node (node (lf 1597603) (lf 900819985864507416) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 954873079279550536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871749) (lf 6494001586253917896712) (lf 130305886871749) (lf 130305886871749)) (node (lf 3326217) (lf 7969786163542802956324) (lf 3326217) (lf 3326217))) (node (node (lf 81000834017446539126980612) (lf 10469457948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 1130496974085505032) (lf 12819226795) (lf 12819226795)) (node (lf 5973385289) (lf 7969669056758351577100) (lf 5973385289) (lf 5973385289)) (node (lf 3211583) (lf 130854232637510) (lf 3211583) (lf 3211583))) (node (node (lf 14161240211) (lf 1117002666804314152) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051498) (lf 1130514567479771162) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 56631493189671) (lf 7453205263087864905748) (lf 56631493189671) (lf 56631493189671)) (lf 3408255)) (node (node (lf 121506840682645) (lf 136350985551916) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182341) (lf 1130517868430622782) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023651) (lf 7010483408616565243930) (lf 2023651) (lf 2023651)) (lf 125351036928011))) (node (node (node (lf 10000375941) (lf 109958276907032) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 954875278302806092) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 792708305905909768) (lf 16040730831) (lf 16040730831)) (node (lf 3162391) (lf 855785095410728998) (lf 3162391) (lf 3162391))) (node (node (lf 1302673) (lf 116558702215196) (lf 1302673) (lf 1302673)) (node (lf 11879686289) (lf 1130494775330652172) (lf 11879686289) (lf 11879686289)) (node (lf 136354006221012) (lf 720652910891106316) (lf 136354006221012) (lf 136354006221012)) (node (lf 3342667) (lf 107759119417412) (lf 3342667) (lf 3342667))) (node (node (lf 10256632912558071889926) (lf 15301640232) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819308721) (lf 1130494776941264932) (lf 12819308721) (lf 12819308721)) (node (lf 57731273269289) (lf 7674728321559367811092) (lf 57731273269289) (lf 57731273269289)) (lf 116557292929048)) (node (node (lf 2214830105) (lf 7822338321638029361206) (lf 2214830105) (lf 2214830105)) (node (lf 48933703852103) (lf 5460866824533992112136) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121147447) (lf 765696606027989018) (lf 8121147447) (lf 8121147447)) (lf 1753227))) (node (node (node (lf 40133852209157) (lf 774704900767809564) (lf 40133852209157) (lf 40133852209157)) (node (lf 90673421238057828838834188) (lf 125358553464916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5704933395) (lf 7969876220142187741192) (lf 5704933395) (lf 5704933395)) (node (lf 3211553) (lf 936839988938145830) (lf 3211553) (lf 3211553))) (node (node (lf 3288473613) (lf 900814488306286632) (lf 3288473613) (lf 3288473613)) (node (lf 12349374612) (lf 1130496974890811412) (lf 12349374612) (lf 12349374612)) (node (lf 729169) (lf 101164465569804) (lf 729169) (lf 729169)) (lf 3391845)) (node (node (lf 48929945346057) (lf 8486322023603420708908) (lf 48929945346057) (lf 48929945346057)) (node (lf 6644392003) (lf 1130514568285077542) (lf 6644392003) (lf 6644392003)) (node (lf 7315693645) (lf 720658408449245206) (lf 7315693645) (lf 7315693645)) (lf 85771235967004)) (node (node (lf 12013854883) (lf 954873077803057210) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013061) (lf 666607516339306504) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905775325369) (lf 972878685319921696) (lf 136905775325369) (lf 136905775325369)) (lf 1117019160485757030)))) (node (node (node (node (lf 1204357) (lf 327704) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 1035953265466703930) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 720650711867850760) (lf 1679437) (lf 1679437)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907))) (node (node (lf 614411) (lf 774704904928591900) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 137999447662624) (lf 7449485359) (lf 7449485359)) (node (lf 972894631594852500) (lf 6272559594774731063308) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211569) (lf 972874282441424944) (lf 3211569) (lf 3211569))) (node (node (lf 1812111379) (lf 14361772072) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1130517865746268182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678076773038304034852) (lf 693635711173345300) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3539321)) (node (node (lf 18143888236557) (lf 918828889097732140) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 1130522265537675312) (lf 117111747289283) (lf 117111747289283)) (node (lf 15973843152) (lf 7969876227838769135638) (lf 15973843152) (lf 15973843152)) (lf 918834384642424843))) (node (node (node (lf 1409359877) (lf 109955995090968) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 125357748158536) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 7674593206973476683784) (lf 114912724033677) (lf 114912724033677)) (node (lf 3260685) (lf 7674728330355460833316) (lf 3260685) (lf 3260685))) (node (node (lf 112710479093893) (lf 1116978477548388380) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 1130511267736879112) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 6272586616372495335436) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178821) (lf 118759604682840) (lf 3178821) (lf 3178821))) (node (node (lf 10182728842672787832836) (lf 1035940071326973992) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094124077) (lf 1130493677161185312) (lf 4094124077) (lf 4094124077)) (node (lf 135805726941351) (lf 8781370836397368541204) (lf 135805726941351) (lf 135805726941351)) (lf 85770966892555)) (node (node (lf 990879889489084564) (lf 1035922479409578028) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670170696942895236) (lf 1130534361507938372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056403) (lf 7674566195271317061658) (lf 2056403) (lf 2056403)) (lf 13422878792))) (node (node (node (lf 13221666949) (lf 117661971939352) (lf 13221666949) (lf 13221666949)) (node (lf 783720904639398026) (lf 125358016593996) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448841) (lf 101164197134344) (lf 5436448841) (lf 5436448841)) (node (lf 3293463) (lf 936849888703545382) (lf 3293463) (lf 3293463))) (node (node (lf 1433739) (lf 9150539909450900865052) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 1130507969470382092) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 720652913172807692) (lf 1810525) (lf 1810525)) (node (lf 3178833) (lf 972885278631592004) (lf 3178833) (lf 3178833))) (node (node (lf 100615985488019) (lf 1035953265466703912) (lf 100615985488019) (lf 100615985488019)) (node (lf 104465954111648) (lf 1130507971080994852) (lf 104465954111648) (lf 104465954111648)) (node (lf 66527500509225) (lf 972858889278636052) (lf 66527500509225) (lf 66527500509225)) (lf 1138712)) (node (node (lf 10805829789) (lf 963886880704331830) (lf 10805829789) (lf 10805829789)) (node (lf 48933166964745) (lf 828739306377019400) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130791) (lf 936833390257684506) (lf 16712130791) (lf 16712130791)) (lf 136353804247160))) (node (node (node (lf 40134926082057) (lf 918820090991149084) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577771) (lf 15436791910) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134467) (lf 936823494653034504) (lf 14430134467) (lf 14430134467)) (node (lf 3162407) (lf 792726999885283370) (lf 3162407) (lf 3162407))) (node (node (lf 5435957257) (lf 11543085096) (lf 5435957257) (lf 5435957257)) (node (lf 65424633159703) (lf 1130511268542185492) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585317652275527712) (lf 882782497476739084) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3457383)) (node (node (lf 48930482233353) (lf 117659287371820) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161633475) (lf 1130534359494672422) (lf 14161633475) (lf 14161633475)) (node (lf 1941709) (lf 6272631657866327261206) (lf 1941709) (lf 1941709)) (lf 116557561364520)) (node (node (lf 8338730055520019054755) (lf 1117002666804314170) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118761216090308) (lf 5903633718300100444168) (lf 118761216090308) (lf 118761216090308)) (node (lf 16711876792) (lf 7969849211738563002400) (lf 16711876792) (lf 16711876792)) (lf 85765799510040))))))
set_option maxRecDepth 524288 in
private def p33404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c7d980d701d6072c06380c3083a107c0cd800b03a22eba005c0331f6a008430382bb1ec60a3c039809d054a3f4c0058fd5165a2e6c090856708223f040c54fd78e0e19aa7eac24704d23f2c0458ac280172d6c5938b3f16c60484080800a9f670aec039835506123ecc0458b5d1726091c55d4fd38c0e0aec7b1828f1fa20d54184831716293f4601b80eb03a210745898b0d163a09a47e5c56713692ebe5d78b108f2f185c2e087971f8f0c241774fb382120d9a7c8c9050b16240a3cbc0331f6a00dc0108607057602847b1828f1ef20d5406380c301d607440e5841f033610747c88b1316222c2c586829f013a040413487971f093e460348baf1f223e7e152809d17362d8c5a7826902023e127c8c56712b52ebe5a18b8116562e2c080829f0136048400546178c0e2ebc7e380a10c2e02f415d8f9f051e3d8e0fa82649ec314bc1e540bd8c2e2da47e380bd16fe3d8411e8f629ec33d847cf8ba29ec72b2c0278f1c9ec3185c5bf8fc701422ebc133860705820a3c15b826500663ed459e809b0d4604047c846a385361a360358f848c2f3f1c05e8baf04ce0a04142805917222e8c04e82990c2e038c0e881cb16462d5403481011ec62dfc7c2824101162b2a30bcfc7175e0a145d1828117220a6404e82671f66185c15d8355062e2c8c7b08069159603f47c246179f8e2ebc1428ba31ec22b2c07e828117222dfc0f5806b1f661a8c0cd8fbd167a016405e80a1018a0a6404e8267058a3e1c34e8bd10c3210fc21986170d1a2efc5e6825900860db40c380189f4f3e9c33f4fb39f8e2ebc1428ba300b202f47b18b7f04823f2a7b1c073057607b47b182309f5f06bc7de46a38d463e427b0cfc700b201bc7e846a38d4603947b08fd315953d867e38baf05022e4435182bb16fe03941428ba305323ecc7e38baf050a2e8c1208281172207ac14c82f91f5e3d827e9cfc700b23f4605e808a9f9f0b1479782229f9b1c8433f46a383aa3f1c5d7828517460a045c88059017a0d9c3518fcb9e3a2b2a7e4c7230ccd3f1e5d78f9f1f8b181c7e1c291052a029415b8fa0817b2ebc30380d301b20b4c05e8291052a3e860f78264817b2ebc1698ba31ef2036c0698267017a0434084810708322f441b38acb179a0c24033809f16fe0a6c1208f868dab1c8436146238cce187639186468017062c333866b0c3a188c32386d501a2002c2074baf9f422eba7e0c66b0e0e1b527dbc1211f6d3efe0ee80d11f1219d27dec0a303293e067c0819f01422baa7ddc5c10b6a01c403983231ef93ee630c862d01011a8e03381010532027435181d1039e2c8c59e812101a23ede323861d0cce062a351c29906aa0c2c1848b2316fe05cc3514fb5839e3d927d9c6a302f205cc5838b231f63049c0b246a3848204040ee867b0c461a8c1654faf80d6088c33f86190c5a03f47d78173000a02027d7c06b02e609040ab82231f5b197438386849f57055c0408fa98cae3e9e390862c9f430ca47d08f93172218247bc8f7d06b20d5c5aa8ba3020209a41358b6915d60bb4050805901862c1c045819b037e2b2c0e78f6502f200fc08d8fa583ba04fc33b8fa38e46194a7d0cfa1175e0ca47be835511fe036415d82b116fe2e8c120823b15962da4029808a9f4316fc2da81d1096626ba7cfc357175d3e4e0528f929f3b10cc20c4f9b8c4e1a1a7ccc04f01153e5e18581649f2b1a1c06886270c993e4e15b82609f232d541ac8bae9f1f0fec7b84f8b81463e2a7c6c1eb04453d867b08b229f1704bc0cc4f898e4219127c3c1051f0b0b1434e8f838c3219140684f81833606740cf8b0715d63dfe02b80c29efb038c07283549ef73dcc5b44f7981ae3dde06c83549eeb01cc15d8f7383da08c27b8c06f01213dbe19785fa9edb01cc15d81ed04653dae08883669df7174c30a8efb0bdd3da602a8f129ecf043c0454f658146066277fc5d31dfd3d8e1848bae9ec30c2c5d746ad874a13b424d462b8c561ab27afc1f703f2172205dc4f101753d7626885f89eb717542a985ee9e933d24357432d8bc60cb42fd4f5985ba0bc27abc5e3065a17f27aac1f100713d4e0f7805904293d4623c84ef1e9f053c24e46a78e6a1a9a2f9c5cb0be53d362788f4b8afe1832373c7190dcd3d2639a87129e8f0b6416880ee8177078405d81c09e8b16f47854f43856a097a7a0c4ed0b060ec42244f3f8a4a182c24d4f3d803e00d41dd4f3b9a0609c474c4f39856e097a79bc06f1e6b04440454f3383c6072c1b04f319e62322c1ec8c809e630fb464683dd18fd3cbe33f87210d393cb606d80eb03c50fb61f683d719053cae3648f298e0e1972793c0e101ce00e237cc6050df21c6439541f183e207cc2e44f2580de045c1fe808c9e2b16dc2e184ac8003002400083d9078a3c542314f23821e3c860e481e29e3f043c78ec06f01153c6e087806f07f6023278cc12702a53c5e0378111011d3c5636187210dbd12c625885b909551056053837908293c4e037811307f2023220ac42d08aa1052788c213041600e2787c5d7098a17ca786c5bf1e1713c43064f098e6a1c92783c5cb0be2146c782c7150def1ca437b4f0384ea3c0630286990e161cb277fc5f11dfb185477dc7130e671cd43994ef98b8616e42a38541057a08c277bc5cb0bae17ca77ac47b08fa00e2779c1f5056a08e22f7c5cb0bdd) (ReplayFast.packedGroup 6 0xd5c0e7902f06a941765988aef06b22c940b6817916122abc029905ca12704ec84d8b3106b23de48498b2502e63f54557509b8252417c0cb8f65212a06b40a580d71692022c0b98abca11b17048468ba4a13305b40b78b491e3e2af238bc7190e2d425e32680d0a05f0afc817509596623e2c58b5093a12607447c5830b02ca049c57750939612417c5765091962a423e7c58b2e8dcb1ca4372508d85e2417c597508b82223f52844c41d1769421e1328b84a10b184c59e508380d63e341119001165542061ab8b2ea0fb028c83e507f839e0d5283ec26304c200cc0748f64a0f7071c7d750798a9a3c1a83bcfc106cd3e2e0e68f8aa0e7028c8395075814600f401f8adf15fa41ce09481b3032d3fbe16d834906713f060848fc09f2305cc0b78af11f5e2b32329c6530e4618ba310c2c10b7a16d47f78617001618842a18f90a0e3417c178506f9656159c59b462185823fbc005862116de090c5d64f6b821e3daa7f7c62105823fbc47f8b6f047609045ae8abb00a641827f7c2bf1fde18847dd8f9320de1654119845700663ed47e98355062e2c540348b8317560a6408282c8a0df0b041b388ff05823f742c8810f01de00748304fef8c420b047f7506d88ae03ba835c29905362daa833c0691fe60572351c069156e2e3c5c4817307c20222310c2c10d46024447f906720da18841849039156a091c1768b56a073014483046218d460b0404888ff20ce41b415f906b1f263f4c7be9039161e2dac310806905320b2281cc2c1046200840f6906120722b241238b66a0db0afc83583590c1206fc836807306123de41aa823101ba00840618af3113141b630481bf161e2d045948af502da06743fe506b83a241a61858354a0cf0b0404882bf039e416a832c24716ad418e0839012a0bf04a47da5039849209341768ab29eff035c06e8f7e95e72bcc81c8acd033a2b4281cc1a7033e2bba579caf1164a068c56946a3a0be0d647c982c120c2007c028805320723ed47cb810110662bcc7e9823b0d452bce579816d1619418603786070116044c2d3505fa0be41847cbc07103a23e5a830cf9320be3ed47e9835920621a8c120904515622ab4419816d05da2aaa82fc5c10b7e417c0e881cf02720bb482288fea0bf410c15f905aa0bb01bc1858f790115416e1948354a0b301ac82bc64b01a1410e160902e95ab410c56a8ad8a0ab01ac14f861981a2191430c90538d3a0b2a828c0a5056e098413386a2a09f1064819841f007a02d2826c7110d05412e5888af7156e41260b78156a08f03f407b8aa8a08b08ec1208ab2a08709c41358b58a073182400f804f00a601447da8fc515a6070459f8af1164a068c138823b10ed40de7cc8ad2a05b19e47fcc7110c612dee03582412059024630b800b012201c40e8830b06b20d5406f80ed056e2dac0b28f8b16522d043048035024e107457a81bf16ee06742b388e88123002c5bd862101212dee04b809b013a2ca45b581cf1ff1188607880fd156a01bc81c409180162c3c0348617053e034432486210cb61b1c048835916810246034903702e605b40ba8ab515ea2dec037805101220fec5ba8b7316fa0dac29883caa06f40dc820c06902b140fe083808aa07b05cc0ee503b80d203447f3815ca07303f407b8ab51f322b5a81bc11b024240da357c7350d5d40de7da8b28a06b03ac1aa5033814e10645718433178540c608080fd156140be30385a095ab09a456a502d807e0202815c5c10b6a072c1ac832306a940a65bb85391781409e391863aa04b0be47c650239652408629c8b349e1316cc3028f090e19407e086901d80b2030a80dc7230d1d3f967f28682a03301ac7ff5017833e034405a90158c8a1c8431c50138142013c06150118c12403e027805103853e7622a8f9c8c531b3406886290c9d189e33f86870c32189c31686cb1fb5403632480d0a017034432286490c32188431686c71fb73f6c042500981a20f1c32490078e221b1a802c6870dda1b2a801c06b00da2dd2800c1e504c93ffe0f582249f3b02847ce4ffd86de0f2a7fdc539078d3fe67b282b71fef00cc1324ff19f5e2d127ecc56706de104a7cfc09d04d603dc7ec400b80163f147c986171f3e3fc45c14ff3823604847da8b2a9fe3185c0058f9f06ce3fc430b800b1f3e0aec0e58355062e3fcc56e4ff5810200140ab4ff3962a01a407b826b054a0274164469f81660b1431d87230d3d3fc630b800b1f3e2e4a7eac05101153f460538fcb88aa03ba7cfcfc51f260aec039860906120d647bc83550462037407581cf004200dc0f681c1083a3f447cf8b45165a2b6c5ad8b81033e09bc44c4f9f9fe23e7c7e5826904d62b527cfc06916c63f547cf4ff18c12070456c8b5916562d0c138819f11313f460e880dd1f263f445884fef83960d9a7f6cfe701a13f8e7f180d09fd71c4432d4fe980e6022a7f3c65b1fcb1c443244fe38c963ca40ab4fdd9fba2aea005c2bb001607b40398fe184663f7e2de85b50a813f761268bac8593034432682c90d4b189c3524fdb80120f1a7ecc29f1f0a01a40368b1a9fa7026c04e8b2a9f8f041407e8ac49f8302840da8f7e9f671c8432b400b80160aec03985c11f8e08c27c4c069008203ec0b98f63810203445d7cf890c591e5e15d8073061208c2005c607057602847b1828f0c2e008401980371f6a)) (q (ReplayFast.packedGroup 6 0x43dc87dc5670b362d5287cd0ed0d8e1c4432482f9038e073c0338f7321f22d7c59f809d054603ec06850f9a1863dcc5ac50eda1da43da7b0c0eb01d2038c06e8bb5083a2ecc01b83691ec208e287bd0c305f23f6c0e381cf01d603a407180dd00ce08c40198037032e10740cd8b4f176a2e2c07d8173013a0a8c7df50eda1860be47ed81851096071c0e7809f21da159c5c28b4305563dcc5ac8f8921eb092c5c74f7381d2038c7b950ed85f203a4071806721da43d487b852f1ffa3dcc5b04f7b85f203a40718f7aa1ef03ac07480e3047216540f68b68a1eb027c8618fdb038e073c07580e921ee165404f90c300ce14bc7fe8bb3169a43d45c450f797762d545c890f585463e22876c0e901c6019c118823703da14bc7fe8b6104962f125b3c247049a2d9a85ec3d5078d3f6e7c581cf162e033c58790c316220a8c0e38b0b01f6019c04e80d10c921c4436386450e4218b485e8fdb213143ae29782329fb703ac07480670b2a14bc58d8b2107c23f6a85ecf8b217a2c4c1268b20a17b3e2c0e78b17038e2c2c3098b230b36400627d8b1e819f071c0e78f8b01d603a403380cf217a2c2c58b80fb054e43ac87680d10c921c443419001047a2c3485f8b1103d608ac29785952131400607480dd1f1a088c8008b10a1d7073c0e38364a17b071c03a90eb217a438607d9031168942f687580cf038e03a403390f5048208f45a290d921c21c1c32e867b217943d606781c71f16019c87a82a71f5640e40b98af120e62b4c04c8f9501d203747c682231feb40045a14fab80ce3fd437686870446004c0038faa9feb019c31a865f1fe93f967f28228a1d743ac0678f8b039e17042da8217064e244287ac0cf039e071c0339075169203ec0b980810c5a1c8432b815aa1d7071c11e824521de43ac5b390bf171d43ce3098b90a1e32d0c85f8b3ea1df03ec5a950eb819e071c03390e10e0e197433d8b53217b0374033817302ae077408d90ea819f073c85e82fd019e43961228bb8a17b071c0e783651f16073c58b82a7038e2c2c07d8185109603ac07480dd00ce43b406886450e4218e48728acf007a42f481c8aed0252065c0cd80b50166107c133841920fa2c7458884230ace2c7c2cd8b22a17b3e2c8728acf007a073c58b82a7038e2c2c07d806701d243b406886470e46186c32287210cea18b431c818510960374040821b21de42f40cb50ef9f16071c58580eb01ba00d408d8129083a00645768b1d081a069c05a50e59f16073c58b82a7038e2c2c07d806701d243b406886450e4219d4316907315da00fc0bc8081047a2c3487290a4a1db027404c8b1121d3433456740cf838e073c07480dd00ce0bf483a8b4901f605cc040862d0c5e1c8439186450cae18ec87480cf05360a845ca8b8520fa4334132826715be00cc05990eb8336065a874c1cf038e2d240b9806721d22bf408e8158a1d3073c0e38b4901f6019c8398adf01320342873cb9505fa2c4a872c19b038e3e2c0ee8b0aa1c7077459f50e18542027482b50df856241fa86ec121013a0ccc17e8189216a19a67f586688c3b0064068861d0c35436e09382f08d271bb434950d996b62e047d0c0a51f41435e1598594a1ab435459e50bf83de42fa86ac3331721434e20e8b9aa1a3049c7cb50cf8d761b32866c0a104fa098280ad01501a1432e32380d08c470ccc068862303114326159859e8ca700fc03380fb033a020c329813ea0f703ec0798b4120f62b5a863c11f023a2ca47c58b0ea18b2e041998b94a187029484f50c18336067c8528adca17f029413d8262a07305bc81c50bd8336077285dd02d03b91e5e0f68796a173019c07990b895f705bc57d50b98166020c85bcff90c7942d60908156a1670ccc12c50ad822a42b2858c0730f7142b60e38f65004e00cc7c580a30b8216d41ad90ad064d42be04e8258a15b0abc0778fdf04653df62e58f7c9fbf16447ef50a98c0e0a5414982ad04c9212e19c832910951ac639486b0a143019c07d81dd02ae41c67f586789f231c1c3484195814606543048f65025207140548f8b1f21212e4258f8b067217042da907106413e467c88aed207305e4585484b8672256c8548b2d109640e45578241165e2ca41848364a07342a4850903915dd212e8508aef10962abc855c06f00a23d9a854d0a115de42a4845c06f211542a64258aaea14f1b8c321c6bb0c85212e4258b3a8c831a4c376864090974284577895b0496212c59750a58142042c142901ca1470d6c59650a18276427419c509f83ea0ad4132509d8b820ca417846258dda189284cc6131645424e1578230a11b17c44f7c6050e2a1ca4393468b8e161a2a19cc9ef14360d2419c4baf81a22ebc041505d803e013c817c1c5032d212e1768b268f77035c0718fd48f730abc7b94339a11a0ce43dc87bb205e424c425502f8672170417a902f212a2bf484c884aa05f170417a8339109640bc82e4339867227ba7bec5d30be10ce6846909d05da0ce484a8afd213221ba19cd09d0bb60d647be8357205e0ce2359c09116d90ce617682db12b6182482e81bf165a20341a08af30672016481f86b3155e1c6412086ab060142764ad85c105de0bd484e905f06ae2c9c5968249167542762e082f512b62cc45af80a30252065c7b2814b01c6035c0458abd2137092c5dc5099a13205bc0298abca05f) (ReplayFast.packedGroup 6 0x2c7a361c091161e0a8411480cf1612026c54e80e900ce1b0c58e85671436183c3098331066a2c5c8158b0b01f6034432387230cce1a3c369825b0822104c0d0c57b002a0dd41bb8f090342062a361c229019e2c2404d80eb01ba019c20c841d1636107c01a802306d20de429c8b1900860f541e386c30d8a1b1c39087230e221afc30d8649072a00640688483023e03ec0798aed16162b3c0da815295e309145904aef8a722c6a114c0e901ba07940f58265162102462e085b502aa02445778af1068a0bf41938b5d1f3e048417e82a701d603a406e806713860ccc87c8229044614bc0f2859504ca43ca7cfc2a7019e03a406e90830d0e19fc37687210c9a18d434e8613167a3e7c59680fd05953e7e06780670b362ce459d80ff07e20344001808496bb033c1228b3b048a08f412082fd054e026c5ae8b4521de43c4199834f0d721c1c82c4b5d847a090417e80e913860ccc86c835d170642fc5ae4af195de2bc487280cf15e22cc40488b4915de05542e085b5064e43ec7cf8ba4a223159c5c2501d85523fd603380fd0c313e7e0678b310136421c06b80e901ba019c0ef835d21ce03f414d8ff517763e141338261170a3e7c1348adf203a2d7a7fac29b01d603a42ca852f044a3cbe79782ca95e303a40aa809115de40ac5788ff505360a845a28b4305aa3e4a7fac0cf164a026c07580e901ba019c5a38357168a03f48888b550b2a14bc16586a10e221a0c1128fff1fe9444682a8b44a21f053c250470f8e521c3c2d950fba10e048403390fb21f2088a87dc0eb01d20374304860705360a841548b95170a2eec13290cd006e2b7c2cd841d176e113c5da8423121943e634386ed0cbe0572871c1eb06663f6e133825895e309145a94aef81222d04074815520562dc40678b29013603740338aef16d6098413382d516da03f414e82c895df03a40aa8091168240ac5b882a303be2bbc5b6835d16dd2bbe0678b290136035c06e806701fa0b24133826b04d22b5c80e8b568caf184c5b84091a1f6195c048835716dd024687d865703aa03ac07485bd0b6a2db41b380910cf3151c2ca465782e603ec06780671fb62bc432b86790cf61c4438386310cb6192c577808104820874596809b01a12bbe0b98067000a056232bcaf102e603ec03381dd03362bbc32b87210c5a1a748718081007600f4021910f09f643e2887c29b059543e606b80dd15b62e5c87c8b9ca1c709041228ba095df05cc87181d515e20d9c067806721822c9c0ac811d05da2bba871caf102e603ec06780e901ba019c11e910f0c5a18c439087110cae1a848608b2d05360b14133826904c22caa860c12102b12bc60b980fb019e019c1ab8b2f02422bc45ae910f1f6f18b4390865702b12bc60678b2f013603ec03390bf21822e0c7db8af09fb7033c8718fdb221b42045964fdba1c605cc07d80670136048485a90a10cae19740cd819f0e421c1c316864b221e3f6c1ab910ca21f019c11e80410101443656e90a516b9442e16a8364a2130ccc1a750ff9ff21a82843c0e901ba07940f59086a1f7033c0ea815503a543e621f80c4a1db10fc23950c7807a431a871c17301f6090414d8faaa18f067c059507b972242fc5b44fdb81d24364578c2a101a118ee2ca8ba2819f03ac07480dd038e033c7ed863b15e22d048768b6b20fa09941338033006e065c20e819b16ee027c0b990f720f60774850867b218e1c1c57a863f20e602cc56b4af1838e430c5789039813a026404f8b4315b22e2c7ce90e095e3430c0e381cf00ce2bc45c28b4301f6438c81c80d0a1c7430c5a182ab053a2e445c0859b21c313ec5c650399fb6071c8618b4302e643e2578cfdb038e073c7c580dd00ce438c870903902e62d1c5a490ff15e20a8c01e812901a2065c322819b0e4218e4059826f05da2cfa870d0e30c763f6c0e7806721c2001483a815705463fb2870d0e30c763f6c0e780eb01d2038c06e806721c2065c0198035023610740ab865d0e0e192c36480d1054608cc5da852f1ffa2eca871c1c700ea03ec81880f321f62d12870c1c700ea438c87081cf21c6441c03390f901a1441e15182991729438e0e381cf00ce438c87d90f901a20a8c1528b49177644162cd910389f62eda87cc63b1fb6019c87c8648a1ff2b4c8398af0a1f7061442581c701f603fc5a88ad31f3a43ec5a750e38336061442581c7039e019c30480a901e6071487f825304de034432287210cea438c880c2ed06c543fe079863b1fb6019c059863d21f31c4432d815aa1370a8c5d9463b9fb6033c0e381cf01d603a406e8067213641ec5b88b4102e643dc8768b6b20fa09941338033006e07bc0cb841d16ae066c5bb809f21f21c8c31d80b315ae43345b6829d048e3e1287cc67703b943b606790f71fb6071c5a08173039e2dc483d81851096019c04e82a301a2191432487210e2218b436390ed16ee159c5bf8b7d0102020c12683f116da166c5bc50f7807a00fc56b907315e943d6033804307d6020a876c0cf01d60374033841d16ea0da41bc83c507aa2dca84dcfdb038e073c03390ed0d861c8431690f9008243d45a480fb02e6426c04050f5a1f2010487686c30e4218b48618fdb038e019c87b8b4301f605cc87a8080a1fb0aac5c850f7a1da1b1c3888649030a212c0e3806700ea027415180d101f640c407f8b4516a2))) (q (q (ReplayFast.packedGroup 6 0x3f4c07480e300be015c5b38ae0954301e407480e30b7a16d40f68aa0869f01e48618335069e43ca550c54104650d3e19a8aa116960ccc067807921863f4c0338b1901a2192c38386b901d2038c2de85b50a820d3a5aec0cf00f2430c7e98067066a2c64068864b0e0e1ae432487110d8e03a40718b5c96cf019c068864b0e0e1ae432487110d8e0f541b58b5d878e14bc1a7c23705f20d3a5a5c0792186033c590c84b20de2cf258cc2a321f92a8619a80cf00f2430c7e980eb01d2038c06e8067083210742168aa117222e1c15587b901a12a8619a80cf00f2430c7e980e901c6019c15180d10f72184c5df47b98c921c443638369006e019c1ea90eb078d0d3617c8230866b09b407580e90b3616542978079019e430c7e980dd00ce0cd41a68b8f179e0a8c1ed80d1154219242318711083e1b1c20c83c706de2f2a1a6c33501d603a42ca852f019e01e4861806707c21ee41e48fd30d8e1b2438887070c92197406882a316862cac0e48b1102420d340ae47b983aa03ac03c90c3019e3f4c07485950a5e0cd41f0834504da166c07181d309f62e34151837504962d945d5830d0f712a8637086e30e221aec363864f078e03441b4836f054610745c5433584da033c19a908116610cd613680eb01d2166c2ca852f15422ee45e781cb03a20f6c5a9833516412a861368aa116322d241ae8ba4963309b41ab81cb168d2a861f0826d01d603a42cd85950a5e440c0e88aa1066b048419a4aa183aa09b406781d30cfb0d5c58a433580ce05cc33e426d80f2033c07580e900ce09b45968335172a072c0e8800b168a2c4c2ca8173024214bc5d08b9907c219f60ac8f2b07910cd61368335173118ee1a18f0888270ccc00a818e866b033c03c90c31fa609b45c082a300ce034432487110d8e03ac06e8ba107c20cd41e3836906de434a19ac0eb01d214bc298863a84db033c03c90c31fa603ac07480dd00ce09b42ca852f066a0a7420981c901a2192438886c70cfa10447fe8bcb07960da420e467d819e01e48618fd3053a019c06886470e46199c59a8b891636183e1998121031d104e19a829d01d603a413680790b2a14bc33e80cf21863f4c5a98b4d082309341bbc3e106eb019c805433584da01e407580e90b2a14bc33e80cf21863f4c033837516862d4c5a6829906690dd6136807901d603a42ca852f019e430c7e9806703962a745dc8bb3066b0f84198c629079109b633e80cf00f2430c7e9806700162a7458c8b4916622a845dd8b8503922c5c06881210c8e2bc439185670cce1a3c369818f031610442098335066213ac307801706ee0dd4136825a963301e400590c3153a184c067807921863f4c0338b9121aa0344322864b0e421c1c34e86b9069e3dec1238b0d84d20b12136c26d1e112bc606886490e221b1c7b082f920752bbe03c90c3170a033c7e980eb01ba019c02081e90032096c1b4856721112b3e0b990a08d4705cc85a467d83aa033c03c90c31fa6019c33e86a30c322a76883829d17091a8e0ea80790cfa033c8618fd300ce1a8c14c86188d4701e40e890c300ce01d45888ff302e63edc351467d80f2033c03a8b671fba3dcc186830903a5195e07480908c9b3f4c59581eb0d85081607e80ff168a166c5a8407981d603a403c80918b2a16f42da854680f302440e880790343068415482ab16e106865bf82a7177501e632680910392074406780e901ba019c03c8b7f167a2d545dd809b01a21914390867d03422e44132826103ca07bc1338b69047a010410241a1819e2cf404d806701a2191c391868f0cce035c19981eb04b2099c7c0818c80f3193404881d1034201e454e865701d22b3c120823d21b12b3e033809b01a21914390869d03a2184c07480dd170a2e541308267058d2a7604881d1019e184c59840798342033c04e807916522cb4120901c8343193406780eb01ba019c0d0884b16522a747e9906f01a210743249023166a0da41bc871116661b1c85e4a9d819e03a406e806704ca433485f81e515a22c9c04c823d20421b0a0d0c091039207440d086131691068632680670136034403c86450e4218e404881d10c26026c07480dd170a09848668267218e2b7a03cc64d00ce026c06886490e221a0c36386470e461b4c34786670c8a1c8431c80910392074407580dd0342106420e841f06d22a741bc845d1f3a2b3c577807915c6067c8274aef81362dcc56b8043033e02d203cc09b00ce14e47ff83c700f20f5480b8ae0959f019c5a08b4d169614e485e4a9d81ba03ac04881d10392019c04d80d10c8e1c8c333868f0da6068420e83690c921c443638a9d16822d445a683db1ff52a7604881d10c26440a0d0c09b0452184c5b8908715422ed42b38a1b04b610442098331066a183c0d0422984522d22326c0910392074406780e901f603f407980ff164a2d245aa8b4515a62d448668f9d168608a65a783330ace286a048c091019e03a406e806716122c3c04d82290c9a2c4413281ef161a08f454e8b2305522bbc36180fd01e643a45894a9d8122033c58480dd01d603a43268b1104ca2c3c0f78b0d047a08a404d80670b2a14bc54e86c3054e0a6c58b8b132056166c8008b0a8d873e54112464d81222c3c11480cf1612026c07580e900ce0a843618b230b2a14bc57882250d0e1bb432680d1153b03f407f8b130b36) (ReplayFast.packedGroup 6 0x2d52198c3c507920da41b7910320522f320c3c3db0136019c0c38b710d9a2eec0d0853906611b3604d806708b22ed41b786cd201614d45dc46cd8d8a1b1c39187110da6192420780d108460a84321cadf21362e120c3c09b00ce061c0d080d10c921c4436386470e46199c32287210c5a036c1ed809b00f2019c1e283c900120054041818f03160ccc0cd907b03ae14e40f18b40830f116407680e107b6026c033911d01a20a8c153818716d60dbc84d8261078a2b5c13386cd0846190c827511d80ce191c32487230e22199c363911b07892b8607680e1013600cc08d812704ca063c0c5833315c1446e04d801506de063c199818682b303447f38158a233034432286490e421c4431686c7010600241e251178c0e168a33cc5bd0b6a0a5c33c511586d20dbc8818bc8a2270c5c1aa508985624222881c0a7083943f67dd80eea1f7181c2cf50f9853e0aa45b650f180e60abc07750ef95ce426c5c650eb9722426c57550e98b7a16d487450c78136431a874c2b30cf143560338539047a1b0a83dc6490e221a0c5c880a5213e2dfc1a281a100f2019c83d82ad047a079c1328223005200cc17c82fd02ca2c8a869c2fd1f55433614e82a716d9061e5c5826d030d431e09090bd85fa40ea512c5391449426e15690cca1330974009818895e709ac579904ea11341641ad8b508d671acc5b7508386ae2e9a82cc0a720b13e0622a8f80a1030de40858452a0b3115408c8b15962a10725ddc617177541560338b7f178e2e8c5df824100860f54042504f807a02da7cfc0fb01fa3e7c5a7502386ba2ea2810c24120a92d2e05384591695407607e84109e5f0904797500b80ce0dbc805501780ce402e1ed83c69e5f3cbc7c6500181fa03cc56d40cf819e03427fdc7210dbe118a7f9c2410d853f6e30385a69f6f3d1c1ab8fba9f3f0d6c5cd460f814a0994014860e8cfb029c33e84188c1f181c052826104ca03bc0f7860e9f03029c5a5c419083a11bc58ac02b01dd2b4e13486209543042c2d3467d88de03ba307c10d05290cd605282b904ca00dc22c841c830f019c5c58bc9014a427c15c80ff030d09b622b85bd0b6a029484f82b90cf1061e13283db16ee07bc1538b6301a208f402080cf8c923fe40424079819e061c07e80f301fe01e45968ad116723e742cd8b4a840b2e642cd8bc280f308140e581c9030e03fc0798079218616d42df84b3066a2dcc13685bf0b6a12cc5dd8bb715be3e7433e434f8c262f3219ac5bf040a16d40e484b30396061c07f80fd00f2430c11483350b3643145094335976e09b61998a1284532e042cd8b8c840b061c07e80fb168a08141ab8b46840b061c07d80f315a603fc5a88f9d00f2430c5a1820504522d52102c18701f608120c3c0cf030e2cd40c380cf00f2430c7e9806704da07240e58b1501a2191c391866716362e243078bb284db01e4861834f066a061c58a8617054a09b41ab8b82869f0cd403c826d030e033c8618fd300ce03441a78aa09eff430c5c14aa18c8e1c8c34786671fa62a840c68b7306662eca550cb7317660ccc5504f7b96aa2eec7c0833304ce3d860c7801304b12dce8798b848c9f193c0684b618c262f1a58ad09b21862e22577cb191ef52a860cd8b4d033a067c5808ae3214a3dfc7b08b60869f0d5c0c38ba6866b061c136859b03a72d3427d8bc2830f033c03c90c31fa6019c19a8187167a2cac55082a501a1061e1a7818714362c5419a80cf0b7a16d40e986170b16150450c434f962a0d3c19a8079218616d42df81cb170a2eec57784b30cfb2ed42b38a80830f061c58a8335019e01e48618fd300ce19f406885b50b7e12cc0e98b730c2d19f658a834f04da033c03c90c31fa6191c39186670316048433e8b169ef72e141528bba962b0d3c19a80cf00f2430c7e9806703a22e145dd82a501a2191c39186d315de2bc67ec8bb495df033c03c90c31fa6019c1a7833517762e1415280d101d603a407180dd0f7310743dc83791761061e1a78335019e01e48618fd300ce16d42df818715de07240e58b1709662e145dd82a51502159c5784aef866a2bbc30b81d10b6a16fc2598b1516e716345404b1595de0744136807906ae033c8618fd300ce034432487110cb62d1c5e58b1495df066c1a7833504da033c03c90c31fa6019c5c28bbb16920a940ce819f01a22bf456f8647214a3dfc3918b5f04ce186c3478aee869f0cd4067807921863f4c0338b1901a2191c391866715420d3c0e48fd316ba063c090909896bb184c86a4aa1866a01e406780eb01d2038c06e8b4b083a1ee41bc8b32869f01e4861833521e62a841a780cf00f2430c7e98067066a2c6406886470e46199c1998189002a2d741f083db179d2bfe24b84dc95e7107c20c4aa1819e01e48618fd300ce0cd458c80d10c8e1c8c347866701ae03a407180dd03362a845798ae106662d9c0c78013023e096457f826700b6030a570cb43033a2bda550c19b069e033c03c90c31fa6019c19a8b1901a2191c391868f0cce035c06e8f7b06662a840c78b73002a004c570825904ce030c5ae83db15cd3dee0cd834f019e01e48618fd300ce0cd458c80d10c8a1c84316826d171a2d0c1ed819f15b242945ac804103ae020a7b9c16f02b13d860f48fda9797019c0b9815896e7067c5a18b3f03d209bc12c4ae180f2430c19a8b19019e)) (q (ReplayFast.packedGroup 6 0x2f21ccd06b05422db2114c3331241061e1cc8187055e430c03982c10136061403c80670c1208a4366835b06aa0be418b87b9040a185c55282a501a21924388865b0d46046482c80ef01421fac0e085670ee62d3c0cf8ae4954b01e45c68b43162204640b9812101de4284050819f15b11ee604d8067171218ec15280d10c921c4432d8fe48d47019c5a886a3163d1b361148399030e0abc8618073058201e455182050d9a1ee45b946cd976e2eec08c90590d9a03ba551c63b0c262eca31dcbc70acb115c5e142298732061c157807904520d541ab82f9062e2eac30b85650c7516362c680d08acb16d42df84b30ac918ee114818700f20abc1aa83170732430c04d8067163e2c4482c82a5163a03447ec858da246191a2b2c09b02422a042c6903a84530e640c382af2186026c03c80670aca08a431d47b986661ed430980ef02322f42114c2c100ce16542cd82290a5e2edc88a8bcf05460f8480445658732061c15790c3013601e403385650c772bbc06886470e461b4c31d8b85176e2eec82c8af08c77026c03380d10c8e1c8c369868f0cce0e640c382af00e62b741998a1b16ce063c0c686130c222efc00a8013024a048c5538bd1082a09641a783430aea15a4896840e8acb026c22c845717922edc5528b8d06de0a8c19980d11436191c2b285690c221c8c333868f0da6063c31d818c87330e647bf818700f20abc1aa8317154616d42df84b314263edc16a87eb04aa1e62366d11117690e661cc8aa3030e0abc861807300f22ecc5c484fb06662d343da911e87332a8c0c382af218601cc04d806707322bbc06886470e461b4c3668b8517763f645da80a70f711b365518187055e430c039818500f21b3408a80ef16ba1ed2366c6130d992d661998ba487332a8c22e8187055e01cc03c86090c0e0e6427d8b49022a03bc05080a715be113c5da87e788461f1a1ccc187055e2a8c2ca852f218601cc04d807900ce0e6408a80ef014e1ed43f3834b01a10e661ed845d0136019c03a84fb175a2d0c06883330fce1ed44fd8419083a0e642014aa395460d5c5ac8ba69fcb2c6c3518b4c96b32a8c0c38079055e0d5418b835b21863f945ac86169eff061c1ab8f7e96b30f6c04d80670b6a16fc5d284b3054a034432487110d8e2d627f2c5bf1546061c03c82af06aa0c5c2da84b306b6430c04d8067174a3f940688a1304ae2a027f2c4591546061c03c82af06aa0c5c1ad80670c921c4432d8fe5169e2c740b990c09fcb192438886c707b6019c1b783c49f770b540634ba589f62d0a551caa308ba43ea5acca810b160f2256ec61320f52a8e0c390c30136019c22c8add17662a8c5c48bc106660a8c50d80d10aca15a430886470e46199c34786d3031a063c209863b881e13ac0098125024618ec12c4add8136019c5ac80d115ba3eec1518ba49f77061c8618add17052d6656e845907b644745d24add88b2061c15790c300e6026c03385b50b7e2b740688591046e08cc18681ed09662d641518bb91f762d7a5accb8f16b23eee1258950975b2d241518b4295bb13ec1ed835d223a2d223f3c6490e221b1c32387230cce402c80b911b1769061e0c382b100f20d5c7dd8add175a1f9c5bc811920b2166c0778b770c2e02943f5856716d51f9e0c383570fce2e9a5d5c59b17551f9e5d68add030e0ac403c83571f7616f42da90e90c2e152c29c8bab0fce04640774bad975a061a7bdc5cb1dfd2b7656e9083030d2eb627d8b4786ae0d6c5a34add95ba061c30b835716de01e40c382b106aa0be41ab809b00ce0aa429c8ba9048a2eb256ec18706ae115c56e8baa97533f940684add830e0d5c5d3818706ae2dbc0c3845901c20ac41ab809b1ef60a848988ba906de2b7480551318a6a0b541308b8e95bb0d5c04d86c50e461b4c20784231706426c56e4f7b80f20ac41aa82f900ce034432487110d8e1a0c7bd9017002e08aa7bdc35b034b14d427d8b52830f061c0d28bb7023201e47bd859b225344a45d9512d89d63c22888c0a522221faa894cbbb16e216f42da85390a961f8c3f38a8f143203bc1568b85059e09544d94f7b830e06945db8b710136019c22a8457176a2ecc0d08bbb06de14e406886490e221b1c1e383e11771069689490e9177a026c033912921d206840d280d08a6f046489041a58342061c2de85b50a962d8430986470e461a3c333809b154e2f4483d8119066607ac50d818d031e096450c86111ef6047c092812304ce0d0c2ba85371e122c1c0d28fc115d544a60c39129034244b2897c61317a144b65de86130136019c06886470e461b4c3478667154e2f4483d8455069e44ae19981eb0826286c0c6818f04b2103c2b285690c2213ac09281230c7544a60c3809b00ce116422b8bc916f22f0c1b782a701a2192438886c7224e0f1c1f08bcea24f14d45e751258d8a448e39186d2a243029415680ee8663029c20c4187830e2ecc198818721d22d8288fc11501dd438e052826105af0b5c0774331830e2ecc0c3806706622d825dec61316fd0cc607680e1013611645e08b75054e034432286470e421c8c31c86670d1e1b4c198840f0012104c5c4909b04c22b8c13380b686630a9c06d80e10136107c2108423177a2b8c84d805b1712438c0634187830e43a40d083db0136019c06886490e221b1c1984b4196fe14d45ea46cd89f6) (q (ReplayFast.packedGroup 6 0x166c579834b16622edc0518fbd0332009c0948aa7030e425459880a300f206640948afd02de41d40338459176a2ecc1b78aa48697166c159818700f218241a58b4b0696166c0c387e70f720d2c87447e78c12181c05180a1014e2b4422787e7166d1ee603980791e8d0d2e2cd8af3030e01e42da85bf01c211643dc8add16722f247c58199013e2c7c259811b14260d2c5ae47b9830e039c070859b15e60acc03c80670f722cd404e82a31f1606640688b1b023604a43248b010e2205bc32d815715c60bf45ba4add830e1164070859b15e60acc03c85b50b7e2b743668b37013a0a8c7c58199163a12cc08d8a1316bb0d2481d4add95ba430c07380e10b362bcc159807900ce2d747c581990066046c09482330a5e402c10286c905461c1c5888af70cba3dca5aecadd2186061c06d80e10b362bcc59582a30d3a107c210842316662b4402d8fba95bb061c22c80e10b362bcc159807916ba2ddc3668b37054e027456e4b5d81c20acc03c8b5d033200cc1328b9305462e861538b6a97270dbc04f83db0b362bcc03380d10c921c4436383c496bb061c2cd8af316520a9c1028b578a6a2cea5a5cb39168f028c7de8199004e04a4553caa701dd2bce0c3807901f603cc07f8b5115ce3ebc59c4ae99ee62c12571c18700f2019c59a8f8b03322c6c019811b02522c040b7815705f2424a56ecf8b03322c7408d90bc954f042c08a81c4954b0f6c04183c510df1b5431646b3830e01e45988b8501461aca3dcc18700f22cd43598b888d9b061c03c8b3717161ace7fb81988d3b027c1ed80670acb03447fd8644840b019c04f86292015061e03c818701e203ec07e80ff040a15948008b45173a02845c9860f857e115c1ac90fc8acb08140c380fb168d08160c380fd040a2b7434e8079030e03fc102860f0d660abc82c856517762ed42b3895b030e1a741028565177603fc03c86b3055e183c82c8bb50ace01ec43746b38d3a061c07980ff040a183c2b28adf17762dc47ce8bb50ace43944ad46a396e22eec2de85b50a962ecc29c8a8e8acb159434ec18701fa081456e818701e6190c0c380f3040a184c875460fa25e2eda102c60f08ae166c0c380fd00f203fc10285651729183e0c380ff01e603f45ce8bb721de15961998921030e01ec42344118aca2de48938591143108a61358980840b2e745c082b90c1d061e0c382050452104430b800b0d6616f42da895b0b16152c4ac4411845208140c3807900ea0afc1aa8fdb08ae1044039830906ce3f743c3811701dd1046102841105321a7404d806716fa093430c469d840a104414c807904520afc1aa82f900ce3cba208c07904520afc1aa82f9040a2a9c0c380670822115c5a58ba1171e1a7418b8b8907c21a8a34ec205154e08a415f841108ae0242208c07906aa0be40338b8d014a427c7c9826516f2099c0f2824105363f3a114c205154e061c04d80670452430c54e80d10c8e1c8c333868f08221a743dc8bb315462a7404d833314361ed40c7818d222e004c08f819b04b2099c135826920661b342b38bc08f731a742088aa70136019c10281870452430c54e80d10c8e1c8c36986450e4218e43dc8bb717763f645da80a71f3a11545798ade8f731a74208809b00ce08140c3822921862a7406886470e461a3c33383330f6a063c0c68013023e066c12c826704d609a488b86130d9b2c1c5758b6900ba1b3234ec22921862e148798411954e026c0338205030e08a48618a9d01a2191c391868f0cce0af434e87b9176e115c2ca852f176610445dc47b9857a01cc0c3809b00f20ccc3da818f002609641358fdb08ae1654077852f021a2ba480e8ae28d3b0af48618b8d08ae16542978b8908222e3a33cc41f08e508a6114867916e908a604d80670452068406886490e221a0c32387230d1e199c32287210c5a08140c391170d3a1ee41998b711776090429c8ffe8f7316d42de854b030e026c50d87b5031e063450c8013023e066c2c58259160e4154133826b00be2bac366c10d01851a7611481a1040a026c033869d16e22e145dd8241014a14e436181e504c6099c7c2469d84522ef433cc2290136019c0d080d10c8a1c8434e86cd040909b61a48a18845309b41148187220e081404d806701a2191c39186670d1e19e45b883330f6a063c0c6801303360964133826b04d22b5c80f8b568cf31914390869d0d9908a61028aa716f208a45db426d840a2a9422b826d0cf21ee2552c205154e2de45c68bb7054e029415c826104ce2d72102caa7030e2e741028aa517272e4c5cc4ba1856e183a5c9c00b16da2e8c2de85b50c0e14e42a58a8f1432256411e8b9304a2159c12a8b9b13663e741484b9397020adc86c4aa5840a2a9c0c38b9d00f20afc22b859506aa16f42da854706122e4a102c18715ba061c5538ba7218608145c08aa507c22e825d3c187172a026c03390cd01a2191c39186671732061c5538b9d013609b45c090c5154a063c0c683df07aa046c08f819b173e2e5c57c805f092e054a5b3c33305fa270a114c24104511ace12086b296bb026c578c06704823e1256ecb950c262e8a553c45d030e3f6a552c09b00ce061c88380d10c921c4436386470e46199c12890c5031e00541e247b98136019c06886450e421a745b586cd84820b2a351cb8b16220dbc8338661219e0f1205ec1a121f2) (ReplayFast.packedGroup 6 0x1cc22c82bd0cfa3f6a20cc34b219a0684053818700f210645cc8b3516ea03f47c58199048204a45764419869606848668205014e01e420c8199006a10745538455225d106686687b9040b061c03c806708b20cd4881803506f23d945998b2d166a2ca4595804307aa03f412080850c5a1c8433f8b571ffd068620c8bc1040a06848618b4b014601e40cc812906962a747c5818710961a1458c841900ce027c06881871096430c3ed865d0ace2e2232ec6450e4218b40338b07007e05bc040824d17a906861a58205083206845aa80a300f206640948a9d1f1619745828b988cbb08140d0834b08322d5432e907d04ce027c0518079033204a408d8fbd03362a747c5806701a2191432487210e2218e4316865b0d8e2a9487b8b0f15ea02cc0b78ad701020a048324aa5813e2a92363c06716262be456e8b6c8cbb028c03c81990252046c7c58b430cb91066102834b0832430c5a58a9d16322d2c0518079033204a408d8f8b030e212c03386c7013e034432487110cb61f6c57185671ee62c1a571c0671ee62bda3edcae316451b1e0338b8b163a2c0c04e816f02b11a165cd8b810ace2e8a20cc20503420d2c3dc80a31f162a7403c8199023604a403387db01a21924388865b0d8e08141a581a10f723e2c3ed80a300f2066408d8a9d08321a1483e8aa584ce2bc23edc5bf0b6a12cc2de854b013e2f3481487da8d0b2e6c8738b13013e40ea20cc7b9153a019c34290f3154a2e6c04e81eb20523fca102c34b030e01e41028419160201cc7ed82bd166a028c7de819901de04a45ae4b018696081420c8b5501463e2c03c8fbd153a0664013812916f20ae4866806716022db45b590f7161e2bd404e816f01a22df4322824d1f712c061a5841916aa028c7c58079153a066409490cd17220904576cb1b15da2c025c8c34b17312de603c860701de169c5aec60916f11066102834b00f2182420c80a31f7a0664013812916ba3f6c15e80ef16f3045c08681c496bb081420c8f8b06962a740518079033204a4866809105721a145cd8b0596ee2c74581824115db0bf40b78faa953b01e407d80fd1fe24002342c36f013e43340518079033204a408d8f8b00ce034432286470c921c8439187110c5a186c32d86830c761a14363cb0f1ee62bd2342c0a300f20664094811b1f16019c0f58019007e2be4576824105fa3e3231dc0a300f206640948f8b17022bdc588868516d51066102834b030e2cb459b829d013e106415e85950a5e407459d44198696061c59681871652090404f829d1fe908161a5807900ce038407380ed08ae2bcc20c8f8b033200cc08d812904ca1a741028b9917822c6c580809f02de034432286490e421c44316865b16f6055c1a68b74840b0d2c07680e100f210640cc803304ca1a740948f8b08ae039c31d82330a5e081234ed107153a2e02102c205179e2e345ce809d203918ee07680e100f20d2c20c819900660994094811b1f16115c5798067219a2d7404e80d10c8a1c84316869d0c762e6c5bb8b1d0d0a2c0a34ecaf316f22c7c5828b9d0d0b05bc5bd463b86de0d2c866845715e6019c07680e100f210640cc803304ca3e2c08d812916ba027406886490e221b1c1ed83c48833061c22b8af301b603840338b2d166e2ce459a829d013e1a7420f842108462ccc568805b018e099c164434b830e212c03c80670696106459890951776028c0cc9075006a04a457e816f0c7602741528567176a10745d9845515e62edc1ed8bae8c77106435982ad170910661a580790c12181c31d8bbd21860abc5a38ba7169611740538419083a4204878465d80ce2c8c5c88b7f05fa2e4c32e87070d0a3e341228bd49687028c03c81990252046c7c581871096019c04f856716d62bdc588816f05fa055c32e87070c96034407d80f316863ebc56c4aa5814601e40cc812902363e2c0338b911726027432e87070c962a940684bbd8696068431d80790f722d1c15690f3013a184c05180790332046c7c58b2316fe0bf481d8aa581f603cc5524b478c122d1a5a5c187164118ee5a5863b01da039c1a590c3174e038403c819900663f825d5cb11159e2d0a5d3c187109601e459c8b3d20b241ba31dc187169603b4070884b00f22e9c31d8b35033200cc1328b890ace2f0482c8bc2974f0d2c5a580ed00f22e9c82c912e974f061c1a581a101da0384425807917563e2c0cc8033023604a41328ba701f603cc8798aa50ace2d3c7d78ae4975703b4070818710962cf45948b3720de027c85f909b04ca2c9c56881e501e643525a5c0e1069601e45a58bab16aa3e2c0cc812921862c6407f806721e6027406886450e4218b430980ff00ce2c8c5838bd5007e05bc1f8808297572d2c1a581a101fe03b4070807900ce2d547c581990066046c094826517122dd458d8b01013a0bf40b78fe2974f061c425806716ba027406886490e22196c5c9856716ee2c7456e8b029727019c5918b0715ba2dfa5aec0ed01c2019c03a86cd16d62c4404f82fd01a23f9c8254b55830e2cd2102c3db01fe03b40708067040a1b3458e8b03013a00fc0b78bae96970d2c55387b895c7159c5884add85fa4122553c0ed01c201e40cc803304ca2c6401a83db01fe1174033845b0836107c5b9809d0ac92a965aa8faf15d51f9e5c8853916d51ee60c390848697061c03c86090566))))) (q (q (q (ReplayFast.packedGroup 6 0x16d42de854b0c1207245a486a30ace2e14321909b033e0704473412380f203ac87480e901ba095c091834b16e501e6092800b157a01e405282ad06970d2c132412580f2029415682650052049412b811103190d2e088820484af002c129c6131595049603c80a5055a0994005825301b604941028aae824b01e412980db014a0ab4132800b024a081455e4253814a0ab4132802921c5049604d859b00f20294156826104ce426c85f9003024a43a406d80a5055a0814132412580160494561420580520636010808a824b002c55a8ac515662aa41538047084603e405ed015016d01e603c80bd031a04945da418d80f202f40918b2080f302f42e085b500f20c9c5c28b6b16220bf42de85b51712152c3f389ec817b17042da8079064e06345988b29017a2c220c6c079031a17042da83270b7e43a4259820516e2279c4a8821f0b2229fa102c3330b7e16d40ecc4b3142506562e085b5064e002c55a8aad16ce2af20c6c5c10b6a0c9c5c28b6b162202f617e85b50b7e12cc4f34079832a01e4590818d017a044489481238c2616d42de854b02462f1a0c6c19500f2116c22e818d069e2ed20c6c5b50b7a152c5518123024b1a8c2b38bba82470ccc3098b41143102f600585bd0b6a2ad455e8ac315960ccc2b3854b144a2b0203cd0e900f201c400585c10b6a02f4557835d063e06340b240bd80f2408c8018079032a01c405e8fd302461c8c32386c501a2049479190111ecd063600f8f66824b400c2cd800b158a081456041238b3601c4369818702462edc5d9836f081e108c0d08ade8247061c369868f0cce04542cd8333082610447b08a1b031e063420782670aea18442b481250246066c27583430846404c54d8f08830f1b4c347866700162ad455e8a99225501e62cd80bd030e2ce4592810300f243a20c3d0e90b36065405e8fd300f207640c38bc902062d3a0c3c3332006061c39186c5108e076c5a68b51040b0dbc23083c483b32edc0818b48830f1b4c34786670666104c0c3825904ba063c0c6840f0c2215d42b48125024613ac1a181d9153e3c220d2c00b1562040c5624195832a2dca04ac05501290656038859b171a2dac035800b156e02f47e9819501a203e456c81a1809e40fa0cacb8b17120dbc0058ab71fa6191c39186d3081e10842118b8715b2015481f40bd817a0a8c1508b70817b2e845c24079a006166c7e980d10c8e192432587230e221c1c33386830d7202f403c41878026063a05ec0db00e2002c05e82f9030e0654557418781b601c40058187157a0656045801f02c9061e0388ae102c902f6801859b030e44245948b39017a2cd20c3d0030b362dc45db8bb3017b07ac0d2822a80f32e945c6400b834201e40ca8187017a081432e800a840b06840ca8187017a01e415d8355062e0be486180a706b608147de8199069a2d1c0cd811b08b22eac1528616840b01e40ca81a1030e18ec05e4187834201e407d80ff0832422454e40bd832a029c03c834b030e066401a841d01da116405e867c830f06541a581a1030e019c2de85b516522cd459682410536081430b854b0a7219343c59050832b06840c3884b00f20e6486182bb06aa0be418b819515e63e7c20c80a31f7a066454e819b02360d6c2cd8bab0ace185a0cac1a1073201e415d8355062e0c2486186450cb6028c7de819500160d9c0f0860f1fb5065632d80a300f2066408d8fbd033606841aa82f9030e212c1ad81951756095c12982d51051196e0d0818716962cac14c8b2d06b6166c59c84fb164919160d0839900f20aec03386450146066482f811b0cb6034404e809f0d99196e0d0807905760d5418482f900ce1924388865b0cfe2bec0ab467f834201e415d83550612061c848434d814601e40cc811b00663ef40cd81a105760d5418b82f9218601cc033835b032a2eac04e8fbf01a20d34585464583420e6403c863b85760d541848187165d0e660d085c10b6a0e6420c8f8b153a437c1ab8322883303f407d81a1030e428c5924399834201e42e085b508320a5c1aa82f90c76028c7c58fbd033240ac191819b0066046c1ab826507322eaa31dc1a1030e2ca414d910c883310640d0867d056e18ec04e809f171518ee0c3884b0696068420c867d056e0afc342861700ce034432287210c5a18ec2b3902116ed19f605180790332046c0198fbd03363e2c0d0806706aa40ac13282f9032a2eac04e80d10c8a192439087110cea196c0ee8157161510661a58187165a2ca41208187166e027c0d0807900ce0344828864916962cac38882bf0d0640941aa434b8342061c03c85c10b6a0ac41aa8357211e0c8a0d0c18700f2019c1a581a11662028c7c58199153a00cc01a811b025210645da841d08362ecc076845908aa107c359826515de027433f80d08833061c0d090951662028c03c819902522bf40b7811b004e00cc1a58a9d1096027c20c8b7121862e1434e856717760af403380d1069b019c32487110cb60d340ab4419869606845ca8187212a2cc40518079033204a457e816f153a2dec31687210c8a0a6c04f806701a106861a5807903421064861869d0cba2d84053807900ce19f43dc8199153a00d408d8129083a106c22a841f0cfe034404e809915b23ebc81c467f80ce191432487210e221b7c32d867f15d22c7a33fc3db08c519f67c587b88cbb) (ReplayFast.packedGroup 6 0x61e0468357007506162358448824b1c843324091813203dc1388047016501e600c86250d0d00ee03c803b0146002c04881c70332009c00f8f6715862af404f81c71f7a06b40cd8faf1f16002c55c8aad208e2aa4555829d00d20114092901501650496005826704d641f455b409180f20d92045c11d02da055a03cc07900e600ec051808b038e066401990ad2125022e03c803b0116002c55e80bd00e63cd2045c36300f201cc01d818506520ce4849802100663d9406b808b00f2430c01d800b15862adc04885671595034601a83c08123027c15790c300e6028c2cd80910a5e165411980eb0066066203cc03b00f2071c7de81ad0b820d74178408d80162aea03cc03b00f2002c0468abc817b0144051860920b901e601d8079011b044403780a30c12022c7cc801f00a240ba03ccf8b0146002c55a8ac3155a0a9c17e8253013e01ac00582b30b36069406886490e221a0c03c822b03ca07ac1328ab680f3002c5648535158100ee03c808d166e2cd4036812506ca2cb4598800b155e043c8618b2b05463f4c039839901162c9c01d804f00aa09a45688b3301ee109405e4125811a01e48618b2100162abc2cd8b3909f60494592408d830e01e404682c3172a002c55e810f21862e145da80730c12181c1cc808b16be0a3c028804f202201541348afd15be074c5d842c38016049455e4187811a061c087807900e617041cc808b04b3014417a41d980e607241868164830f0964199818704ae01e41b090c300162ae430381d903da2acc14782691301076615e80730b6a16fc118830d03b1096604680792186061c039800b156e043c5c58b810c12181c1cc808b051e0144027901100aa2bdc56c8ad5170e074e22881a3084a224a0d0c49d0781061e03c808d030e04961ae8115055e01cc2e085b5024a008400e909304660c847ef818d839203ba0c3c00b06ba2aea092c1151fd102360468364824707b410a409180162adc0d28ac515822b24151806d06de0f64804408d80f2430c7e980730016023455e8bb5170a2d24088809117762bbc2b387e917663f6436987230c8e034407a8f9915bd02468828b48811b01e4046825702220abc03985bd0b6a15040c68232811b01e42cd81252186166c0c38091024602320c3c2a321c22eb2091c11100e6048c5a880f51f322b9a091c11100e6040c07c9036812301b40e9408d869e166c8618fd30b7a181c06886470e461a3c293808d171a2d9419981e9142e24841018258811b16f4303852701a2191c391868f218602340488b59124102465d2833303d209641018a16811b13ec59f4079869a023459b809f00f22cc459490cd165a01ac0058aaf00de0e64593823b030e0684568408d80f202340918b71172a002c55e839916be08ec0488b9516be181c5c2828f04d223fa091c08d00f2048c5b84229857216520cac06f00a6023a091cb4901362e54080806b05362ee412186188123043c03780a507320654045408d869a01e4866809b001602345618b77173601bc1cc806b16c608ec0c381a115c9023603c834d012202343098122830f09c407b8f848247061c866809b00162b2c037839902460684575412396d203dc1388122830f02940058ab9021e0e640c381958042013c8548262830f002c78e8ab8811b02441a6808d083a095a046c079069a0234048841116e502360058ab917020234209412396fe2da4035823b1f0902460c38123057202420c3c60700f2048c05282b904c209940f78295030e04240148021219a026c07784572006065481f82b9014a09940f7826104ce002c55a8fc7208a3e120cac00b207e2ae20c3c07902460ae40c3809181d602420c3c607014a0ae4130826503de0a54014802104ce433404d8187207e002c55a9031208a1a320c3c00b15722d1408380ef08ae13ec5ce4123824603ac32b412380f2002c0918ac317160ccc1b2841d17162e6c303829104522b92091c07902460d34230808d0822107403c90cd0136002c55a819500d607ac0c387230c8e1adc06880710666026c88482f902ca046c0c7866b0e0e1a4412c82c31241104619980790c0e0a442b48229082115a600582291551023619981170016181c2df8ab900de1ed41cc828f16b626041378adb009e031c7e0808d1e263c943568af9172e2e7c2428a0a88c3002c55b811703c6404478f412380f2048c1a68413882610760278f1e8833013c037903e882718243038291089e104c1998411083208a45ce44118c0e0a4456d8411130110662118a008827181c1488b8115b22e34211899908232b541ccc0531e3d0d3603c83648247433404d800b156a2b1455b8ab900d6041419981eb01a2191c39186670d1e0964133826b04d22aa455980a100b204947e081091556030c08f819b031101e603c81231662421459482a700d62cdc04f80eb01d203742cd859516762ce4297834d217e426c1328b2715a2079411f8398869b166c59c80e901d616542978b3b1652002c557841101f20d345684411854e01ac0058aaf0c9a08fc1a78b26873303e4361434f80a63cda1a6c04f1e6d0d2e03590dc824b002c56284fb1561048e04d807901d6400c8748123176a2dc45dd8bb3210e0dbc29c8125162e04841a58567170a190c85f8b5f008e006430d87230d8a3ff21a5c0eb21d21a8a092cb7101d643a45dd8bb30a72)) (q (ReplayFast.packedGroup 6 0xf125b8c117021232b25b6c3db15c72b8c1e44b6b807a108c05a4b6784d62d9a5b4c3ef07ca367a5b3c0b30c8242ba0a0c04b02812d9615d823096c704740908c9696c3110c2c080c696bf186c317415980d205625aec06100712d6e2878b598bce17225abc531078d2d567f6815a85130a245a8c10b018d2d3e1b181b70c192d3627880c103892d2e15883549693140c28d4b478bc617ea5a2c12903252d0e16a8366968316d43064b3f8b86149259dc5e11edd2ce62c0860c965b2cb424643c38afa169a1dcc3b900460f0a599c10d018d2cc602d843906f20eea597c5c50a552cb637186b6964f1b9437b85190b5e121a592c57d0c192c8e10782f496430ec42504b1f8bd212ca58ec3ab163711e424f456d8d3a1b7c2b64b198b86149c292806106f60eea58bc47909391b661d8852a8d9b1b3436c4b1387563cfa588c50d00712c3e37384889617174c2f94b098e2e12242d685f2960f0ec4887414d829a1282582c50d0a1600e2581c6cd0d450b5e16782d69603053c17a4afd89be183257dc2d50b4d2be64f785ee95ef07bc12f4af58e2e17ca19ec2db06920cf2579c06b0d96401c7cd900d001e0892578c0a1021203ba577c4f1017603bc05081c095db016c0624aeba04e1b12574c24d15cf0dbc1f08ae5878e2b8e437808495c301a47fe8f2b02b92b7e022806901ea2b7c0458fb30c712b7e0d380b295bb010c07e824d07d6021256dc04307aa0f1c56cc86f01052b5e02780c4826b04d40c94ad5839a0592568c2fd02ad2b2e09481c7035a064a564c21505be0bc2563c0f90092109c05b4ac58b321832561c3fd01252b0627880c6955f3f0402b8289155d188e04e82a30c45074e17e81d31f5a088a55fc11f027e074a55ec4410372031240ac33310292aee39083ba957306e43064ab79f4e088a55ac2dd05dd2ace01e83e5084e020c558d0b701692abe54d860c955b3e5c555c01f1e392aa600e8f1c831b01c40c64aa78b3a1832552c4ed0c191ab626584790d592a8e1b583c48c770744038863a953f0c6418985c8908f0a6c307413f908e04fa54ec1131e390a2e145860c953704340dd844101892a66025813e944b0be41aa4a0b806e0ef2425cf830c9e18b4867884a93db07c410a484b810a00241e248479f6619423f4c7050449050624281408fcf4104334c669031504c609881648fb7014c78e47b98a6a1e2e1b583c68e6b0744312473188d6169a098c13105e11cbe1d3872d8b061cae7a285248e533ecc34c47278c7e19ec0ee4655816618f432a813e8e4b043421f80c68e47045c0f1472186fa0dec2e4471980b20a2c22380c68e2302047d486988e1b014478e41a58346069234fc29b047603dc02382710d3d1c2e19281668e13045c239470782e61a62192c5e9063d069608f81a4863b0c742dd83248e0b40141e3469f81321a7a361c06b0d851c0e0358ba88e03027c80e462780da189a0d2c2a303491bfe04e90b28df70a9c8634653823e194a379c09921711bc62778f328ddb026482743ed87de0fb2042c067010902060338080810f019c043408380ce020a044c067011114762e6851c8313026c0c4422380d6088a05bc099016d096e04e825a8317026c0c5418f8136063a1e3c06d078d02ce04c80b2878b01b41e243cb80da0f2a1e4c06d0791089e0358226845701ac115422580d608920aec06902b9056e034815a881f027c20740b5813202d2246c5cf0919122e2e7848a8913173c244425d813a09722f8c5cb0be117d62e585f4890f173c243451f8b9a147a28cc5cd0a31146e2e6851a8da301c47ea46ab8e321aaa331c7190cc51ace39486b28d2f1ca434b40198e22006232ac7110ca91af639086d08d371af434d46738d7a19ca374c6f30de11b8e37986e88dbb1bcc36e46718de619c236fc70b0e091b6e38586fe8daf1c2c36d46cf8e161b3a369c70b0df516ce39a85b28d9b1cd438146bb8d761c22363c6bb0dc51b0637687008cf71c1c33d461b8e46186a35cc7230d81181639886048d6f1cbc30246b38e4e1812351c7250c091a7639686048c3f1cac30245b38e1a16ca00cc61f0031186e30d80188d3304840abc06902ad1a4603990928d1f02947a1468d814a3ce2065c0a10195031e05080c6846301cc1184417814e105a20dc0a7083508e60398238846b01cc11a423380e608ca11bc073046d0996052826484bf029412f4261814a0982131c0a504c50596038816482d701c40b5409380de024a062c0a10189030e05080c281930284064416980e205a20b3c07102cd023e037808e8327028c0c941978146065a343c0531e2d1a1602a8f1a8d0701cc779467f80162b1a33ec00b158519de0058ac08cd7002c55f466780162ae2332c00b156d19760058ab48cb7002c559465780162ac2326c00b1559192e0058aaa8c93002c554464780162aba322c00b1579190e0058ac88c770afc8364631839218960388fb08c3303f40bc819d21762dea30bc70b0d31183e31887110bf31a841654569853a0b2a161c179033a0b0c0ee446181fa2dea20ec60d0b060852209c07103920592208c587051d0d3626785e10bf10ce619c819f033a32aa19cccd9034634da162c1010589069604e8333034a0622161c09d0cf619dc38387230d22199c84c4253a0e207720e9c06b05fa42d20d2c25d1f2219aa0ccc6bb0dad) (q (ReplayFast.packedGroup 6 0x2bca5e7c29b0d85189e313822483ff170c2e381fe97930dac1e883c4978f0aa4112458f809e163a5e0c0551f1d2efe15d91129777036c06c8594976f0de420b4b67853e03dc806466d9ebe08c20c4c33304d619b40c4800500262d9a336c66d1fae1a4c31f86ff000e02ca5b3c29916cd2ed6090815c975f0e042e44ba9854208aa3f3c05f077a0f0424b84068d7706cc5a24695824206740b687e68b1f041c047425b84b61a5435d858e971711641c0841695eb1c5437b851895df11e4554c5e90b9127be0288f708feb141428c46d786861b5a3f5c5090a4910a621486dd8dba1bf236bc57b01621a7436b842a8faf17a425447d385c2052417a47c98b0e030414847af873a0ebc01c40d1803e03423d6c05b01951ea661c8e5907aa396a29dc58b0a751e8e7268e5d0ace39923d0c6df015702ac3da47598b96130427280ae815702ac3ac87f28d3713842e7869a8f3b149c2e282ee8f37080c28f47938bc217ea3acc0ad0bf617843eb44cf899e2eaa2efc5df0bf51d562e382f08e9f078c1b1469b85b60d245c940ab8f3202ac34d876b0ee51a6e3d487730d3613843e6469b867e1a6c3aa84b90e9d1d563ac85750fa51d3e0ea833f0b96029c05087930dd213fc22e8ef70e2a1acc2b7857b179213c4227469b867e038406f80dd004a028405181bd15de04ec3aa857b13dd0d1e2bd8bc881571ea45d480ad0f321a6c2e584e5067e02ac2bc86b30e2a3c3c3af40ab89ca0cfc2e580a1012e0294051874f0d661c5478787eb05b6139412a8b931b9e361c675834701562e2a3a7c0a7014215bc2bd857517921f843e984ed0762114234dc4e50f320cfc2e580ad09721a6c3a785d70be61c5435985750af21fd23bdc5890c291d3e5d787c5027a1d3a34dc4b909ca0cfc2e5877b0d363bdc38a86b30aea1faa34dc0a5067e172c5d787af0c0a095434d8e830abe15543ce87ad0afa1424293852504020e9c13b80b10f411e56359878d8e2a17d23bdc4e509720cfc2e5878d0d661c5477b877a8f1b15d43c64793867e172c38e86b71dee2eba056c0ad0dbe1e623bfc7950ae61e6a3bec0a1014a16145db47778f261b7e05080a505aa1b7a3b6c60b052102b605687b48ed7028405184ef029e070a3a4c5e5095d1036694819f193502b619787f317521dfc0568b090f0e0374069840d05da078c5dd876b0eee2ed416d84df0b962e4a206c40d01be00bc11880a51c361d2471482431c611d2605180a51b8a037c017823106ae0d743be440d81be00bc11880a50e921db42068c350496393a206c0a1014a08f42068c0117ba0d5c1ae8c4b18320bf40cf876a8edb034c5544749814a028c6e4823f1bad1cf62e583491dfd187667e826f1c7902be57a861e815b2ea419787f3015a1dfc057440d847a08ec62340af81ba034c0f140ad97520cbc3f9877f067e172c5e08b09015a0bb45dd87450ed63c3c16d87150d620d2419b40ad977e1f2458480df005e08c405380a1012e0294306857f0fd61e8c3a48e29179e38b46708e1b1afe0a6c3b5873d0ed21db420680ad015e048410d861c977f1f2458480df005e08c405283570c1a15fc3d187490efb2f1c5e7876a8e93028405282030ed21d243be81d7016233423e4cbf304aa099c050801d005e028c306857f0afa1f243bb878d042a2efc3fa4bf381be00bc11880a7014202940518cbf1ada37246e98bf31b8a09c46e68357154e18346e8857f1baa0bf421187a097e702940518db505da2eec68c816d0e892f56282851a97a30d541b24bbb814a2eec5e8819f034634b25e8cbbb0142029464f819d19a12f3e05080a519c2067c6f34bc181be0374053835500752efe058820319752c2612a87ea8f4715f43f0477f81a6007478e80df067e038406e8025014e02840518b090eaa13c457781c3177e0d741ac813b029e00ec306856f0b061f1406f802f04621dfc3d187cf04062f023e2c4e10f892c2619f85cb0af6138c58484ef0eb212e45e6c61f0e2e2c2a584c4e30af60cfc05080a3038604ec0a789ef8eb21f162e584b90d6e187c3718b088eb3172c3ac87a313de3c3a3aac33f0b96028405187550f423c3c38b8bc90c3e137c27081c3029e1f125e4c5750f912f060528bc1178e0ccc7108c2b048238d25e3ce2b1afe0bf470d4bc3978605dc17e8d4297872fcc0bb8d4e9783028405280a3197637141358dc6977f028405182ed03852ef601e80808dbf160414846b58dbe1ad25ddc0a1014a028c65f8db5034e34625dbc20f05252ed61a4876a97670954581cb030ad52ec6181862b0be12e4e19f8b92974b171417a4ba397462e9238fc5d70e3d2e8e5d18d310346334a5d2cba51b6d1c7e18185f30c5718ac38f4baf8aea1eba5d6c4b90fa52eae2f085fc975300b406e8164974f069c0ce8cc8961f2c3c30f4af98b962be25d2cd1b034e33025d1c19d033e32925d0c1a319b92e7615a81f504652e6e7d4815689232e640f686910bce08542be85090a4a0d6c16e860d0b920bc41908491036e3c625ccc2af17192e5e02d80c6972b252449c838d12592e4e2ba82550d461abc19b4b9183f607f42e44b8d83da08ca5c5c12102b12e261268e62970f0a9c8064b85839e064a5c0c5d90c292dfe0e580ee96fb0ab412f4b7b9e0a17c25bcc07109612dde23c8f4e96eb141428e4b73884610846534ad995b2) (ReplayFast.packedGroup 6 0x137426d84ed08f21282697c06f1a5d352617f854900de353c6a48c709a9f301463c83cf1919352663f83e3190534be62e8c5e9a0b01cc680c5e50a8d30161ec8e2a97f301c42df85b509661f523decc0507a630322a4c0730a921ef41f58bf91ce5321678684f109412fe664283cd17f21ef41f5854907d2358407380d508e6002c670cce11c0532165fc87bd07ca15247588d5d05da390c11e80711b46002c3a381730e8238225fcc7bd07d60f942a483cd19ba3ba23dec54905fe1ef45eeced307e23b5a3dec2ff0a92354c0398e6700e2367400583cd19ba3b5c122874702e61d0470045b38afa1faa2a4c5b307c20f6c1ea800b05fe0f340388cd71ab615240b98da08a93152466e8e070e832f7430645b385fe0f541ed83e10b663b7439d807300ca39b47228e9b0b3615147798ee08b6701c46d045499a020bb471f42fb80ca03ec0b9873b0ece1d0417d42ff87d20f3407380d50056006c17f85490776125c2d983db07c211cc6b445b380de0f34015801b0776125c07380d51b6a11cc5fc45498b660fa41e6802b0036152424b8e91077e0bb429385bd1d2d15263de82ff079a32141f0806f0c9615246b44c8580de192c2a48bf88f7b0bfc03783db07b22ff217fc06f0f7a321417f8d5c990b01bc33b83e9079a00ac00d84971d2e0eea600c0710b8616dc25947bd879a1ef23e5c06f0cee18323dec06f0cee1e0607380d51ba516ce1e6806f011a3c24037808d079a0fa424987810b66393c6a4478180de02342498e4f17e116ce1e6802b00360fa424983bb08760f6c1f08ebc87df171c2dd84b287d30fa42d98b79079a039c06a847308760fbc697806f17f6357c1ea8d5887df16cc304860b079a0fa407380d51c4211ca1f4c5b316f23acc7198bdd0f023cbc1f48c011dcd0fa61e687bd07d20fbc76984990f951e065ee8b79079a01bc3c087bd07be0f5c1e887cb093231d23c0cb7900e63ccc1ed8e7505da391c11e878097bb038c06a869f836e078a2d9cc8517ba38cc2d98ed500de3c6a2d9ceb316f23bbc6a785b307de3cfc74e45b39a9e3b9c74f82ed0b661a7c600c4fb1c152f766428bdd1a0a3002722c0fd04820a6c7c181590c5a00140404d0596f23bfc0398d0507c23a9c79f8e789a0b2de477f83cd01ce0354239807300ca357c74f8e711c6a03f4120829b085a10fc7718d05013e3e141388e4498032f746428b7900e630047308e931e7f09043c04c0196f201cc1ef8e5b18021e025eecc8516f20f3469783cd01ce0354239807300de019462c8c811882323c1e98535048631dc216843f190e2fa47fe80f717b90bee17d8efa9e730f741f38c709e6f039c015910306b200ea77fc3cd1a5d38ce7198eff1abe0fbc6ae4eff87be0f6c6b34e3380de38cc5fb4eb39dfe3acc1ef83db1d753ace75983ef1d6132160378c851daa0dcc78dcf3119053b560378eef1e623c6c1eb8c8c990b32145534e359c6a3b541f98ed69c6b0fa471a4f3587aa0f841ef8ede9ddf0f7c7774f3380de308427d8c8a9e5f01bc60f84f919013c6e0378f31191d3bbe1ed83e11ddd3c5e0f586c29e270a8480c4e4585da3912784cdc50c19393e015801b1c9d3bfe0378c5f18ca0f5c6314ef38a721d92757cc8307a231e2756c23b179d3a5e24b8e911c052b4e56986649d23125c7344c8581ce01bc0159103030d2f9e642842517cd39a6015801b077e160c1dd4e4f877e0eec2c18e0298bb319c1e98c5c9c7b31dc1e98c8e9c6b0fac775469f81c603540f1819b036a1a7c6824dcd85fa3b126a7c0731ce2353c73745b39c8a0fbc721437386e60fbc1f88eea86e73b9c1f98ee886e31c54372848c85ff37345fb42fb8a720aa48069007079600541b9837120760bfc17d85ef0b661c4a719cbfb07ae2fe2716c6c9200e3ca4806800d20811fde2c480730a6215143fb855f0f1138ae1e98c7498f7324c1e98c7a989714142b8851a8ba31d9c2f98f5b0bea17443b28559189538a628485269c4313b47014c5b98b6310a701c02700363c2c0a94d0181c603540398e031cd2078c1ae81b503363a5c34f8d009c370a9c8694de799ba18326eacaa509b9374e239854999ba33622a2c5490b6e15126ddc4ed162d335e66b83eb07aa3ad266bcead07c23aba662ccc51b76068c66b4cc5834e06746624dd19f66055a6e6c3f11ac137260388d7702de34d2590c47909da2c826e3c3b109b93716015801b0afe15f41de4c0f89de443a5f6c36f081d2d5607180271e16064a3a0c06505fa0a9c3a08b5497b72f645f78bd7033e2fb25eccbd917b6068c6074bd9834e06745ec4db780de317c1ec8c669b6b01bc5fe83d917ed2b9600b800715c9364e038806f181a0f646034d8780de308c1ec8c1e9aff15f42924d6d872e1ae4317479b8af21e6a56dc36b15b5353e039806f07ae0fbc61e47bd896e1ef269bc23b047a3162698d0ff058d34be3ad84c30f7934b635c83949a3731940ba8c029a3305b46014d0d9a3205cc0bc8d0c9a3334bc0b78d74845708ac7d6815c8eeb3c2c3ba4cfd82de364a670c4950c19337607380d50afe11ca62dc23b18b5336621d860c9993183427784f10775330603983e1048a39ba625cc2b0ec1311e120823d1c6530d6039807105ba0c8a615c073183314242a34c0180de317c1208e9097e718cc36483db078a00240414bdd8536)))) (q (q (ReplayFast.packedGroup 6 0xfd42848c2b1a0a17dc26c45d180de3cdc32b43f580e601bc17d83f50a6a30fc3e58c1687eb1f4409e877485f701bc64687cb18450876032821d05f613343ad42fb8052019410e85f700fa0e1c1c284b500e21d5c3ad84e1096611d424386e50dde13fa110c3570b4d08761e6806509ba01f41c38065096a0bfc08e83cd00e2123c26d85d10e2a1c7435886e909fe410430184e5096619642f48fc90e96062c7f7875080fb0e1c1c28065096a0bfc08e813b079a05b403e84db09ba1d9c2e884830e36410436786591f46087459087610ab20fd401f8142843b0bfc0b68065096a01f42e8871b0d9e1d9c2e583cd09ba123c26d8387070a0b1407380d500e601c42398c01096634142f487650aa60fd417d8e7680fb0bfc0b681d5079a0194015801b17f21d6c26683bb1cd22d54306843b043a088403e438789f60b141ec83db079a019401483871b0e038c06a806f0056006c79b81e30c360eec1de84930c1a16140638bea8c373cdc2788f08870f0b140328029070e124c1e6861b1e6e3c2230dc3db1b0d0e1e1ed802b01ce02a48818386886b10d43064387879a00ac00d83bb08ba038c06a838709e2078c6c343878056006c1dd8e69089d088616283e107b6019417f811d079a0884249821d208200ac00d83bb083e00fc32c9027179e3422110c2c507c20f6c10cc3d51db903963728486816f069c0ce8cca80cb0bfc032816f0fed019617f806502e21fda03ec13b00de2f640de874280cb01f403782ff016e30840398c41058a0f3407380d500ca3ccc64783d318ee105410c8c8717d20dbc33c8220816f0b1476a806f0cfe0f343e5407d80de0b1471e806f05fe05b4610867f079a038c06a802b0036078c66483cd1b8900a617f802900de023416283cd00e201f460183d507b6363c3c08cfc80fb0bfc014816f1a5e01bc01482ff02de0f34046878118c600a417f816f1b6d00a6037807d005236dc6314029858a01bc014807d18b900a617f806f00e201f4601811d058a0f3410c8bdf008a0e1c20f842d18c20dbc01486590edd00a604c807300de30e407280650052409c30d8bf703ce3124614825f04ce09ec05b80f718a51dbe03e806f05fe01c46018747823a4102110c045013204745e780f50c7a18e47f580191f0608840ab4387879a039c06a84728433039c06a90ec80fb086403e8746843b00ac00d84450edd086616283e107b63af466b83cd058a0f8407380d504323ae4216847284330b141f0838705fe01cc73184611d2a01c46cb811d007e0204032809f06de086432c8ad11d560d6c6fc808b16f20874806421980e2365c0398e6300ca186c10d82191fc50e1e16283e107b60bfc01f83cd01ce039406a807300e20194014862f204e335c7318d971d7a0474239841f085a10fc75c8cfb06de02dc5fb826704be3a0a162c2c5070e335c16282ff00e20e1c6c8816f00e6396c01f83cd01ce038c06a80271d6a0fc41228eb108e6107c21f8cf701e602043179027016a066c0d181931bb10e1e1e682ff058a0e1c03786770f960d7454c816f06b22a640398acf1ce63ba47508ec7053603fc12090d2959f01cc1f88cc11cde3a74762829b01fa434a54cc07115311f2e07380e301aa33740f18f0b08e51c9e5ee83e507d63ba21c3c2c505fe0e1c6fa87271bde04ec6e480711aee01cc6f5832906ae1d2c17e8dfa8e4f0bfc1628387027601cc6f582411b921d1a1c3c3870e4e1f2a54ccda307e236923e5c2c505fe05e4039807109f639bc6d18e9d0e7f0474230862d1f662f2a393c4fb0e4e0e1c16282ff00e601c47588e6f1b4604741ab8dcd159d1c9e1c382ff01c6009c0cd819d0e4e064c6ef472785fe066c16283f10e7e1c9a3b7c49307751cfe01380e303251c9e0ce8de08cbf409c0594387858a0bfc0bc80fb007e0f3407380e301aa009c2398cdd083e197c54c87cb09da13c421d8193198a1cfc3b7872707d60e1c5f1863d179e341a5f1c17901f600fc03880651ff202046d28b799fd60474045821b00311c9e67f8727179d2a6607380d5079a337423984410f95197e07380d5079a11cc16282ff00e6197c674843f1cce0fac739465f80e201cc6c2811d01ce0354239841f007e2f3c31e8feb17950b160378071180e0bfc62f8b79183e04740b690410cbe1a9432c83cd058a13ec63f42c580de307c07380d508e62a64162804500962f8c21f8c70858b107c813806f00e2301c08e8073187a01945e78be3087e31c421982c518fa31341b68bf6858b035400d80c304ce01cc0378c3d17ea09f46168c5704760a6c1624bcf834e2f3a5fac0d500360a040614a99883e3e8c813806f00e2301c60f816d023a066c5fa8be3087e2a646384bf7813a07ac30d4bf5808a2f3e07a80b496f301bc0388c07023a19dc1e680e701aa2de45e78c7f08e633747854bcf80de01c4603835918d601cc61e835d18ae0a6c17e8b79020a40ec37d8099182206bc5f14b7981c603540f147f796f21d6a3a0c4250169152629283e98b86128217fc3cd01ce035403783e905fe15246a4847319ba1d045fb806f0cee33823a0c3cd19ba039c06a847300e601bc5fc8d5b17ea30ec63c87410a6a30745e78c550b36380c2a28c7b0fb213343fb4bcf8a6a090c14d810115e60f2c0088017179d356e1e68bf901ce03542398cdd00de0f4c6708bfc9aa7) (ReplayFast.packedGroup 6 0x2d6a35ec6bd0c7138fe2ad890e97ab080c5ea85f49c7b17bc5eacf0517a92c560538b148a3b0e1428e4e3589c22692719c5050ad531762708a7688db1384518437f88b20dfc881446588ca11b24cdc99b18b938ae2d3834f080538861c28d7e9beb0af43364a2f9bea28ba705cefd0be528e62618a389c0703ac2394e0188fe3c426ffc47f0b9137ee22a83309bf33e8c3624df58986217a6f7c14b04260bd22f0c5fb0bfe178426a4deb9b8a016c0e14de7875e14a26efc1ed0a8d376628485289ba7179c2a34dcd8afa38a26e4c57d0a5936de2708db6935737242bd85731355372652b8575132d37160df81c30212031a6e0c021006e0eea6dbc4e314a12d662848b589297252c2a98555125936d625d8bc6929728d42af894a978f216425b886696ab2d545e38a74974313845d04da382ce0c72057c5cb015d36860e581be9b3b13bc2be85250b86443a428c4c5098221426c9c4f909ee37f2608cdff09f63b32536c331182212ca4e0c9c10ae615d44d049c1938215ec5364d9183c20d925efc58317bd363e1c085249b0f138453c4d8589ca138c4694d7786f2106a266c4790999357e2718a629ab713944744bf78b121682476c8ed0af2227a266c4cd17ed353e2718a649a93179c28885c89a7f13944754d2f870a1282693c55b12192f362e58bcc9a0f17942e44d058ae215d444d4cff89ca138c46a4cfd89c613944674b798b022de246bc4e511ad2dee2b88b7b0fe933ee2bc86b299ef0e445934ce984063c1a670ccc91839337622c859e987b1b0436546fd987a1bf266bc5450a221a42665c5030baa41e23acc5750eb12c462968527076a2c42664d0c90b4d330686b85a698fb179c1914c7b88d6167a635c05901952ebe16085a486ff0dfc5d74c639c5215142d2861b2161266e2b8899a8ef71dec2cf4c5d98ba15e42bb899e98bb26ec2bd8a66933715d42b9899a98af11d42444c559e0209da465c4e109ca138c4654a5980b2031246fc8df09d62962626c10d018930fe78285f4987b1b8c2464c3b9a4e34fc0cf8cb2975311545d44c2d88aa105a615c5e50a81307e1ff8055080d307622c85948df31be428d47758eea12c25f9c0d901b62fca4afc55f0aa6257a60bc5e50a95053627683b3029930460758164981300cc01a826501da440a603c0e901d62fca544c58b151111b623680ee980b11fc01c4c038bae17c25ffc5e509512fde2f084a897eb07f40f7852697e7099401b910297c7170c2db84a897bf0e9c3f54bdd870a14925e7c6e909fd2cf625d8b3c978f130451743ed890217221b9c37307d92c7e2408161163d15960828564977f119c5d4c4590b452e8625c848c85a70b4c14a43a98752114a5c3c1c701dd2de616a85a296eb1acc38a8f7c96cf14145b34b6d896e12e45244b678ba63c1a5b0c7150bdd15b62e6856c96ab12dc25c8a3c967b12dc428456d8ae214142b64189853a062236bc4eb0dad1d5e1f9875681c715340714b3781fe2fca59ac09916cd2cae08282ca965301ac5c34af581fe2db20e9c2a703a51b3e2b886ce8cf3117433c4ad787c2301256acf351c692b460868b608e6315fc3984ab381f22aca37fc2a30dfd15a608085688ca705e432946f3807a1bca3a8c1f70ea12b3e0228bce958307240b34abd8ae22dd254dc1d1177d2a660978ad48f7b042455e408b80d2022a376c0f30dd90cd604d809f166e2cd404e8b2b21862ca419a8b3d0b7a16d43de47f7832e00d47de80eb2206073c01d47d18b963c3a3e5c05715351ef629c854b0fc91e060f682308eeb1f5c318476f8996126a3b3c551040615e45a44765855e08da3b0d1190006004456c475787be39ca3a8c30704691d2e0f68234844f2b9411347438b8e0c8a39fc10d0191189e57286268e7707ac5d446ef9d723b042b38e828d9f0e445ba468f89d2139c46640b7816e2e846e0467987b61c9a30dc5e70a1215021b9c3731e610fb61b98c8d07da323a1b9ceef06e5180e1c8838f125517de1fe858e8ba3079c153822287eb041c56b43879126226c1c8889485ff144401c42fb83ea1a3a162c04d07c6145c1cb421d80b6030a073c5770a31038e2ea850315ea17c2015c5771e0d00a629c8bc68037035400d8ac10185002e038806f0016193416283cd0056038c5ff87cb0051038e1e683e100e201bc326821d0f9635f2015c07100160b141e6802b07aa0f6c1f080e301ce36b4038806f0c9a379a073c07101ce10ec6d0421d87c20f6c073c0711b59038e1e683e107b601c407380d508e636b2015c00b079a039c06a807100de00ac23984fb181100ae005807100de0b141e684fb18123374015843b0f7900ae03780710c9a1832014cd931811002e162802907aa0f6c1f0802b1dba00a400583cd0f960bfc014816f0e760b141f083d5005604740398e071cda03ec39f81591d360aa42cd8ee080cb13b4250402985fe0b14014802b00ca05b40714143835e0312071c5d1079a01bc6a7845d0f960bec1e98c1c80cb00ac03282c505fe0f343ad80e309ba30040a140e38276038c06a806f004e006c23c84a109de13b40f18743032603145ec4143879a01bc2668d4f1a0a1d5c66e87650a4a1d841c7854f18f101f682086591f46050a015c387079a019401482c505fe01f410e8dc502de0f3401584930ba21832015c5d10056006c1df83bb1cd2)) (q (ReplayFast.packedGroup 6 0x138c50043ed8bca0fb24c6c0a30071252e0538ad290cb219473e8cf304de38da432c86504d209c4676486599c609ac717477b8afa0d2a399c0551ee118861768ebe8b47035c701434b9d422eec2d04319839a059a108c0610a4906c62be85268037006c2be81b109de183418c826705aa08847e282910422082401d90c304ca30247b88c0720060a5c7b28667066a411c16443198afa13bc30685bf063207840ef80930c920d2c33384b700762c1c76a44b79f2618841358664869715f4168835b00762c547c0859e863318342de8b33063214aa0d8c01b0afa12dc0d8860d041e0c6426e834b073219fc3338649131a09ac332837183de098a1a5c5b50b7e1a1c33f84a916a90c660e081c520be44020d8c4f1063207840d8857d05aa3a820d8c31903c213c40d8857d1d4106c618c84dd096e0e640d881b703be13c426f819b217e0d741ad837105e23d64170834a86e3263451c84b906e227da1a5d0b102ca31946ed8e611d0235347548d9502de0d2a18cc4b7041e13c426f84b7003615f418c8a39131a12e44fb837106ce0d941768329037a073c1aa80d901da0afc2d14371867e172c10082c110ca26ac12a8f02863313c426f8609096e006c2be820b042613747b8873306c60d9c16c82d11a2204ec17581451a860d4c1b88b1916b208cc3bd836304260eec390831918410dc6105834504260dc23bdc5250b6e0c8c3eb816686e313742be85d316322d643bd84731e4e142c292838506e23afa3bdc57d0ef6167c37285890b2a3bec793894b0a162f742464d43803612dc1098f710e660d8c1b382d109e20b6426e835501d611cc6fb84fb1d7534460de8f5920fd1cce10984f10c120b9c1768329037a137454c8aa110e215f42e98b0b0e261ccc688834506ae073c30a83550b12036407685a388e6168a688c36505b20b446888d430b2a16cc79e83bb0e423d942f281cd1a8b2a844344d4381d63d940978aa1096221a2688c57d0b3e11cc0758f65025e2a844348b1908e603ac2598f650b6e3cf42924c2189622a0a25bc01b0afa088425b860d0b7a14ac59981e109ba024c33f86490cb62634138826f0cce19945d4c2d104c12cce5fc81c1038a028c782812920be017c01d8ad386f200e225bc57d096e06dc17a85c50a4d12de00d84b715a527de25c89f6896f15f47148bbb09e2149c2968ea10a163cf416883bb096e1652569c4f10afa149c296859f0b42142c79e811908e60eec25bc0eb00be12da550cc211a762fec0b98d1084430b5414a401b8442006a3a8c2bf06a908862be84ef029e18342df85c1094237bc17a83b1041e031c5998aa08037163c2be875100b2083c00d81e1036a06e426e80c70c1a19fc78685b50b8242745aa82f1095e0d641ae8413007600d45d491028037082c10780590afa006c306865704c6199426e867f14722634432825504420232421c4b9108508862be860d05da0884325866b02f61214421401b814213c400d80c701b2035c06d810b1ce2416c1b2475195a606e42be8e290b1e13c40dd82f505ee171c2dd85c505c20b743a8852b09ba2cc478d826705aa12a45aa81691a8621a4610cc21181605e46bd4c2182da05bc61046199c0a39ac63b8e991ab218646ee4d439a8634ec6a28d6500d60a6c080809f05913c6e2be8725172e042c5dd85a29e1f0b5414783651e130adc1324ad38afa163c30685bd011a196c2958b3100760d5c1ac866715a606fc86885b50b7e2bfc33f84af16a92b4e598803b1f6a3c1479e80c104c62b4a110cb310afa1834107808d00761c941104f05806e00cc7b28fb501d63bfe881803a9dfb0c8c18f81d102cd38065548eb31c013bce15d82329ddf0afc2ca4ee7977616923cac5cb0f293b8e16e870a95530b74554470b8e160c7276ec4dd09613b5e2be820f0a5932061e98c809dab2ea41984ea18b4e3a842d04ec19e223a7c7604ed38bce3a4c2e44ecd8afa083c7144ec1828a0bc275cc4b91295314e2bd8278988f314c6148c471c3d27de26089f69d6717a41f64eb18a4e1714285850d05ea3aae0a280389d3f0b7c17080389b6b0e8c6da4e9385c63a7a392c05b0e49129e25384a50b9126364c68a3898a73a4c6294ea188ae11ca74fc2e500713a762ca85a49d370af4119484f897213144274e0b8ba6382a722c06b1c893a5e2d684869b6b053c74a4bc78776142c2934a399b6a28e45e34e958fa60bd416f80389d27091c11d8c389d23053c17b4bf597ea0992741cc671d2a09047314191832206f273bc5e909020b942e44e4189de3bd401c814709390dc62f9837112952e061078294967b2e045484a2f967a28ba629ce51188e314a3b0c06d0ec128de2f18a36825704ac09685c8946f0b9418f49a3934639441228c52896f3d940de445f88be12da4d1c243049a30e225bc38b096e3b6a4c6c98d097a12fc415498d931a131c4174865897228dc26388649063268c25f8830886310c43064c1f880e307c78e4b1588b22c523bdc5d30e6e1dea513cf3b1c810e3e1c8838f144d39ce262886a9ce33d1c1b34e6f8bca172417fc50f05fd06162bf83a5030935266a480389cdb175c61f4e69873e128258bc479162e12842658e6780c20ef4674c037042930fe282857119d1146e61f851a928f13844a34e3d8ae238f2727c4c510d1391e2658b1699d3156c6744e4388fe) (q (ReplayFast.packedGroup 6 0x8fc61447699c3e092c61c476393463a0a3a2c57b0d650e0e11f82451865018e2e282e905ce0b7c170838300c600e2228cc5b0e8a347c2288c5b0e8a347c613475f822633ca3a9c17d17b11d1662d8249049608fc61b44518486309219cc32f0bfd07061ed83cf18f103760888092806313a42758a54804b11e4683401d8b061142000c3390f6a1df43cc8001003a0374050802f004a00c40e084f10efa0d1c05181bd029e04ec68a833f0f8a1f32000c00106731f8468a855b0f0d000600080dd0efa0284052875f0ee61f1c3cc80b11612075c66840018afe345405380a1005a00743b4844f089613b41c281530ea60e9c00087630e8a34545d6857101ba1dc42e587770d3a1b4c55e820105ea0b743d04001814e02843b4844b0afe113c2768753074e00740168153083e037468a80a30ebe1dcc3e687e103ae04f405b83390ab6153469c8c9907f603e46628bef00022b9a3bbc34306821dda3a9c01d005a054c06e8d150bda0284051875309ba02dc3b9476981ba34542f6846b0ea61f0c2af85590fc215fc050802d003a028c228815309ba1da405bc0b71a491dc601280a10062007401784df09ca07043b94339814e028405183390efe36f40d38cc68e8b1d1425f87708eff029c05080a3067234823b1c763097e1f3a228c4ed0762114234fc4c517990d1e1a3877e81bb1e84797802f0dbe007410a87a11e6a037436f80d3014e028400e8f1d0afa183401d835b096d037606e80d30d3d31ee2bf8c7a9c3b0a8c68c4db1865e177a694c5bb0b8a1502393c3e10e4d345670e87f2881b103468a4ccd999a36c40d18d289c3b0cb43d04d1f848a09341258e1c96132c243da4ccf8346333a662ccc51a3d3ffe64d8517194d34ee8678d3a9ffb0ca43d04b118b062c427fdc5bb05dd147623a85af0a3a3f3a7fbc5830a490fa627683b107d21b627fac57309d61aca7f9c34309ca1aca13ec27d20c5211e1a7836688c303f4120884708c13fc608e81568dd71b54375486f90de3b027f7c6d50d7d2f2e21f8aec96db03fc5e549f9869227e2519cb6d1465218e26288629fdb11c42d34fe98b2633b27f3c5930b413aee0258eba9ec33d843b285a08cdb0aec3364b27964e2d82505c02114153f9602b80ca9fc70b7c1774fe18b0a149a7eec10f03c539c61f28e989cab13b41d8849a99c7338c01c462b8692175c2aa8e250c563df2712c21f1ce1316e7128c5b186138967128241047a38e2712ce25048e39526c9c0fd049a364a083c04f020d3f6677f837900753f561a482db066d3f4e2c1852c9f9f13bc250476f88f21dba65ec1a7033a32f26ebc09d0136375a7e5c1ed062e2d926b6c04306da10946b68db981e6021269dc1030c9d34ae15c826499ab0e340734cc39986068c0ce8cd49987330c0d38db89a3f347c6544d179a2e3272692ccaf1a4a067c69d4d1f9a6a067c68f4d179a2e067c6954d11994e327465481e706d60f446884dc3834e068c6e141a583d606927e3c34917453efe17683669f6301047d84fbd849a022268dcd1b02fe05cc6ca4f5f846e08cc1878f5e9f7700f40594fb9824241027dbcd6907b635827d8c24701013ebe12285350c4d0dbe1b783c69f5700f40414fa7803e3e9a65fc09d013632fa7d3c03507793e8e0b68ca29f3f027414c82691f09364e14c82ca9587044c5614c119b2630427cec1f5056a08c27ccc7811f23014c7c7c0d91e390c660978318811f05ac0b480d7003e023a7c6c1231f030b74194805d05e13dfe57983c70d87004400b86c2860b01a403583049ee716041474f67824e05a27b0c2bd046d3d6e0e8816a9a6303f469880849e9f13a409e848c9e873dac78e4f3f8a1e151a4d6c14f1eb112b62e385bb095920be26284b9105d20d64d684bb10693cee27684529e6f0adc1aa4f3586523d62799c3410d653cc62e5834109d62dd2797c32915693c9e030894a9e37071c05181171f953c0e0828462819f019c06742c588420b1276ac0a5056a03ba760c36f07893aee1b583d1090a0e52759c10d08aa10cc754c0c50046105a750ce6105fa3aa2740c0fd010939f627186b29ce30b6c1804e3381f6077481680829c5f0eac6bf4e2d82de05b46114e0580e601c42e285b706452d7e5af80849bff160416a85a09bbb01cc03885e71ba617141934c358bce30d26edc57d1b6b0eac3f54d65857217465c8826480f3079c03c85d096570a7c5954d4d82da1d1a6a1c5711c650616276818491af138446b47f58ae21fd236cc5830db108262c282089583049c5604d1980d23f8a5e1c16f17850b0e07d82c2889b01a4716444b889a182c2254d118a721c140144bcb87ca010c0414ad982e62cdc1ed8f29179600540028ad899f7173467d4d0d80be3cf40a94cf380a2023a1ddc05f077533b608b906c9983080428f42d39982167a05cc0b905a5114605080a708a1320656a8c771902323a671ce931d65041e08380c698cb142c1d18524831303dc0c44bc7978e14b23a9c4c1098a1d4a610c5c50b6e0c82604c53f0b91301e22a847297e30edc6da42098a1a08242934bdda186150c2c982649777071c7b24b5b8bd237fa167ce49191e08f473c429385260a541678264931b084c76041c1838a07040a2898c96670b745ad4b159a1a306c68c8bf0896f199c25b8648960f0e8c23d84a095a715ec2ba8a0693ef) (ReplayFast.packedGroup 6 0x32b461b80dd195a058c64e87e9038e072c5eb8c97194a03fc37d40dd82c632740e98bd71962400c6508c2503a62f5c0ec8c9901ba32bc0fb866103ce32540ba8163193a056c1248c3c83cf400c65081d317ae1a246588163193a07441a78ca519360a9c0f38205044903768018ca103a62f5c1fe80dc8d131a240fbd0cf03ee32c40e98bd702c632741e683f919521ee63dc8ca6a00732c40e98bd703b232640b18c9d04860a6c08081f7079a32a429a8f7e840b14d465441f783a62f5c06b809283a732c40b18c9d048a400c07d8c990392071c0e58c95192e329417e901d03ee074c79480070c66081280ed00301fa328480e859b1965400e0b18c9d048a32a429a83e11efe0a9c652900304923ea404450038396074464c8173192930f617e8ca496c7182c2d34815820203f4146cc9903b22f5a124c1d1039e092464a4205810e0f8465441f78392071c64a8699192d058e0b18cd103ed058e14681631966081406b8cb1195214c461e476198b63292146c163196632545eb901d0ec220520b1cc95040a035c074828d046608c40b1852f05f232a461e8bd702e6326465181c70396325c5b18ca52006057261eccb11e3a024c0298055079a329c7ff836b18790a3606b80211e3a2f5c146876119290a360f68c9b008207d464f809d040a32640e381cb192e329419982a3051a166c6588cad07e24042146cc9f19363284146826911e9400e32c86612036433c80181e503da07d464d8c9f0dfe09a41ae8ca0a007400c1194815840a058c64c81cb194a071c64b820503ea205464f476197ae081407d817302c607b464d8041010218b47d9901f039e09265b19040840b081464a80d701d209245eb8f1d004233441184249840a32540748ca3204a0c343c0420581d2092417c820517ae1d840b9807f193240940e38b8d16c614bc654902102b9092606b80e9046200840f68f1d204a2f5a102c20501ae08b40aa8cb107ce328412487db1935081606b80e9040a08ca3b0ccb117ae03a4125824d1936328c6508781061a0c2464a876120470d7464c416381d208cc6588ca904620be429780d702c6408c5eb83e119a232541e48f2b02b5408e6588f1d1782014c6ec8fff1041058e65780e90462408c40e81631929409664d824b1961408e0748233046214bc17c8ca91962056c1ee90218cc2433c1e4501da04205cc64a81d12039408664c81cb203907de07481f70461407e658876197ae32943b08ca8a03b184c6524f899f122b667ce809d193d1d8607d83e10ec22b64155829d195a32cc2cd8ca0a0330be4118501181fe033a78fcf1d17ad348614c9011194131e60008d1f194a348463c8c9e9a3f0a741558d1e9a430a641528d1f994232cc08c845721e1089e1f082450a6a089a679cf9d193d0f9e08882af04663c7464a83e7198f32b4360c1d9186d0f9e02a8ca70a5e076464c8cb105f22b0c65783e702ea32a40ad8f2b0f150b166ba824b1936328c18690b083b31b0465487e919620b146578d1f195a3da4653836b19460e6478f8fff0042007c0ec8cf31d36331c6594cf39bb212c44a946c199620e643608c9a8fd332746908ca1195232c412182c5195e347c6568f69194e0dac1ee853505360e6464d81e70fd10b166588ac3073232b464d8ca9058a347c6795013857a3e163098cb284570034007822a95eb0274654806d196203c406d80d701b2034c57a8bd71d062c36650829904d209247c24af5995232c4078804107c2092c042863515ea1a94650829916192bd608c8cad008214bc57a8ca8a02332a408a8c9902222f5c08c8cad01e22b62804c357194940160b9816519291a0e36a8c5b0d06400e654852f07920f84658500186ae328a78bcca30f2e326a741c06f022203ba71dc19b0325387614e8f829bef0274151900c8a6f0a6c1508ca10a6e327a5aec72116b936f6651830d1929355e1e78ca700aa0f347b84d158a6a32c260ec10f16e22f5c68a8247008235d20fbc1ed03ee0bd22b0cc9f19363284146826904922402162c36b1a2a0f1428b836b0d8a1ae4162856119551b061248d248ac31b2c3608d151aae348422c8ca1183a15826bac0ff010930762988cb30a6a327415e8073219e18dc803800100da041456e8c1d17ae043c07781cb201a0a746524c3d987a0f1a6abccb3165634966508d2186ba328a68fc10f08ba12d468f83ff0125347e02a8f1e9a2b0f6c1eb83cf17ae33ce6578685194d3076297809f1956027464f8b2b19660ae460e4cd1861a328a663c531194e3ffc1e98b57187b30f42b0425b854a096a63ccf9d18b70c2465145f9813a3c5a0cac1130bf20f340ca45f98bf204041cc8c988bf30aa46338c5b0bf1319e1218cb098b714e4803904d078e005c0144c33973a327a595cc33165609341248bd719360e6461bc4fb193130ce29883d90d4230a680383c8984f32c4612c23f069e326a51cca39109f13044274c1b85de3d645f7c05d02a52cf630a85d316792f6623c84b2975b09341238e4896e713dc6bc4b099bee306c0bb8d74906b03ec81e482f905e20d2496cb731aad1f863f08d63084a32b23f0c427084232aa3e7c03703f206c41e047cd86d62d5a3e3c09d1c391f1625c892c8f87073c09c47878392071c09c477fa14e118a3bbc159089a1dce00a83c48ee31da471d8e63047a319a3b4c769048a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fc1e38ca0847f32740ca8cb31962000403780dd048608fc07784570bf232b211fccb1048632a429a81951966076464c82b9057e327c652823f1e2511360ca8cb3196200040ec8c9900de03741e3c02709f632b202ac0551e390a360ca8cb3057a2e7474d8b8d193e008464d8f1d013a32a40368cb101e20444586423fa09a1a842b44195996206542988ca8832b32c43608cad1ed22b0c657844d193a065464d823f1a2106563608cad195232c47b48ca707a60dac1e386cb1f360a342268c9d022601bc06e81951942158464f8c271e2515862349120889b15843f2828d195232c43608cad1ed2329c1e9836b078e433c089806d000203745ce8c9f054a193c40a844d194115866548cb10d8232b47b48ca707a60dac1e3900700da1624000806f002e15142b0805303da00e428785410bce42c47ce8f751942327c65288151bed15862c48545051a1b046568f69022601bc06e8dd90ac211a476a456199621b046568f691ffe0a34089800101ba1584226c46921e10a36360828d195900460ba83d7089a00443bb444d82ea0f5c2264689879e1e2a2fccca9193a0a6c0f38d571a2a3dfa29bc06d03ce07b40fa8c9b1f3e327a184c0dd061243c21e5c1731b790c263b281151932046465682b199460be41868309192a30cc652422b87ee11ca112cbd703a703ec64c88151a49009e08c8688802f00cc0e98c9d044a0aec80c81d3193a089415d8017192a14dc08d8027207602748618c9e804f00cc013422583a632740198ca5044a08ac40a8ca1055e009e013852f046508ae652811b002e3254112815d1fd6074c64e80690a6e40ec6fb8c9f056a17e2112c1d3193a0be401990130461074e00b8c9503a60bf41588ca483a7074c6508ca9079632cc29c8225002e325429b811b004e08ac81d42b183a62ab2112c017192a046c15682b1193e329417e822502b90f2e0e98ca1002e325429b811b05662bd42fc903b07960bf464c835b194917e6019809d15350f2e0e98ca105662bd400b8c950a6e046c0ac903b0bf23e8a0e9c017192a32a403485370236007c40a870317ae076464c83cb19661cec0ac864f02ea433c65781d31ee11cee019809d1a56327a1e5c815195214dc29c8c6707951c0e40a8ca90a6e1b0e12086819a2a0f2e57986c3079517e617e9008804f32a400b8c950236009c01680dd01e2079c0778cad08aa2b84655437786ae328212ec173193100a60148ca6800f09043dc8007044508967d6873a80f72f5c014cadd1961005e65485f9002e32cc15e8c9d00520ae464f81eb0a6e007c06c82b3194201ec68a822480f7090478f40298bf2005c65982bd193a01ac0978c970566328440a809b0a6e3e5200bc5f9002e328415682af193e327412e8681005214bc7898c2703ee2f5a014c25d0d0217e400b8ca1055e3274035812f192e0ac465282ad193e0ccc0f5809b0a6e432c65485390052309c5eb807b109109760978c970bf2005c65082b1194a0ab464f8333055e32740f580ed0a6e00d480d825d0ace405a00bcca9002e327440a870317ae1d84651812f192e14dc019830d06ee08d23b0c24d19611c0e2fc80d91555005e633881500d604bc64b809b0a6e403480390971f3632a429c8029002e0f2a2fccca9144a32cc814802d004e03742fc80ef01e230946528761193a04bc64b809b0a6e14e43814a258bf230946528eef0a5e40a4016802701ba17e407780f1184a32943b08c9d025e325c29b809b0e0728943815029805a17e43b0901d993a3e167418cb08bf330946528761193a17e46338aada00232822fccca9203a32b43b08c9d155a3e1464f806b025e325c04d85370bf232cc22c8cab1aae403480fd0071d8117e629b85f8a03b2ab47c28c9f01b630946528761193a14dc016863b195232cc2fcc5390bf12ab606d8c25194a1d8464e8af5155a32cc2a28c9d195214e44ac4aad83ee2f5c5568ca29f0b00cc1324c25825e325c08d8033184a3f5c7c25017a20632aa741c0dd048609146508e8317ad3e160c78333153530967c28af5025e325c3b08c9d00d6026c29b905695eb009c01680dd01e2079c077845719592a6e1328c9e8ec333443b043778a5e026c1bb8cb08ec300cc11845378a6e0a5c01982310a6e2a6c65982ab0ec12a6e29b8297023600cc57a845708b232b46548cab153608e417c8d57184a32546b2c15d1e563b02612c0330a6e0a5c54d8239159a04cc18d8317194a35946124d5787b6355c5eb4a9b95ea14bc22c8cab195214dc14b811b006603741328c9f054632941aa8a9b05f230de5708c9495eb14dc14b8027005a00cc06e80ef04ca327c1518ca504662bd478b4c098a7a302229bc027193a14dc656829b19420a9c652835b186d14de1548cb301ba115c29b5003852e03748344e8186b23262612c2a3193d0f9e7fc806903ce37dc64f862d0daa055400680151f060a9c14e8c9d19420f9c5eb8c2517390f9e0fa83e71f3930ce03481e702e630f4740862d1ff21b547d98157002a32a480b8df70a5e30ca740c1e70492020a61ec009000a01040ab8c9b0cc22e648678c258a5e405c65447e9855640323dcc2411d011a26159906c889b11341e2428d8226024a124c3f1196107de1228cb083cf03fc081828c82c70f3c55140dd81ba32b40b18c95039230da0e9c3cd07f61ee4658416381ba) (ReplayFast.packedGroup 6 0x33ca002c227192a06545eb8005193205cc04480f1002e03740038ca1195232c41f08fbd1eca18b43948c96800f000c1138c950112001c6908c9e800f003c652800d193a001c1138c95032a2f5c0028c9902e60224078801701ba07d47b28c970e22010464d827b0d19003e0448119195a003464e8007044e32540ca8bd7000a32640b980f1187a020431683e71ba100366518003054e329414d8376800f022406d80d901a640740028c9900060224069819517ae03740068ca5053a347c6508cad0562003a002c00301120454650829d194a0a6464f829b193a06545eb80050d0618b2002c089022a32846548003053a329414d8c9d183a3c5a001c00700063274002800d98b606545eb8f75204900160038227192a06545eb800d000632740148227192a0224078819517ae019c7b180050082346464d82f900f500a600b80dd01363d9464b4003800e06545eb8227192a000c006cca302e63a02001c00d011203c40148ca10c1e003404480f1032a2f5c0408003005232841138c95032a39145eb4029a002001a006c08901b603640698f84800f089c64a808901e206545eb8ca5000e328408a8c9902e600340fb8c9c801b089c64a819517ae02240038ca1022a326400690b119363e24007c19517ae42c48124007801a06545eb8007048e09040ae8c9b03da3272003c08901e206545eb8067044e3254652800f201a41347f58f830cea18b40148c9d05fa386c003825d00ee08fa014c00d032a2f5c0148041193601ee0f6808901b208c2014c00d032a2f5c033808901e2003c7c1862d01b2005c06e8f63200a32645b887810492326a007c00d194a089c64a808901b2035400b809d013e000c0078c9f195600a464d81ef1e4e329c0ae807b0c5a3f340e987811939074e17e822282bb022406c819517ae09041188c9c80f70224078819517ae005c06e81d901022dc40e94029801a089c64a8ca5032a2f5c1238029193a0bf43bc402995b200361138c95011203c406a819517ae005c17c8225193a00a404e809f001a327c65581f500f6329c7938c9b02ba32b45b88119193232840b9820482bb005c04e8c9f03ea027c655808901aa3c9c64d800d00060be41138c9503ce3284124862d1f660572124c19517ae091c11fc08901e20924042420582ae3ea47d8407b8052003400182f9044e325404480f1032a2f5c03d8ca1023204546568c9907ca05cc5cd808280f700a404e8c9f011203c40ca8bd700f618d43528cb1049a0814163407b832a01ea014c2f9011203c40ca8bd700ce3e0c806862d0cea3fac12e81e7047e00a4650425d844e3254044819517ae005c06e8b7119321c1c64b8e3b106908fe0ca8bd7011203c406a80d3002e2b340f38ca119460c1c1878239193601041238249019d08e60f68b5c83cf02240ca8bd7022a079a112c227192a329404480f1032a2f5c11281f783ee386a112c2f9044e325404480f1032a2f5c0b98c9916e20454650824119520f6c1128003001e2adc3dc42278472089c64e4239832a2f5c0fb8ca904720a9c6519003194908e604480f10d01089e00b80dd19a20592044c0891951076602183e51ae902260ca8bd7011220540ec8c9d05361b0a112c067109507660ec8089032a2f5c3b08297056a327c40a9053013a20540ca8bd700ce3e0a0ecc07301ba07646568fd1195632a40ec8cad00e632c4044819517ae037400080ef08ae32cc298829f0e0107660398089032a2f5c06e8cb1000209341f880ef044a32a45958cb30a6e116411c8cab05f236f46b28ec1000a433c31b81d8844b32c4654852f032a2f5c044824d102a2cac65984591956402c36586a51b260b3464f820584ce0bea044cca1011232c20f3c2b1193107661ed8d7483a7401464c4089832a2f5c00080890a5e089c0e98c9d06122e640ec8c9b008232a429883e11966021422c862d19561b5476041d3840a02260ca8bd7011201cc64e82450f12328c0448357032a2f5c0398c9d048a01c40e98c95002e03746528ddd1c3640148118ca2811300040ca8bd7002e2b3404482450496327464d8ca3216207b4187830703a62d746538ca915b60f2c8114089811208942a282250112000406e90f1195234a40f38cad08aa31e4655819517ae027c1f081d306e9079e0ca8bd707c2000400b8acd03ce08fc64d90b103da179c5ae8ca70d12010c86786371ae908961128c9d1732326c0ec8ca9047f06545eb83e100822b8a112c089196606545eb82a9044a32a41f0862683b306541124089800206545eb80dd004e0acc65680ef03ce0fc422c8ca91956402c04f86cb200e433c7cd863703b2089c573804119362e640448c9c844f06545eb8245049632745cc8c9a83b303740008027195a06545eb8459195632a480590cf0c6e1b2c7cd9007013e0fc40f38089193a14fc0ec82c501063254651835d04b907660ca8bd7002e2b3400280430082329c64d90b103da2d7417c8315186d02260ca8bd7002e03741228b29044e022465282f9200a0d6c64c4195832a11346504195847e07642978ca9032a32cc658800100de03743608cad08ae3da40778ca7057a0ae41e9836b193a327c12187051e2508fe0898cc683b332a46588001051a327429a81d901b2036c078811102263a0c6508cad05360f647bf41d999620a340ca8cb30002076464c806f01ba)) (q (ReplayFast.packedGroup 6 0x14c0f681a1069e0b941e6812d0022055c3a582fb1a520bc217dc74b0a5e07b4118829700da0e645978d7d1b52027c69d836e85cb07b4029837902b20bec7ce823101da0b940918417087210dc14842e586f20b9217dc1ed00a606860d0810285cb0e9c20b415986f2014c03781ed014e3da474d82bd0a7e1e047ed8e9306fd055e6d28b2f1d6900467cc81ed00a60044081cf8f046500461e6852f0206408417c8011025a0fec1cc8d3d1c2e04740b88156820700441cc8e0c8023430c1a78f91171a0f347b483fb02b20b942f3852f05f204b402981ed00de0b7478e906101a62d7408d80110f2e3d62008c103002205b40458f2b07923a2c3e38ec6845f2e342f3805303da01bc16e8f1d0832418406982910e4230242c38ef5078106862f3812d07f6014c30d822f0a82048c30585870b86143c0d042e5820601a40f68f9d04623dd43a582bd0a5e13f47758e8f1d9e3bc404e8c290fd105660968f6903da35a40b6811d05ca3e7485882311d1a3a9414b809d02020562172cf69025a35a417c834f0832342456f826705f62c3a096c3fb1ed20b9418d81550d3218843fa81291bc604b40298f1d083203646848b8d033e1d240a288068c4305d431047f58d320b9418d8f9907f60f343fa84fd1dd51fd608d82f902ae19848678103025207b43fa852f07911fd65ce8dd70fe91a6618d8f9905f20b941fd83cd03da01bc7938b7117a62f1401d8fb502ea3bcc297869896e33e640298b711e391a661e486c91e52056c34c8de496e307b403780d301b22dd45b8431b9f322dfc18d8d9b0f2e365a18dc06f062e1b44093831506362ee4069823896ff3e64037834516fe1b4409383150636034c06d8fd904712dfe1768d9696eb179c5c64b53824e1eec0b342e5a1562d4c02981ed00de0d3c7cc8f1d083237cc17c80d301b203c466f8b8d0132179c5b8811b05ca049c0968d7d1812386414f903a96e30bac5ae422f8c3607b40298123045e0d3c20c8b3384ca0a42008cd511ad635a46b08d47053a0042597c30d1f312cb62e5908c96573c5460b4b29839e04d2593cee11d12159c76c48df91be13a427388d4870f13a41c34b1d868625f2587ce8d1a1209ac7524b0d83a22c260e483628cab047c0d1865494d33ed40de46fd813a0a64806454397da449476040e789ce0e4437e80e6889f214443684c3147911262dd85c50a850876227821d089126864d08a690af626f24d0c5790aee268257dc8c70aaa21f257ac1a303112bce0798bbc827304e417f4ae989ca22c2573cd3d1c5a35f2571cf1d0809249e4918571124d0a8e15382a31c991c3e1fb8f148ba316ec2e085c70ba11c0e2e285bb0b82171c5c88bdc8bb315dc387453b822e1c0a1ecc5d90a750046081801082b705d40ad41c187b2070256ec24117112b661408f52959b014c0914ab789da39a225bcfc5096d2ab60798faa95570b547b94a9b807a36e2544c5e51e7d28960b887469313132c58e42218b0208821f3c1b507cd1d7e1fe875e92bf026465f4863821a2f2a42fc5811e1d0a4e2c0829290bb01d45e1485b9c9e2a0a425c0fd15d121262ac895e906b15fc5df410982122bb20a1c1090285205602e8f548feb08d411982f9052e34623e6c26b1f751ee615c8af68f170f4c3e647438b721d0a3c4c4690afa1644631477989c60e4425c8b26890f11d42e18e21090d17762ee8e248eef0b642be8fec8ec307bc695473b89de1dba394c15509651c461d6849e8e1f139c67b42278b9e089a383c5e50d691c162e58b748e07115c0064701876216ca29dc5070a7509e61a180b109d63c0413c46dd8af63fca365c3a71afd1b0e6f48d8302e630e22fec32f05de16ec2fe46c18a06039a35ac47909511a8616e8e008d1b0b6c3874689898a2c2a341cf4706c90b8e2e282e505c61ebc6bf4681874e3f4a33ac34306822622337c5cf1659183e63a842318e517e62fc860f127918fe010803302a5189e01980371b822c441df460f972a17e41c589308c07052c0a282fe8bf3180c5ca456b821203222b4d1030895158602e8059038514de0968c04866f15ac35a8336889b0b745998d48871b15cc1c6854f08561b743fa442999be109470343e782120f2e02b80c4878f15cc2ac838d0a0a10a466a415d8c16057459782f487673a7c77f85c8870715ec2bb89b086ef00cc00f821486eb014c7b8430f868202ba184cb050a510b1e2768f4a858b15dc2b88a62856b2a24545424b849639ec725823d1925092e1c18c450496389a158c58115f50a365d2852881cf0e44073406587660192134c5091bcd09767c08f2e849b08340a582f4849316b42748b0e844f13a4113423f89d22312113c13d161d088e2628222844b12e44314007800e33d4672826919dd088e25d8a74840b071c7ee41f790da12e442f41f590b612e442e41e781d208ca0ecc2d506c1074e03982388333346c584419588f239520aec3a3076e126474a40dd868615ec05884eb18a903561d5849f0b8635fa044c25505b60d2419f833680f716ec2dc814f1f9e0bd41c28cc080ef0954747404189b61272014cf69069e169a00bc4e114f5003e2e285b7063d003615f8b7e801303e4211818b0cde3f5c0cc863f081e002405a4007800e39fc1378e38800f09c41358e30800b3cd48584003800a0be40068c9d044e325400180891a42) (ReplayFast.packedGroup 6 0x16c144481589de127423e854e80e301c45f38421084e2f922a7c54f0385073e0e78da0826f18fc17a410b82160322005c00b026d056e005815a8207002c0814133801604ca403c00b102914ee005853a8613002c18442e380160b8a313c00b0c4d14de005853685ff002c17f47f5801639ba301c00b0c050576005815c8767002c1d9444d80161132341c00b0d051fbe0058fd08fd3002c5ae40278016009a006c00b00191f8e0058ed28fbf002c58240638016018a3eec00b1fd11f660058cec8fab002c78d47c780163ac23dfc00b13191a8600586a08f63002c72047af80163a7a3d3c00b17e11e360058e948f0b002c7494465801611923bcc00b16211d6e00587ae85af002c16b475580162bc23a4c00b1e8d1d0e0058f1081df002c0774039801600e234cc00b1de919e60058ef88cbf0cfc057465586163d6a320c5d916c118a62eb80ae8c4308847d082908c37156c2a689328c1f17643c6454f977607120f4c04704de07a405986410dfd133e005814b1d5510c6093816680e3183c5f0400b80e20cbc00587bf00e2133c3ea407386d60e52038c7850fde01c421887d480e32fe4039807106521d0c18e8e05186a2aa41a287df0eb613143ec85551df6162c3ee4315862a0bd22a4c14f1602171c7e7453f829e2c042e3849c8a7b2d2c1b144a3a0823ca459b44318f4e30043d880730c5634043f1440d82a63cd21bfc15305e90dbe60582fd18d90c6e0db8b42862b171c25043118182161c14a43078aee1de217dcea11b290b960a787551f9d091e1238c40857b0cfc1a088a08433086415e8a950aba293215ec5570aa2292210cc93712c6153c4b341c18382323410c8ee8856f17142dd85c10b8e151c6fa8d28850301845644253867e0d044484239856e17420e0c6790382320a117c96b0686228a111c583076213b42a441f789de128a0dec5b70b72134458941a19da23b2c2b38e84831314340f6852682eb108c376415982b210320adc0a3170d056666681a7033a32ea008c01106e9040e2f484af1e2a16fc2e38102827310a470841379dea1282081cb5b19c5022e11181f680df10bc218401180223e6418a8b2f00a63c7406c8b8d01a60d3c0f6806f05e2049c5a9803920c2390a008cf99065a3e64081830700a63c7406c8b8d0226034c1a781ed00de41840c4801100a63c74089806f069e3e6406980d9171a040c183808b03da41841ff8175026e0562045cf9902060c1c0298f1d01b22e3408980d3069e00440f6806f0116418460483ff1dea04e40acc0391c86135a09cc01100a63c7408980d9171a022c1ff80d303da01bc1a790611f32040c1838c091dea0bb40998e7709ad04ce2e18138820b181c861829082073e640298f1d01b22e3408980d3069e00440f6806f011641841ff82dd18123bd4178853709ad022e0298f1d02260d3c2d2401180a601bc7b4801100020d3c7cc8f1d01b22e342f382dd20c208e40ad8f9905ba0bc4008800100a63c7406c8b8d020a022c0998f990bce01bc16e834f20c208e420c839907f63da43cb81a1002200040298f1d01b22e340828f9900de07b41a7906108320fec0ac82650205068608d85a5181204dc0d084fd016e35c465b80091b4d06865b98d7a83133bd40bacc090b4904ce1fd801107320d3c7cc805305ba418409981751ed20bc43cb8c1082eb3e640298f1d01b22e342f3834f00023da4037823902b704ac29e85a48267014c0f68f1d01b209947cc80531e3a036c1a28fd901b22e342f38011000201bc16e823907f60d3c20c8155020614f4096c12b1e69040e2f38d290c36150419082390246170c176876d093a0a442c380d08117040c1fd8f69079a014c1cc834f1f323c7420c82f901e204cc082812d02b605d4045816d174e094a0bac11d1b7e38246f88cdb1bfa068c0c48d651bda2fcc707415b80a63c743cb8f6a825b35bc6d58cb51af205ec0964133873210640de8f9905f23da40f6805300de348c69c8003033e04cc6878b2f1a9504ce6ae8d6702aa04840ba8d65100e358c3a484811295040e1fd8f69079a04140998d0f1ace3574081852f07323e6469c82f92042056a081c1ed00a6040a099c133020a0fec7b4805307320d3c7cc8f1d083235e47098cdb1be20be47ac80f100d205c404c87971fe237f47f5829d201904ce0998acd03da01bc00880010f5e04dc1ce852100a60d3c7cc8f1d01b2036c5c685e70c3608bc1d94133802200047b4805300de3e640998345069e3c7406c80db171a3f642f385a50a7a0b740d041339f320be413381051ed204cc1a784191b162b7c67841339f320be4082801100023da41e682c1026605641178d991d8a3b2408e8d64845f07b474d853d0a7e014c037831120c206862e48137047104ce7b48bae820b07b459781a080233da40088105026636b20d0cf5905e208c43a582bd1a5104ce7b48b2f1d7904b60ce811f01ea01147d24105802204b41fd805303da01bc1a781a11d360af429f8781020a048c133822f05020b741cc8f1d20c202947ac8b5d181203c459781371a2636bc6b98cb91afa01140bd8654820b430c099810482af197c362413380a6034c78e4105873a068415e878103da3a6c29e834f05ca00440ab805300de1ebc0828fcb026600ec76941059d3614bc03683cd1b5236346c4809f06de041414c86288343))) (q (q (ReplayFast.packedGroup 6 0xec47fb4a3f8aea02ba440c93909d622024c6c4e710fd1c3e2c28b808a4b142c33e4317803e0edc171831688b724ac2aa8a2886a7292c2ba899085c7319400085250b8616f42db898c83131acc7fa85751331051e0a38fce81cb1c3c2d2400f88b615f4000835301ca17b422d8189001d0abe0008a3e831315f4000877704ba0ca479a8f2f04160abc0c484d705c628fe3ad87df0a490b8e0008127183e28fc18e41899e5e082c194825d0eee0004171857d0bd206245788f1d0eb628fc2014a6f93f6138427185551271290637286b3091a26aa365c2250aaa11d625c84c5103503962f6845b001e1b2c00082e30afa1fac6ed85e71b9a0e141ce88c10e8636dc58f84d7011619fc5ac847501c924be0c383c29183004460c40e596161c540728a6e8d971b2c28585b70d022f7c00082e30afa06243a1489181864294773418986523cd409381888d0f22442bd88c0891f22742bd88d0881b123c2e4400f88b615f4000800f06a731947978f3502921d0a007c329001d0c2e22e83c2825b0d7479687090785003e00785ed08b6006c0968f3d1e5e0184206412d88b617b400d812d001e1a1c2be85250b8a16dc2868af106a6290418546878afa0ed46bf82dd1e7a306a313c34506ae2fdc70543b58b8a2a1218bc0010a5a149c1db87de832b049c17a415f82be15542af885482bf205c2a98822801f0ca422d8687159a04b40ca8001001e0e840af8f35024e1d0a0afc00108b6003c1d083b50f0a1ccc2be8ae10a4e1de431385b702be2bc41a8831703a61dc41b9892e95e30c7c11982d106c1003e2be8fd30a4a1434157800f06a6059c0938f3495c30ec459f8e54959b04b40ca88510d0e116c194857d04ba0b747b881890cfe16dc3068d7f08762b261b98a3a950b16dc0c441958d0e17b422d8195147215f40008ac902c22a141ba867f0d431d0c28586a0959315f40008f151afe149c399867f0d412a56670859e8ad315a466e844a950b000429683a10ef129062f4832905ba306c0b081888d0f17b422d857d0002137463283b10446149433ec50d10a5134e7b48687078511365a1800105f337fc158853b03b10626191818906410abe7798b9906c108b61578f5e83a711bc23380ee83130624779412d8bda116c2d98dcd00c214242f3852f0afa0be400081d3025a11346328547045a004452080391aee3f7c7ec867d02360c5c33b8ae10c99113609685b31b9a01842f3857d00022c6479e84d316aa3064008867f089904b62d98dcd00c214242f3800107620e842698b550a8e08b400880390cfe04b252ac2b108762c920e9c5b31b9a018428485e70afa000454a81d314aa319423c87e31fb20d4c3a48a430b4e044c08684b694ab179c58c8a4989ba12a20e9c5b31b9a0ec426e8a3903a60dd433f41d3800216cc6e6806107421e1428485e716b239dc0e9898e88131eb40838408948f139c46849fb89c2138c52a48618972218216bc0010b020b5c2d3487390e615342ad84c5104521ce26288728fbb24fc38f4739806e008c10a471789d6294a22dc9fb068a116c2c487dd0bda25644398b3d0e721c5c34449598a9a156c4ac48739042155443949fb865227ea4a9c9530aaa2a124fdc1d913f5116e52383531bfe1f74000861b147e167c2d2857f0e9209747978215006e106c22d4a479bfe27ee1948f2f1e6a291c1b18f8d0bd2259e560831c927f15342ad893189c624fa3bac4cb08f21dd472344ab899611e42554849844a15542a684c51041186e424861b1092259c498491993f62462523c2dd06523cbc7c6831e8fbb1f741a9832903b2291a3eeca49148e00046ff87dd06522d0a54ac5910a8129c62c485910b26382c3a480ef068a3642524c2b1148f0004797825d06ee3e3417f8dd2948700043a48fe701dd21ae262886b0ab6207251fc35306a228fa388c1e1037d18262e48609093904ce2e187110265290634c87e2947f11a423880ee946729f42ad8950928b12e44a2855b14e10a4e010829289ff075427f4293841a0bd402b829286170b7418590db02cd214e0a88852946321ec2ad88b893f7156449147c58bda27ec519855b0f8927ee2af8559097a25224e6c60b0b41263e2e18dd2931b201c250496b8b221512463c3291359214e0a480388f8308b46e9471f89c61384529468d824e0c8a29bc5371a0d11fe23f87f48a3b04a40a944f5918e0d0c4c8446d83b62912224c1cb071f3ddc0f141db83b627341c784c510a50e3e58587150e3a1ba446289fb0692382c2c48a3f10a613940eb896a860b16242a242c9868633ea0edc1db059213bc25a8b7710a10b264e689fb147e0d24585871305b61a9c2e98301042e382c38a85890dee174c2e58a430a0a162c3468a410ae2053c28e820108922c020edca39139a27ec1a48e0b0b120b6c38f8b0b0e3a1ba438a86e5147e076c26f84f108da28c4429838f02da12320edc4dd0692382c58587130d4e175c16d830105520c1438a898d09ea214c3e088c303b6263c164858105aa2e7c306498d8692382c2c48b0b0e3a1ba438a846d88da25ae46184ff131e11745bc48c3867e33ea11fc23f12d6230a354c5db0d661aa439b83010606185410b81550b122caa4b5c4e91461259e2aa8a4692c711e43fa494b9192131440048a389ca138c460431589420c5423e847b041a081c01c48a1838a) (ReplayFast.packedGroup 6 0x4b415b85e503b603240008cc90b3e189c2c88a71066200ec27a83771c561e043f485110a8d13d62f2800105ea180c0a587bb0a6e151c3e7840288a7003c25a89450eb2114a255ca33019212ac11185d7001e04b42f9871d0dd211a422e80010ab217940ed84f50abe181c2cb85410a8a170c33684ff06c9157e521862703be0d9227ac59b19ae1502111c223067e13d2255c001001e03242ac8409133604b42e586b30e2a12ac2af869f0c51156606c80d701b607841aa86828957003c2af85d70be612d44a285e50e4e003c23884538bca12a42e186790a8e00843e78ae2881315fc064812d08d6003c6648c7b0e621644785840906ae3bfc01b823121d110262e082ef069e0232182c4e50811032609680c9060a376c229847d99fa156c1c7c4e309ca21fa182c8d7019109e627484e7119d076e00082b705de0bc41bb805d02460bfc2a340c9819204b46ed8bdf1b9a16cc1d7857d001e082c4e78353025a1ddc2f68f1d0116135c33f818789e62c920afc2ef107a0bc2099c15f0446061c2ba847c819303240ed80c902660c1451885d7015e12d42e586b30e2a0b6c1a486a904f10c1668288ec84f31f4443441db9462246419f855b113504ce00788790ab622b2064c84f04f2032409686dd08a6266c30485d7001e172c35980af0e6e12d40ed838f06ee0bb4173830506ca3cb42098331007612d40008197026600944354305868a3dd41828614871f1f4c2ac815105d204ec4cd85cb0d6e19c435987150bae02bc35186af09560d940ea90ab071e06aa255c12d1f2e12ac43546af8bae02bc25a85cb11450e3e357884101623f5412a8a6284f303241b083670396003c1c740c9825a1b742298609001e0b64064883311020d741ab82c1133609e43e985d70b9602bc2ac84b502a2422c17488871147204c16d83490d52393a443c5cb0d461abc359871510823f541a4826f09f2334a420c001108202c4324896310d520ce160820104f3266c2e586b30d3a1c5430b82790fa220ca13cc5cb04f209d442082551282156c53348418fa22102440c2b705dd1b7636e884f86860d04409483d86ee2fba409c8f50ab6260a36ec609025a1b744cd846b0e6231ec16c85890d3e1f1209bc2df026d1f167058349124e156c50b46dd8c12175c00786dd015e12d44a287598bca1c9e25485c30e03377c33c46dd801e02bc25a89450bca0adc17a84a90c7e19e236bc4b5128a179478a85468d3f12d460f460982be088c2ba83430b961acc38a855f801e157c2ad86891079157e34f88128ab3003c15b82f489eb003c484855b1389114e2bf846b0e6231ec27683a5030a0b642c8910308a6008c061447d89722f3222dc00f1a4e2762204c4e3114d0ede1db89d709d622a21dbc4e909ce229a1d8c88109d226321a9c5e51831088e00789750ab623ca104c46b074a0ffa0edc73f0811061e0078e3f13c1057e00789f30ab6245a096c12d0bda0edc1d881db025a08242e58afb030e116c111855511ee1b7438a87d102bd088e09683b1030e076c22d8afb0412172c4c886dd0e2a1f4442a41db801e04b410483b103b6088c1a985d50aaa08fc47b8afb0c123ae41a18a3e86a708fc4e8835309ea28d42eb84b9015d0ec6096820908fa17b41db42098002160430d820f04123f846e485bd0b8a142c591805f10a629545e342e38bae27a2111c4ed0afe0ec41118dc902920b8a2a9c57b0ae626fa23ec5530abe04b423e89030686221a23ec47d0bae04b42ac447d8aa6157c096847c8c1304b449a8555149506262e585f303121c522acc5530abe25944818759110d11f60078914876f006c30d41db825a186a0c3c00f121615544e8412d801e17b409681871d9a076a185c4ef029e2c1c29f849d08fa1d0a0c3c1870ab216cc1db80011b9a082c34c857d18ca214c3d7812d0e021b5c10083850bda006c284800f0616228c2eb8609015e094c4274609896a113c2f28608861717b400d85cb06151b5e36b898b0ae6264a36bc5750af628aa185c9d312da22944e4857504f21b5c160830a8ab304b44a444c787460b7c429412d825a3b3426343e38e4e2b5c63883e318fd14860868a58898f04b42ac855f1042244c2638acc89a712dc1b2412d89821f140c385b3076e15f46328509150a37342f680010036003c10587af09a6214c6bb82f1025a189c6e685b30afa0d9401d860d092614842cd83728f8b13042ac855f12263bdc7a487c4909f25e41298343115d14862d084bda16215120c3c84f001e14842be8dcd0416273c25e81870a8a16244e589f91c15061e00785210afa373410589cf0b66134c28480010bca2584544896b056e1d0c88184810b9219740c382430ccd12f62908ecd097a157c2908dcd0b66003c1b885cb09a6243c4a688fb123a0d2412a82db0cca2e4c26f8b24897b157c25e8960939f42c47f3823092c314842d985ed003615f44b082d51bfe0ac42c9886317ea0a424b0c00f122214842f6801b11ae256c2eb8921123202bc2ba88fe92330d0419f88768f8b24044b08089123114863e2800f0bda076c4e789130abe1484566cdff0b12382c1a48922939f003c2f6855903b5252600785ed03b5244e00789130abe273a290c00f0bda076c2af8559123214844a489610d362402290c00f12161564489440d8a4210321d0c3a11fed04ae0958152950b)) (q (ReplayFast.packedGroup 6 0x1ccc17a85c7093d143e2e2850f0a221cde42982f081db03b481a472785de0bc402e8f188ce30eac1348db51bb2182c17686708e3b0e44245471789c62982374c89509d6265a36ec99909d6226236bcae909d622da338c20b00151466270867089171bdc37285190b5e122a365c58f18711abe2ba87948d5315cc4bd46a398c231a42b38c488c4f0e843a1862680cb0194178469f8aea15cc41644c189822002341c57517a900962848024895716ec26e84aa8cfb0b943b583a30c110f6610f83d885033a440a7828105c919e627287948ce3138c52b466d9442190450346538ba20bd230dc5bb095516163be85850a4e171430d408f9b5e05ac7b3808f039235ac64781791c2d186e6f787c687d315d47f9401d8db200741f4452595a6261a1f4c52507d101962e380648c1f12e430742198c360862314c0f30f99189e1d087788b2316446ce44cf8ed6133a185c76b061514fe277853e8743142c1d0407980ce3d8a031c5c700c501ae03580788b53019c5af42498b5209222b2c29f0ac918861f08fae8c2b040470e46098f7e114a2f9c5f306822c722f9c8b3067e22522ccc59906860cfc45e45a5868222322ccc9870682227a2c8c76b0f4d157e50484bf108913d62e382e909e91556390805f0781154e3b5845b8a92116c580454d84020bb4697851e8a6f139447244f5956e019616f885300ca1eba274cde51ad6385c3298c8e891f03543824471880a2a741ff444d923221ec1a188f487330e644234409881222e41a1898288130cfc1a0889a875b315c2e4431789de1532171c4e109c624e216bc28516a10abe0b58f5b16110a4e265870684d3084c13441338972131441d4031826600c452341898312237427388d2831313a42758a56825b2214275893c81ab04b4000802903120354277814f062a0eb41cd878d040e1ec4147c3f7056109e62658b1a84db0eac6e44189831204b401481cf88d60ac20c4c02905620624014812d08ba11a45378dff0ba63bbc36585f322161c740ea8bce831300a409681cf00520ac40148ecd01aa1604096800f000211c416a8dff089a290c2c981df0312442c31d86d70abd035609680d508e200a406d80d705ad0356014812d01aa073e23482b0832334ac14841899f3a08c4103828e81ab00a40c4800101aa37fa0c4c029025a003c15b858105aa37fc158859308d60a4c0628620830b345c65e8ccf1b65051e13c8188817b17541714029825a00a40c280bd0afa00042778e2f07560c5c2e181470fbd02f60c28029017a174c0968001039e088c6f786cb14de1ddc063848f015e10240c8858904da15542a94191800215f41118def0f8e082c15780350f7e167c2d0846906ba06443a4426d84da382a204c00f0812271c19f8976891f123c27a85550aa6162c29b45539c160d2449044f58aa626642ba8a6a891f003c24784098aaa2442111c5c505be0b84104c75b1afd073e0c280290e5e04b20c2c12d0812061425a82090052003c00084f4830b00a420480bd025a06140e784ef025a15041a482db0446254c2a6c14f1c8d088e2e5854d0ab624fc4818b9312c9073e2e9899b0446073c05744098052003c05e85d3025a2124204899b0fba2c2c057871304461a9c2a0833f05b60d241808e0b0a66240c2ad89b88a831504491854d124915062ad8555143d10262bf846b0e623c2c169859f01d611645a5803a83131c5c46c41338062236a06ac5951dde03a42044029805202f40968133096a21cc000857d1c5e319433e80d4826704cc09680291c5e14342de857d18ca02f42e98001030a2c9426f818910a6262423e85551232247a23ec47d113a0d044c2447d86860cfc45d4133817a04cc09680bd0052061423e85d3031106162bf846b152a0612225c4b913c506265e6844b0aaa13fc0c48537928215ec48244ff90fe15cc444448f8aa6276a1bfc059112103262628860805300a405e86ca805304b4064837f0afa00a4279860c8897123c2a9818914d510260f18682805315f42de81b11afe0e7401485bd0cfe35fc20d83f7125d0dfe05e80c91196266c5e68133881204cc705421d806e00d4011821506fd04ce4ac82b4819302f4096857f08d61cc42cf82d305b2162422c821d09be032434083a7214a112a064ce0b08120324099440984460d245188343102503263e28bcc817b003c09680c9017a000420484b5041213d60a7855903ee2e5c40a44cf829e0b94178845b875a0e6c3d744098ba6102409680c9017a376c277814f1c8e266c26780af08b627da267c9af067e247c2ad8a7c88b7073c2eb85f30e2a1ac47ea8d5f04aa26ba0e7c4e308b502f605e812d17be133a05ec1cf1b6e032405e8945096a15fc7868bfe817b02f4267cdb7039d02f6000800f019215640e784df025a17b42bf8c7b0e623c347a285910e92077c30684cf09ae19fc78e80bd201d133e2da8547097a1a441ab80371dfd12f658684b28957171c254445385de0bdc0a587ae8663133c17a41db899e1ebc17841cf88120324096800f000215640e7857d0f1216cc6e68a43073a2e5c0ef819184161d0c2678190839f0324204812d001e17b4000855908a612ac0e784d7183d073e007812d019200042f281db0662181c30584f505da12f4538859903be073c1b244bd897a169227ac00f056e000417a84f50c0629c46154331801e) (q (ReplayFast.packedGroup 6 0x86047832f09b615740108061011e0bb40028239093a16fc23d82c7164a0ef211ccac9000a023c0108329065e0bb4276844f0b4605ac3918d4482bb114400388fe8043001404783290aba0cbc26d844f0cfe0b1c010815d164a183459c87ad02d21a8c33f8597154e151410c823c82d308e4132415d800a023c7fe855d065e113c26d867f058e0ca43e981690c1612640ae82f508da0dcc22784db0b460adc3918f6104322a84167881c8abb023c197844f011e0cbc26d8c81147514d62df847b00c20b1c1de45339aee00ec7e28f7914b113662cc8e3d081100861638021006e282c056849916490c2649588f7126e21f427583430e0908f66858ea71c92323c1388bad11f905660ac823d03090a3614681510611124660682fd1885023e3bc808e8747086475f4135826a30e217bd0a520ed023e17c8005011e3cbc17782f70b8202ac1638533092e131c24c85fd08da0dcc55384d906cd023e002808f09b6113c33f82c705f214cc0308e67164a082c1d1849909223cd40554533811e136c18e408f8bfe00142fd85b50b760b1c1788497092a183404781c11475023e2ce808f09b33cb4384431d867228ec18e8c8089231ebc39b42f985f22d0a18ec8510f110abe63b8be9084e322a0bbce6102ee360a131d011019e03cc67c4245848a14cc29a8eb6848b396c2988e6483330dd40498f2f01b2035c16c810f17a104d672d83db1cbd023e1978366800b0014047858f044204dc3bc89ef01260cbc17a80d705b2043c26c8b55026a098c05b8865112d023e047800505f613645aa867f055e06642be83c3048a14b20ccc0051e5e04dc17d808f04720abc2288b5509b211b40cc800505f63cbc23684d916aa19fc18e83b906ab15fc66c431d800a0bec26c8b5519010abe002808f06ba0c742be879c84731ec4118408f800a3cbc09b826505f62d5426c885f04c608e423682af063a023c0ccc5a70afe0ee42fc8354811f001417d84d916aa066409b885f04720c741b2865504c619fc24883b9011e3d2a248c00505f613645aa8f2f026e217c11c86ee863b001417d8f2f063908e600282fb09b22d5433f8f2f0afa14b40d88b250b8a142c26f82f507763d9c21d8373047228f40148e17191e05cc6d7431d96aa1364236831d06e50d5676f8edb07e231da18ec67f154e1f1c64042af859e15740148a23152e26f443a825500fe313a0ccc13710be3cbc13282fb055e1dc40cc8ebf0052209a17dc32f1ff617ea132c69116ca0d92123c2471a6e30bc1208e36848f394c1238e22847f25b44ca89910c5625e210ec2e900be08741df408f90c610ec4328d0d05ea2a8459480b70ff901de0478722800b0dd400284d5067208fc194835d00ee0f0c3514077847e0b9c1768ffd000a01dc26a833916aa19fc13282fb042635fc39185c30f0e1f7a17dc00500ee135419c8b550cfe08fc1328c8105230ca4236426580c21864122cb250e4610ec2d1423f80ee135419c823f04ca15f41224265847e0abc002807709aa0ce45aa867f0b4e0d6c122821309220c7417d837313aa00a475f424582be0b74351423f80ee135419c8b55048a15f42bf815f077208fa122c005022e0abc03b84d506722d5433f860d0e4603a40e585a315ee0d8421d826504263fdc2488c2105f63204485824513a509965aa815f047f0b743774077800a0b541588207041a0be419784d916aa19fc59c87bd0f6209943b640058f4601dc19784d916aa00141b2865515420a441aa8373047d0d563d18077065e13645aa800506ca1954550829106aa08fc64080610f2e186211fc23f04711e5e2be85a1057e115c2ca4355800a0d943d18077065e13645aa87970caa2a84148867f1e6a0d5430685970a890d5626c8b5509be273411c82bf06aa168c21d8c8085230d9433f82b1040e08342c08b391e120a442208c4c8d5f3c241aa8291011f11042d1400580ee0cbc5aa84d90f463cd4002806104261bba002c00505aa01dc1978b5509b21e8c79a86af15420554047802906e628f2357c00505aa01dc19784d916aa19fc3578b2509be0dcc11c46af80ee00143d1832f09b23cd4351c37308d9001603b87a3000a0cbc26c8b550cfe0b9c79a8aa70d5e1a8a3e7c02911911f3640b885510b220fc31588368d47137c16a84d916aa19fc3518c81147a08e4014808f02aa2a82351c5eb0d4508e642c802904711abe2cd85448537159c1b1829b01010d8e7388ea28473215c400882b10b20d0c35740778f460abc5a18b1506ce0d8c17890a504722ca42dd85fb09b22d5405b880f101a1ffc3fe802900ed1e8e17684d5055e066443446ef990211b217cc6df05f11a8e21d8aba848b2a9c2cd842f0dde1e8c12286a2885f10bc60347bf8f7e31023e3c43b07711f1602e81f10b92201c28582148f7f39ac1f28e74859710bc61642a9843e28a2040c0fd04820b2c87f808085430a8415482a71d0d1eee05e8af88c3333a41df4023806a008c0a943ad82760ba41d6438b816e186440088050716200a3d8c0d901d2078a3d3c7a7164e0f543c642af855e0b743934567807e00f400143e3989e32442b38c8683830f8c0e047a7991231442b38c928e032b5475745b98b8616e4380478d9dda3b942b38e8a80cb125c1cf80648f13130c43640ad865202b43c6477993de0dd417b47598b062a923a1c9ef06ea) (ReplayFast.packedGroup 6 0xca4852835d065e232c51c824705aa12c454c815a83cb00140f282438c360bd20f2c01d065e0ca40e983b909322a9c35141d3865e0ca4123846c834b1c5438d86970d16093c0d28231068602c462941a59322087c4b6419d963613ca0adc0b7115e1a1c46482531799056646788d31126235473688a6810305645ed4077818627244fa8a2d0c5628a201bc44d006d01965ed806509860792032c3e3034900761978329000a0074176806500ee16f43fb86470cce192c321808106b200ec322815b041e2c847fb83711662199457a864882b719dc321860708da0f4c2d384150cd5020606a86670fee191c32b8365033a3dd444582430cb901de032801d05da3ff4197800504b601dc109820b041e2c8420e87b109ba0f0c0e9843b03923c547fb407784b60d64032801d05da0cbc194857f0b4e183416387b11e5a11bc21d807709ba28e43c08f2102b611b414680d5057e159c1f58d9f1ab23a647358ec302de0a74040428d991e3a9c7678e791b5e379407e86fa84b7019400e82ed05ce3ff4002825b0b06189c240828c857f2fec62c8c410486209c4a7813d11150a36146836484b7096c1b242af9c2a0f6c706417382e62b9a154cc6f181a2ff45f58c2309222b7a0b9c17902e6344a12dc065065e096c14dc2c709b900865fe80211845096e00e806505da0b9c7fe800504b612041bb8587051b169c2d0846f08ce0afc31d87c301dd096e1978065000a00741768dbb147215fc2d3860d0882096a0d2cbfb182631046278be9034a31b212dcf97032e2a8405b8808848f320456a8f390e01090652589d3149e18ac4fe423b800638b465c423185522722065c753198a06140018c3b0a7202c45144065803a0bb41978329019608c4796870907863cb438487b114721374158806484630cbc06584dd14720074176832904621d2c3bd82191c2e323c6b58ea71cf205e42304231865e032c26e8a390cfe00741738ffd000a08c4109820b047314240ae4231865e032c26e8a390cfe0074176832904620d9410382b11bfe160459c85930d5d08c66358377077228e426e83651eea3e5c5508b850715032e0658f2d0e120f0c118801d01963cb438482ed000a0ac458b860b05a508c600e832901963cb4384800505da0b9c15884791e5a0d643d8878115123bfc01287091cce091a0f2c4c1101d032e00e800505ce079410782130196134c012877a83d7155c47841e5803a0bb400281e503d616041a541eb962e182c1a541e5800a00741738ffd065217940f28fa71cce282c29987e883cb0074176800508f208e20f0c1eb04b505a649b806b111501961dc878106b20ddc39c856b0826105c0b4846d0f7e0194120836280d733145ed83d51986000c035819f1a3905a662082af17f60dbc4538839027a275a032c0650f7e05a414d885d02de04444864169855e0dbc486415d87da11fc01c407d823a01f2088c7e1125a3552061c8f7061215ec495406b9a660f5469a40378f2a222a010cc150d2a303200ec32f004200dc00e84dd147219fc2c1832f003a13740028be30a5615fc306843b0b4d00de19780211ffa00dc17a84f509ba0ca4170800500d60d9420984ac80d713740884037806e017c0358153006a0efa035c037004201ac1ac8f2d1fb20b1a035c021006e017c061403786520cbc01b804d89ba28e4377403785d200847fe8329000a1f4c0a8815d06b21ec47968631006e0b1c56586470cd63bfc32d86670c9a191432e833502420da4026823b05fa01aa0aec02102a2030e1b28329058e1fdc32d8f790cce12dc0768335018640c4821841110be0afc2ca8f9d03ca14bc756865c80430cbc194802105ea171c16f81e109ba08c43d88f2d0e1205a412381090442097c228822102b9091e5b184a084630d940028021065e078411884dc82bb057406a895c84731284194823906c908c617a82e11f2e08c211cc60b0b4e27342d18750846316ec5ec41e18652001401082f50b760b842e3811106ca104c25741118b76171c7cb84ae80433ff41978329000a0ba401083590f623cb4384811109ba05443e9803708f2078201bc231046e00dc77f896283c33a742f28a8905fe0eca088c0211e5a1c241f383290f620d641978111147204dc6868169048e0784387825f10ca23ec47c845f11ed078612385f918ee340c5138edb1d863a64735806701320a9c7c3411180423cb438487b1022106fe24d860b0a55044600287071d390086194836500423de41e54021865e008426e81510fa61254002847915fe0d941748ffd096e18343fa8111051a0864228856f06ca088418482210382114422e81bf0ff6208441288231032204427580b1071906fe22881bf1f26001a0dfc877120223e4482890709d6075c21483c680430084002411185763d7a010c36521a212c2002c021000a27bc7b880930b1e007c0f0811114d20d92032cdab16d2302a010c0050472136c19780210cfa1782010c021000a08e426d84d5047a0cbc3b5814f1d2201941788e670b822ce2056c14f09de06fc3b582c7073e01945a68f05042a02b211cc339047108f627784f1077108e601080050472006c11e814f0a7e14d424e423d800a006c0108b55077219fc7a542398042001427784f100360ee2047c9cd06ce14ec1b04021863a001426d832f05ca1352002c005011e0cbc01084db0e85))))) (q (q (q (ReplayFast.packedGroup 6 0x2f401484d90f75010667f807119f9002e105821300161a641d58040804b16ac012407d8baa175c22540798706297a03bc57f08d60e9479d407199961c5a035c39b10a5018e2a780c701ae3d92026c04d0aee15e44cb404d934e15ec52940478af215dc4cc402f8b8a171c26381be804b173437c401d92ce0d7a002ca21067e26ea001c199000a009400e8003135a00bc1968046805f009400e802f065a006a017c003003a009479a80631e5e0974017804c80c70c6c59c404d803a009479a8145000a17a416e825d1e5e000c0268bab02461f142528322809b009400285e904ba0b7400e8003135a3cd40a28f2f1472137409187c5131e0e8a017c02f0429009600e8003000a00942e082f1029e1e4c023c4dd00c5009600e8003004a2ce416a8b4303b206e43b681df1e6d00de2298207041a076a012c01d0006001401287930035009600e8003000a00dc023802505e2052c30c87930099009600185bb0b8e011c0128004808f00740018280806f007400180051d220bbc2e385bb004b17ec524401d8006023400180050f260072010c2bd0cea22fa00ec01d000600140128003003a008417580370009009625582f08043001425582ee803b0b1c00e80030f26001200ec003000a007416a82d900423cbc79a825d05ba17a401284dd0e4e3c5409540258bd20b7423c814903e21f1410a80e10afa009423982d28043007416c8003004203ac3a7802101d62d2c00e403789ba1c9c2584021803a0b5405580210006001416882d901de2c3476e4021803a000c01080eb1e5a14f2010c01d0006001423c82d905aa02ac16880ef00420bc42dd84bc8043007400182d505a20b6405580ef161a001401084b1008e125459280368043007416c85a303c600742d180030a790076001836106ce072c00281e301a6008426e8479003a3cbc79a825d05ba17a457781f10292125428787df0a262ce439c402180060d841b381cb03c6034c002801d1e5e3cd412e82dd00423c64032c4790fad00862f4832303da040a00ec00306c211241b3400380420074001832f000a018c26e814f0b7e3f3c1cf814d0b7a16d47fe832f003602b41ac835d007620d41d940639ea228e433f4021803a0ca400285bf0b6a008401d80ed1ef211cc1ab8fda803b000c7a68003065e006c031835d0006007411e83b90c1a053c45040638006018c197801a80c7000c00e823d07723e9c0a78ffd06522ce46f5806317760d92031c359038a15645cb401d8006074c197800509ba11e46074003865e0ca4002801d06ae000c2df85b50076008425480651b8e16f430380630a55019601d864508da01947ec845904ad019633b866b07a6190a010ca6d006a106a001c01d06ba0cbc1948005000600841aa807100d63d042c18a390c1a1374222824705da083c1b980cb00c901ae001832f00d601dc2c38dd480ef000c010807700c20b1c30c407780d6000c0108ffd065e2bfc26e84f505e901ae001802106aa0ac40108003000a01ac17680611b761862035c003004201ac17a861b000901c621b843480d70b1c10e402180060cbc00280210eb23fdc26e8be280c70bb46a94037838211b2010c1d300060cbc14d4009841e17147f0400380060084004832f006e148c306849309b900de0108003006e0022023c4971a1900de0d88b250b8a142c24983bb05e900860048ed7003a0d5c004802104162df40028ffd05ce084c11c832921620bb4100800306ba0cbc085857d164a35fc2e185b70a1612cc54c80470382167c3e68b8b006e00a446489ff1f8e275201bc0c300ee00dc08881790271011e08584b50582166c1658047005205a4522806b03d5011e02380c30482068452288c50c2206942f7404780d61e9c47440219b920026001801d00420ee4249860d00120a1c7334009803a0b5400180210772125c505801d16fa0ca4197846d05ea124c553835d04ca3e9c15b82190f5a125c24984b506ae0d741978329158a011c54c8d7700123edc157817901f6018c40587fd101a1fec341880e80c7159c4af8081030a0a8403c400997fa32345f58c1517b6322408f8008808f120c0cb806300e2011c2b3807d1f6d011e6188bfd188631bc5f58c1517b6011c55f40719b0235f46068d131ae632e402380fb1b86093a031c23b02e630c4154826f18a1008601081c1065e0a4201bcc4300e208c2010c01d05aa0cbc00e803705da0ca485890a506ba0ddc2cd85a30a8a059410c8193004205cc236806b101100de00e82d5003a04640018ffd065e1cfc55384dd085e125403182f480073ff400281e5033a00dc05b82e70426082c1078523047218341b984df003a0ca485890a505da0d5c1ae832f000a1f3400180cb953212c2001c15b12962f6c0c28ba3198a1d4c0bf82a7000634f40798620816f0794002807f8afa091a01bc19d03ca00747fe800510c62a9c305824705ce084c1058239006d019627480b70f9d00de00e80050652182c123820f0b36082c85882ed09be04641ab835d065e10bc2588b7d153200dc3e6815b1296032c11f88f6806f019401b83f30eae0f7c6f082a11ac23b1c7068e8b0f1a0ccc1614037816e202403f84ff1116035401b424797c6149a0cec00503ca091c176819d1649091e5f1852883cb00740f2824705aa399a123c24703c9093e08f8fa4848f007417680051636) (ReplayFast.packedGroup 6 0x356c03e80890159032645e888f187e21ea061c58918f501064c08a1b187e010205ec341130102b627288aa80fb139444c4021804202f4002402b8efe2b1a010c0d5005600141008515133602b403e8020815b00141008b671b0900ae06a802b015902f616a8581040e0ac46ff8521032100ae16a8581000a081c2bb82010ba6332c0158505151e0ac46ff85210b262cca056c0050aee08042e9802b0a0a36142cc870480fb001410085d300fa3c1c1a18505133d01f62e988d310fe30fc449407989c62332026c20f0b09011e0de8f5c80633c7402985c104b1001606a800480530d243948184800b00146ff82211556162415c8f7b068a442c1f38652804b162439e4021804a2cb2003c4e707223a5c32040059e5e035400180070052001417180090ba600c4010833f032500a60028029008e00a42e98c3f0a323df438a80290ba630fc4618a10808f3df438a86f70f360e442708f7d0e2a230c50040298bda20bc2e980ac800b002438f8029000a01340238704800b02ac014800901921c7c05e800513361c1419f8a02800b3df438a86e501560014004857b0e0a0cfc2ac8a150bca0adc17782f50e1a180c32183ac805300244d84021801200a447c88fb1efa1c542e983910c82139c24584b5106204ec12140078156116c05e4005800a17b400180ab08b6001a002c0d50ba6001423a800900420b8c7be871500f2230c0cc407991f2190447d402180120b8c0188901067e0662002cf7d0e2a1bdc00485ed000a03240d28224800b3df438a800500421bdc03c89a9141e27ec46140798ece25c4315897c80433df438a85d90dee00844fd899d11862812010c767004225ea023c33f14190016004871f0ba6011c03e8f7d0e361b6c0e98079067e27141ec800480f325d43158982808f002403c4029808e00a205ec5ed000d01e603c8579015902de2c58507176502be1da852680e3115c1144009805e1df403880af001200ba057c02f05ea000c11087770d020f2a038c063036100be0178dc880c71714285850d06610106488895b11fe0224490402f9e5e00bc0558003075e0e743d782f5028a1f7c0d8402f9e5e02ac2f680070d02000a003c007005e0102023c5770af223e2020c0d50ba601040018f7d0e261a9c023806302e601c405783490e7a0b6c2f28185060216240aa82170966170c2a540719efa1c5437b80710be602dc4bd85d9097e20a205bc3430f360e4445840719efa1c5437b8003052611f43b3898080c7011c4cd85d3165a137c7be87150dee1a3c36e8c3f0f360e143b78a78808f174c2048cfd13362cb2020c44d0082035401840418006180426f83b1025a1dbc1c2829301c624c2018c5d31efa2cb438a802919f615dc47c402f800e00bc031804101aa174c2f88715008e01c40578705076e18ac01840af82e618ac23e40718dca000c4d582231b920bd41c2813b1741011e2e980d50be21c6c36d8715000e00bc03180410b96011c46586b302e616641ec847c80c7000c2f285091c520adc134860702560bd2023c52515a61aa2020c3b1089a035400185d30b9617c43828715044637244d582f5070a04ec52084bf03d500be001847907561f4c4c484cb052606fc01785b700c5001e0038a82805324042bd893c804318ac4b7400780420adc0034021804200a402081730812113423e8ccb040618ac4bf40418ba6010459680af1ce6156c0764029808e29f2010c0070446000a003c029000e237c01082f5027602dc0d885bd030d001e0148007003e0bd403880d10006135c238407181aa04ec2e981b10b7a2c946e484df070a022c2f787150dca12342f989ab02b500a63e9800780520bd4003807111be008409d8dcd016f26840458a750cde02dc5434071800e0bd401485d30276054c001826901aa01c40c483b1028e2dec61f83870dd101c606a85f10e2a266c59685f30812113438e8158800f2a0c17a807105de3f9406a899b0ba6001c204844d0b32056405e8c3f1e62225a003c5f10e2a1ac459683050dba1b5c7ea834904a218741ab8006817b22d41a1898080e300a4001867105dd00a6038885b133600a42e980bd0196040c4d7407185ea17ac0318003026e135c0a9875b00a21012031c1510fbe000c1d5852b0c0e1724061869903fe09845d48f9300e101660a784ef1602065c1bb81a10a9e016403141ed83f21f7c06f823283d71a7c4124041871e33f402082030db90796232840683bf42ac20340ed81da25520d0c5611b8906760a784ef001606742a781a101ae3d9438841a1818e2e5c0d041d393720cfc50f41c580b20b5a0e0c4c5108506963b3882e834301642a4419d86ee1f4a05ec0ed124223fc05e865e8017000c0a7859109de0c2c265800a8333150448489230bae064a0cbc5910cfa0c2c6ce82e70819064e48e8307123501f63ca807d165906162eb82db176105ce117833f0b4905a610f8a18816f02dc53a415b8b96187c57c86e70b5a175c24489de82b305641a1834112f5053606a89f313ca183c4ee413981aa19b45084111846a1d2c7f1410b84160202081c0d50bde1c5437b82030ece1364625867911dd00a64db8a8d12ba080c01440ed898a2072065c0d5081233f43ca40c38eca08dc15d8070817b138c49d40b787222972056c9990c822692040c7df041101c63d883648053266c0208a831336)) (q (ReplayFast.packedGroup 6 0xf408ac423005d043e0f781da8127398c03d802b1cb2015461c8e5119ce03e44d1809307e2046443e86350c6e1a94363846301620b32049c3cd1ca2339c04c845d002637a403d8c39134600f40f181cb04c60a7472b402f81f21dfc05a402b80f600ac1e683e5012630e2015cce7005e043c21380f9022a099c01541159872109c07c84630dc21b1c7fc8a9b002637a41ad8e571872019c04c864f05460dc43b8410f805e30e47288ce7033a109c3708f02805f339c05180531c3e398c28b802f1cb503c60cd81a3040a372a017c42700920dac1cb86bf0daa058a009c07b002630e40178d8302da1c346a040a380f63c72017c013187200bc6a0817b1cc2028c1fe80da81d3106467340a380f6024a017c013187201ec368401380ea07543618b0d014601d40ea817f1cc2004c0bc8d410d86049c07d806716de00bc0b385e9094a129c0788ce70142015c3ef80a11cb62dbc17781f115b227b414287e91c9a394472c87a901d21bf2078cb6f024e059c25384a50bd2372c07d803d033e0bbc07880011cc503c65b781f1100e1fa41c08e5903263972051c07503aa05fc730801302f23504361812701f6073435d8ce71c760c642528a99024e01d401e85e90146396c5b782ef03e2017435087e913da39643d4826702ae2a8a009c2dd002503a68038aa28073026412f8d2b04ce399405982ab2029004e0098ce700ea07540bc8d410d8603ec0178735153203a46e5819f1b96395c1758e1f03d2174472640138b8a16ec03a81d502fe39840bc8d410d86049c07d806700f62dbc02b80f103a207346e582dd1ece004c06282eb02561b6424b84cb099a1ea423640139cb6026c72b805701422dbc0cd81bb002607ec01c8369021e0f14803900d053a0aac7288ac51cc9043e03d83cd026a1ea421f8e028027396c04d8e4d0546188c6fb9097002a004c80386930dfe0f1413381350e4a1ea2078c2dd005d036e27d8e5e81b31b540b18e5a81af2f04730408596de183203dce5b01ae036406d807b1cbe13ec6f4875519ce05d472e81a101ae036406d807b1cbe13ec6f4875519ce02640878c3900ce0454728808501e2099c138826b1c3e39343dc85651cc903c606b80d901b601ec72f84fb1bd21d54673810f18720214078877f0dd905d603d8e5f09f637a408a8e5101ae036406d875519ce043c61c8085034a05d480f863c834b0364133827104d6387c57b8e4c834301ec72f80db083e109c5db8e58833b3fe408ccadd1535043627d8de881ef184c72b4085879a01ec72f81351cb60f3c3998e5880f7046408681131ca2339c61c807b010a2b745794085822e37a4078810d19ce01ec0428d410c6619ec06b81dd0336067c5a28dca810b18cc33d81a703b901ee0898c3900ce0434673803d0132045c6f481191ca2035c0698b6f02fe1b0c0bc802f1cc2350421881271cb60674042862d1ff21b5430a80f715460f1472b8e4d1cb20da403d81fd00be00e20cec113015b30e472d808d87c2398a042c0f115ba0212017cde918721b0c0bc86251a81005e056826709be0234797819d0342005c003802f18b90686197860d0b820bba0cec57f1b6d02366db857f011906661978b410bf502360468c5d11ae36dc00183a70e55023626f8199002e0cbc3068399011906664a380ad0ba630fc6c341979f860d82056ce35015a36da068c3110ec21f22018c7850649007686182dd1e6a0ca479781ef217e00c478485e90039032619585e300062cec2ef80d10191064e1b68425081e1af405a419186e206c20c4c0d51ef5061e1078008830b0d242ee417386920cda0adc44f1c5e022a0acc5670105053e2be8c2d082a363a0a6cd7f0a1630b4201414b80da027c8064147874e006a09cc57707221b3c10082b11bfe2aac110845d0b1209440548d430d9a10aa09bc3ab1b3903de07b86fc82672d1c526412d9f661b543b9904082071a6424f40ed80ce01b462f40e38de20d9a05dc4a51f1602ec2aa8470817702ec78e81e481a313447ab40cb8afa11ac1d38e2b0d0101662f3805881930b740658f590192081c55a40cb85ba034406582f306ee3bf47b68b8d064203a40b340d185ba2ad47ac814b028a048c77e40cb8c7e03260648ef30d1a3bf2064c321063e079c21840bf90320e4440d407b894a2a7a03cca371b450196272807880b331f40938efc8083132c03240319e12430c18f402989e202fc1d4400781aa000c01085ed000e12d4018876b09de053c2a98029093a20540ce85bf051500c600384b50bda00c400282010116010409985770bae332c78380c9044a140416a8207041a1b7c30d815d20c2190a018c003038204cc061873c800f000c0108007099e053c2a982010ba617bc38a86f7189600a4018857714c500c610082e7029e13bc3b5851f0a9a01ec1c285bf062a0162014c57f074a3212003c02100620b1428a80210062001410080070ba638f40a68f7d0e2a1bdc5a48a8f0bca16e40148138800f008401880050402174c2f787150dee1b94625800714e500c62788f4b0f4215640188642800f001c52d40c98bda20bc7be87151b6e230c0e040418bda13140fa402181aa010401080ad839e000a03ec4e50e0901067be87150d621734056804100fa3ccc1648571136901067be87150d62174c02040ad9efa1c5435885d3019201f4461889880fb) (q (ReplayFast.packedGroup 6 0x3ee46e580130a39000601e8069079a004c006805f07ee0fe461c8e5b0002360c0138e5d00463b0467386c910c63ca40d9802a804f30e472d8e61004e0de40a783c080032dbc0098069007a398c00080931bd20fdc050c4f91cc1024e093805f03923c643188ac10bd20b7455a870b0d421c844038351017500f601e8e6100d2397c27e81df1bd10246730808f89ee397a01ece5f021a397c03483cd002600340478e5900be0fec61c8e5b007a054c78c811b0946360a01ece630002397c61c80ff001a066c0da8ce7007a2ab43179027016a2dac20f8e5d06f218243f3408f811e42ac61c408f801a01ec5b6862d1f66023c0f181c9038e00ac6c1408f801a066c0da808e80d3004c2f08068811f2acc6734085a1ea398a034c06900261372034ce61002628e45d58e61002628ba018c08d0045009e006843f085a339c0138e5c8027000c0188013080e00c4009809107fd00c60098e5f090601ec24b8e590062107c03480738e1a30e2034c069001a010c5b6862f0d7201cc72d4069879e396a018c4971cb2004c72f8483001a00c41e68e5b06d602140478c39008601a45b6408f80f61c32042c4971cb20f3403d842719ce0f9c02b83cb1bd2066c0428f1d1871021600680431c6500c672d84971cb212540098e5f079e00c2034cd2d0c5d00c6006807b16de21342138ce700ae2ce40634013800600c40098e5d00d20f3472c836d09061dbc3e58ce7009210941ca86bf00f31b547608e5a80d300344344013802637ea018c4150061019e27c8de8806300c41fc8c390026396c24b8e611cba003427c80271bd20f9c67340618dd61322018c01300f6125c23984571cc617fc2a2824501aa2a42015cfb91b95009e1ef802390de2ab2009cb6f058d00360098de9005630e40068e6102ee05f46a08ac10c6217a40118f570d6a28e2011c0131bd200ac61c800d02ee0724730817d1a8218c40938ee3002637a40158c39001a39840be8d4100f605dc0e481e3036e066c56086310bd2009c673803d01e6008c72f8b6f06a20c4c30687ef1cba1dd40c98e59087a15542918ab4801b009c673802b187203cc03380990046397c0098de900f600340f181cb1cae000c1e683f71cb639641b583c5200e4034155829d1cca166c728400d805630e4731800d07c2396a006c00d033600c47328e630056004c6f48545048a24cc3b1835b01ed00c60138ce7005630e401e80f30046397c0098de90b36115c72887090232107c558400d804e339c0158c39007a008c72f80131bd201ec1e683f71cc6000423480310b36003472887631cae0a746988267007309ac1388e4d06e2387a018c0231cbe11ac72c8e5b1cc60f340cd802719ce00ac61c803d01e639943c586c5219e409c31b80b501662a6c21282670ed239740a68739185900ae0118e5f1586004c6f4802b21563502015ce610046397c7b48e59002637a409d8171090a360c0e48f2303ee00ac27880311cba029c22a8749011d00c60138ce7084a2942015c13b002637a473081711b063c8c01381c3025e153a013c0231cbe009c22180131bd200ac0dc8084804f004c6f4802b036a35040dc80231cbe01ec5b78031187200fc72d802708e6115422b8aa71cba39947318e510a62212a013c0131bd200ac0da8d41006230e40b78d830046397c0e480a10072009c1ad80f71cc900e60118e5f002637a401581b51a8200c461c817d1cc2396c1fb8e5906d6398c1e6816f1b0606bc6e581c9007e026c08f80a11ca21d8c07e85a9019e2b9414b87d9048900c617c81068057004c6f4807b03c6106461c80670046397c4318e59002637a45b781c7039607246e58e571b06026c0b78d41155e0f9c728841f086603f414e8e5d06da16342074023804610640098de900f600ac0f181c91b06072c0118c3902de35040ec8fc08057396c036802308ba004c6f4819b036a06bc0dc8d411b96047c0158135006239641b583c50d8a3f240c54031987203fc5b7860d00b601ec38c84471c3e2e5c14482831ca2311c7cf8e4c80571064011cce7002637a401c8e5b0126117409a80311b0601e472e802b1cb230e40bb816f1a82125c0e58e5700c203ac5b78069004606dc56240238046440a049c02b1cb2024603d805480f3108c2a14039807213dc73040698c26399201cc061002637a40188d8300f600ac72c8bc1187205bc6a0835b1cae01a467380f916de078c0cd81ad169e372c09086231c9a0ab413f82608063018401880790072117409a80131bd22b046a08ce70632372c0d181c902ce00b4022816b00f6398c00781151cba02441228545026501e60098de90392059c00f80a280730f340098de900622b046a08ce70632372c0d180610392059c016804502d601ec731800f022a397404882450a8a2a441ad80788063339c018806101f2396c03680131bd207243128d41008a2a646e581a302ca046c019835b1cae188c72682ad007100c60188f3481230acc22c818c806300ac72c8061002637a45b78e63000200c41bd837d155100c602f835b0061018603d802b1cb2015461c806107e2398a030c0930336339c03d802b1cb2015461c803d1ca2018470f8c47012242dc6ba40618126066c673807b0056396402a8c391ca201840958e5d014e0de408c862f204e18a40878e4c8257024c0cd8ce700f600ac72c80551872) (ReplayFast.packedGroup 6 0x149c1d7805501a61f7a000c00d002600546f481c9000204c2009c0011e69003600680131cba396c011865922462fb2011c0231b0500360008d411b0604740098e5d1cb6003420f80271cbe00ac72c842519ce00bc3d48036805f00046a0811d002a37a4006804f07ea3c940cd8e6107a2050409686508057360c72d802b19ce00546f4802f18721a1473080011a82004c72e800d0e8e19848678ec107ba398a017c0131cba0034018402b9b06009c72f80151bd22dbc431872503722ce2013c41f0026397400a8de9084610846738e5900b604240a1819b1b9600046a0811d0cd2008e0008d41001a1d1a00ac0db002639740008d41001a008c72c804b004e028400a83cd07fa30e472d80fb01063fe40a54015804639640098e5d0002350400a8ce7084a2b3c813802b1cb5005605080231cb600542fb87a8802b009c0098e5d002a407c0a5402b804e004c72e809f00da00548654027819a009c61c8003000235040118e59009600341e680830c5a1b545518e5a804f00ac6c180011a82009c08f8f8b1b95009e0158d83005e39440138e4d054a166c73240278056360c0178e51004639640098e5d00023504006859b1cca396c01c80271cc217dc67384251cc62b3c575878a807300046a0819b034e09f4673402f80f60a7414c829f1cae393473280a50c7500ae0118e59000235046a6802b187200e4673858f0002350408e800d079a00dc72d402b9e5218cc06680231cb20034042402380463da405640238046004c72e80011a82003401f80fb010601e4316401581ea03ec3658ce68027011467380431bd200046a081a7005e005472c804b007a0034015841f158630e43d48012808b01142198e5f00860432022c0431bd2036c0218de9005600f2021c0011a82005472c804b007a01ec5b7804319ce011422a84330e12396c1e683fd00da398c024829700ae39942a282450f161f940284057886611542cb8ab91d51014661c800d200e433c806863701fa021c72881c50ed1012602284550086339c2198709079a396c00a8e59014e00046a0800d00f61f540c68dcb1b06047c01b40459cbe005472c800d009218b45b680451871012600a80d91cb101160748043807a00046a08043158603c40174043815230e40798c39002a3964000800d1cb61ea40ac862d0daa2a8a01bd0410cc2433c5514015807a00dc00a8ce6807b010c673803d009e39840008d4100f6396c02280c5083e10cc21c8e5f1cb2058c7f78eba808b398472d80011a8201146e5811f0086339c006819b004e00dc72c403d8086339c730840b16de30e401e804901fa03ec72f8e511bd210cc0e28e5b07be01440dc8aa680a300046a0800d10c6001472c848500c22f22022c0450121012661c80ff007901160218ce71cc23acc0d780668087010c0508de88087102c0218e61000235040068091082a39647318485008a360c79185ff03ee035443340459cb600046a08a251e562f22021cc3901e600f67308e5d011e00046a08c39007e003403d8455007a11cc1e680830c5a1b5420a8e611cb22f2472d403d96de01ba017c0911cb6397c0008d41008a00f472c8427079e00ba01ec03d00f60fec04a403d9cbe00046a08045001a30e45598e59026a004c21180151cb900de03d843915da029c1bc8037172d0056053800d00f6026401e83cd07f60fdc72d8c3901da397c73180ff155a18b436a83c507920054122804908b2360c27d8de900ae063201ec03d1cbe1154216802b0e1237a201ec03d008630e201ec0f9007a00046a08045001a020c317902709f637a40288dcb034602d420f8d7680a3396c01e80f9001a00046a08045010618b436a83c5002a01246c181cd00da0264053807b00a211640778057852e3e0a028ce5b001a00046a0804501f2020c316806d013239940288e5705563e0a028c00d0002350402280f901063fe41ad8b351ca1012600684a2808701ec04a403d88ba396c1eb80d7026900e60008d41023a069c022800d027e3532015c45500f600ac01c8c388057396c0008d41007a18b431986d50cf600ac0cd81a71d66339a015c00d00863964731878b1cca166c015404388aa01ec115403d81f600046a0803f1cb60034046808280730ff4239402b9ca204040ee4027979237e40a040239ed230e2009caad01e62ac2000ce63007a009c67380230336000472c8069079a003472d836b002639843af8c39155a1bcc31682670daa2d5c732859b00723942009c00100d201ec25a84050bfe1b4425880130115009e01e8b6f00ae1f2c568860c8047008c01e807b004e10cc1e5402780f601cc673802700d2003403a80011cb200f4011801308d6053405f8820804f01a41e6800d155a18b473186d500ea00f40008e590ec6166c732878b1cb5008e0008e5900d20f34009807b1cba008c09386d11872398c015815300ae01740138ce68057000472c807b00461b4461c80431cba01a41e6800d033600ac6738aad01e61094558402b804600f472d8e6300f61b4461c80011cb200340da8de901f62b6c40f82450b361d8a011ce5d0002396403483cd1cc6008c02b805100ba339c61c80279c3e1dc428b8d6c8047360c72e80011cb201a41e6800d1cb63b0436286c9204e3ca47dc8dcb0046066c0d681b31bd2339c02480f50e81008e0068069079a396c76086c91e52)))) (q (q (ReplayFast.packedGroup 6 0x13c4549857f0c1a287412a801d06522e0a002c00d00060014008832f067213440af85bb1edd0046002832f05f10016001800d000a008c54685cd1a7e006453285770d3a1b4c00f801114f604e4549401f800a0064532800d151a17344ae88eb136e080c01080dc8033001469f800d151a17344ae8003004600644db857904061a7430b801f0043287412a8a92803f09d41608730803300140068a8d003215c4549401984ce107c0028d3f001a2a343f6895d11d6000c011801114f621c42e686050ce6187c37386ab0cc6075c25d813d03523d3c1138183030209240d58393071216c423b86ed0c7a18e47f58019024a2ed410d818f06920c02008c039150500360018035001a083c0028011150500360018005006a23ac02489b7003e299405884f30afa2a0c008800d18d61924306401f8afa1a042358bdf074e0e841bf8568800b00142bf800308d6007c00483a71c55007e00f82dd0006001401483291e6a3cbc17b807702bd007e0028021003e285c00180c30059007e029800580ca0014011848e800b000c014899b000a084c1a3820b010217b43bb87db004e13cc01b8989003e0152013c027164900b64f58349031100a60c382670ba6008c020802113d6285c47289570a6e0b6c1a4862b000629f401c8a7709720c3c77b8e0b0e2a1c4c35886a71faa0c042b181e0804700c40238341124200a450e80c9004636c40b489c28053011c1a08031142e00b40108f2f0052286a023c0311106239402388eb0042156c01e8f2f0e2a080437b8c4b11d1011e44180310192008c6d888ab043e239a018c031030e083c023834105f623aa023c2fb143900c601680bd113100b619f8343116d00a601e87150dee03541008c4b142e061c4c0402581aa00a200bc0d5000604dc00b802500530cfc01640258006061c0048799007e051479a4015804a00c401489b1008e00544f5404781aa174c2f887130d4e0b6c1a4873d0602162415a82170a89005616a8581002900a652f857301aa174c2f887150d620cfc044870513d6231c38f4025806203542e985f10e2a1ac4001846b0afe0094014872f008e095404489eb1e9a0ca400e8f430cc9011e02289b0804b000c235803101aa011c2ba80cb136201045bc802513d5011e06a85d30be21c5400180cb0b96239429b8f328063001c2e980d50be21c5437b8030806b0cb42be8003065e0bec3d0803f033200d43048047019613ca021c0430fd5010619482f88033010400c406182ba142410a405f98962a3c4da876712b5008e1978db1004501661c0854a80931fcc01b89891505011616a80488083010402c805f01aa01140318c030f55017e02c804100c2017c344874c80bf016402087d10eb9011602c80450081016602f87150d62010403180070f5601643db40638136026404e83291e6a007467590731b9d0186030804080bf010438a805f00c3003c001825d030e3cbc79a820b012e020409483711bad017e02081870d621a5c3d9804100060024100805f00b21e4202fc09b0132027419f833b04ee09cc16d857b05821cc43cf40598136027419e40418fe20cbc59d8db1065a04443f287a500021e0a019c05f000e231c0308007007a1c5402f80330af2099c28a85cb000a080466580031e6a0ca416e8f8d00c6010402c406388fa39f44684061800e017c019857904ce14540308f2f00063cd419482dd04023e343568ccb00b2238a030c007118e017e00382670a2a3cbc79a832904023e3409d82dd001e017c00b85790ba600f43828f0719961c5419f85af0dca157c2448059141d017e00b857904ce1454003800f0bd23cbc79a825d04023e3409d821503e6017c665833f038217d428d87150b5e1b942448547141d017e00780170af21c12019c19b004215e41a1800f00f9007e25a8033003e052408183ab089d0176001803985620c5c02f88630442017c18b886300ba391c149860b00720b543b6405d840e017c02e87a100d5017e3b782d504f2017c26582ed1f7e0e6407181170801017e16a876f0c161cec356827909960a541fa87cb08010176020800280b708641ba864280870ebc1ce87850a12010c0ae405794f612ec438405581aa172c2fa871511c226bc1f48a8080a7032c001405198f6000a027c1470e59012e00182d508d601260688b78808b00f400340438a221f0201fc213021500f60078f7c807309ec2d080710b4d00de0a48151021609b2018cc4b04023cba017c2110a4d00b62ba87048057179425983ef0b7e170c0ae402781aa190a000c21f0001008e0888000802b0ca479a8b43036a065a009c57504aa0b6c0b94011801a37240d88dcd0afa0ebc0088013002a1dc4057816103d900560098011036214346e68dc9001a00542288e9b061a039200ac011069a00246e68a91036216f42e1800d045a005406f80e10ff216542c5824a802b37340d885c30b7a08b40098dc9075e16dc2e287df02c20d5c1934013802206c428685b70b8a170c6e483af1b9a003411a845105aa02ac3ef819509650046004834d0022241c6e4828f00fd00463408009069a250c136894f09ce173c0d889691b9a2a4428080110f1e0d0c031888a8023162c4a1857316060954494400d802237240d883af07f6171478a800d032a1f7a006c0110afa00b4006401180220d4c0298f1d069e044c773400d8a5a) (ReplayFast.packedGroup 4 0x143da8a1b1242006c3bb8223001237bc105803f0fb605143218a131e6a01844e183d9143100460c3800a801b285c0058005002a2a2a005c00d1a9e00444db8a1d067e002c546895d0406003453285770b9a1a743698617152609542b68abd084a09da008c01300222a444ae800500321c0c55540198b02093405c82d515563c748618450802701044f8800b151a0034532801314f60e4410080190dea2af45494019943a2a0c1a482db0bb60834103801115221fcc353830302aa00aa009c05d1505004650e895d001a29940058a8d0aee00142a8801104022d2437a86a7030a27c4463895d143a0034532800b151a15dc2a8801104022d2437a86a7030a27c42818a7b1e6a04ec02b80e68023257400886f50d4e061479789f08023002c546895d0aa2003453280050d82000c2a98a7a80170014026800d1a9e15f44db89c10fe6001450e833f00222a4428485b31b9a0644017801b00160e7453d8a930b9e095434d86b713e21b8c2f388c10cca010c3f1815b090d00464db8a1d067e00346a789c10fe600140058a7b0b9e02dc549400d800a00340278a8c801b287400689f1000a2a4c282804b136e0cfc009858900a1003628a857f000a13c43068b41001a26dc0608221008a0b547e2846b08ce0344082803b1dfe016402d400d800a)) (q (ReplayFast.packedGroup 2 0x179c12e8f2f0246151a004c00b000a00cc4d94005801a004c00580d51efa1c5400885cb000a006c3978009136a357c531833f0e89002600880050016006c00483710eee15f400a88ff0f32088c109820b0fb6005c3218973135e18ac03089b2802b09540128b8f15f9004e006800b01aa3df438d86db0022) (q (ReplayFast.packedGroup 1 0x279c4a8800114fd001600280090016001c297803d0e2a1bdc0078f2f0402010402f400980160014003804100160014003851504ba3cbc10a81f30012) (ReplayFast.packedGroup 0 0x3000a0d340028035000a03241978db10222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33404 : (runProg 6 (evenMask 217) (s33404,get4 s33404 0) p33404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h47 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h109 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u45 := (R u63 (R u48 (R u47 Z2404 47) 48) 63)
  have u43 := (R u63 (R u48 (R u47 Z2407 47) 48) 63)
  have u39 := (R u63 (R u48 (R u47 Z2409 47) 48) 63)
  have u15 := (R u63 (R u48 (R u47 Z2411 47) 48) 63)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4739 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R (R (R Z5534 u45 45) u93 93) u109 109),Z864,Z864⟩,⟨(R Z1866 u99 99),Z6752,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u62 Z3191 62),(R Z7461 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z162,(R Z4911 u84 84),Z162,Z162⟩,⟨Z1108,(R (R (R (R Z5792 u43 43) u45 45) u109 109) u117 117),Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z6865 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3500,(R Z7648 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z342 7),(R Z5067 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R Z6144 u99 99),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2507,Z7011,Z2507,Z2507⟩,Z3799⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5227 u45 45) u93 93) u109 109),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1704 65),Z6452,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7213 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z4154 u43 43) u84 84)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4762 u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R (R Z5573 u93 93) u117 117),Z928,Z928⟩,⟨Z1925,Z6789,Z1925,Z1925⟩,⟨Z3322,Z7492,Z3322,Z3322⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4935,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5918,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u122 122),Z6890,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3547,(R (R Z7716 u99 99) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5107 u45 45) u84 84) u93 93) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R Z6228 u116 116),Z1390,Z1390⟩,⟨Z2596,Z7062,Z2596,Z2596⟩,Z3866⟩,⟨⟨Z656,Z5266,Z656,Z656⟩,⟨Z1744,(R Z6528 u116 116),Z1744,Z1744⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7270 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4815 u76 76) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,(R (R Z5682 u45 45) u109 109),Z976,Z976⟩,⟨Z1965,Z6814,Z1965,Z1965⟩,⟨Z3378,Z7542,Z3378,Z3378⟩⟩,⟨⟨Z293,Z4991,Z293,Z293⟩,⟨Z1182,(R Z6004 u99 99),Z1182,Z1182⟩,⟨(R u48 Z2259 48),Z6923,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3633,(R (R Z7768 u28 28) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z462,(R (R Z5144 u84 84) u117 117),Z462,Z462⟩,⟨(R u62 Z1510 62),Z6300,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7097 u28 28),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3915⟩,⟨⟨(R Z702 u94 94),(R Z5308 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1763,(R Z6632 u99 99),Z1763,Z1763⟩,⟨(R u121 Z2960 121),Z7303,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4483 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4862 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5727 u45 45) u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u48 Z2048 48),(R Z6842 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3430,(R Z7593 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5021 u43 43) u45 45) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6072,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6947,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3691,(R Z7817 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z535,(R (R Z5179 u84 84) u117 117),Z535,Z535⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z6376 u99 99),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2689 u56 56),(R (R Z7156 u99 99) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u96 Z798 96),Z5467,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1828,Z6723,Z1828,Z1828⟩,⟨(R u121 Z3047 121),(R (R Z7381 u99 99) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4628 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4743 u45 45) u76 76) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R (R Z5542 u43 43) u93 93),Z897,Z897⟩,⟨(R Z1870 u116 116),Z6759,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u126 Z3198 126),(R Z7469 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z166,(R (R Z4917 u84 84) u117 117),Z166,Z166⟩,⟨Z1118,(R (R Z5823 u45 45) u109 109),Z1118,Z1118⟩,⟨Z2159,(R Z6872 u116 116),Z2159,Z2159⟩,⟨Z3506,(R Z7665 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5088 u84 84) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,Z6172,Z1372,Z1372⟩,⟨(R u121 Z2535 121),(R Z7029 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3825⟩,⟨⟨(R Z620 u15 15),(R Z5233 u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1720,(R Z6468 u99 99),Z1720,Z1720⟩,⟨Z2825,(R Z7236 u116 116),Z2825,Z2825⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4770 u76 76) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z5658,Z942,Z942⟩,⟨Z1945,(R Z6796 u28 28),Z1945,Z1945⟩,⟨Z3328,Z7501,Z3328,Z3328⟩⟩,⟨⟨Z247,Z4956,Z247,Z247⟩,⟨(R u7 Z1148 7),Z5956,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z6894 u99 99),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3574,(R Z7737 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5113 u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z6244,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7068,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3875⟩,⟨⟨Z675,Z5272,Z675,Z675⟩,⟨Z1751,(R Z6548 u28 28),Z1751,Z1751⟩,⟨(R u57 Z2933 57),(R Z7281 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4340 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4821 u76 76) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z983,Z5696,Z983,Z983⟩,⟨Z1971,(R Z6819 u28 28),Z1971,Z1971⟩,⟨Z3385,(R Z7562 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z297,Z5000,Z297,Z297⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z6024 u116 116),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2266 u43 43),Z6927,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3647,Z7782,Z3647,Z3647⟩⟩,⟨⟨(R u90 Z476 90),(R Z5151 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 Z1566 63),Z6316,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z7130 u28 28) u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u71 Z736 71),Z5443,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1790 u39 39) u43 43),Z6656,(R (R Z1790 u39 39) u43 43),(R (R Z1790 u39 39) u43 43)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7320,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4868 u43 43) u45 45) u76 76) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5741,Z1077,Z1077⟩,⟨(R u120 Z2062 120),(R Z6847 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3445,Z7607,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5032 u45 45) u109 109) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1317 90),(R Z6096 u116 116),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u62 Z2367 62),(R Z6964 u99 99),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3713,(R (R Z7825 u99 99) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z5188 u84 84) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1659,Z6400,Z1659,Z1659⟩,⟨Z2738,(R Z7165 u116 116),Z2738,Z2738⟩,(R Z4052 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5476 u43 43),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z6727,Z1833,Z1833⟩,⟨(R u121 Z3060 121),(R Z7413 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4633 u45 45) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4751 u76 76) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R (R Z5547 u93 93) u117 117),Z909,Z909⟩,⟨(R (R Z1895 u39 39) u45 45),(R Z6772 u99 99),(R (R Z1895 u39 39) u45 45),(R (R Z1895 u39 39) u45 45)⟩,⟨(R u63 (R u47 Z3230 47) 63),(R Z7477 u116 116),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4925,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R (R Z5830 u45 45) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2167,Z6880,Z2167,Z2167⟩,⟨Z3522,(R (R Z7690 u28 28) u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5094 u45 45) u84 84) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,Z6188,Z1378,Z1378⟩,⟨(R u121 Z2548 121),Z7049,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨Z626,Z5253,Z626,Z626⟩,⟨Z1729,Z6492,Z1729,Z1729⟩,⟨(R u120 Z2857 120),(R (R Z7250 u28 28) u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4775 u43 43) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R Z5664 u45 45) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1953,(R Z6804 u116 116),Z1953,Z1953⟩,⟨Z3353,(R Z7510 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z267,(R Z4968 u93 93),Z267,Z267⟩,⟨(R u71 Z1163 71),Z5972,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2240 u99 99) u111 111),(R Z6899 u116 116),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3591,(R (R Z7749 u28 28) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z427 65),(R Z5132 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1455,Z6260,Z1455,Z1455⟩,⟨Z2619,Z7073,Z2619,Z2619⟩,Z3879⟩,⟨⟨Z682,(R (R Z5286 u45 45) u109 109),Z682,Z682⟩,⟨Z1755,Z6572,Z1755,Z1755⟩,⟨(R u57 Z2947 57),Z7293,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4390 u45 45) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4840 u43 43) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R Z5709 u45 45) u109 109),Z1023,Z1023⟩,⟨Z1975,(R Z6827 u116 116),Z1975,Z1975⟩,⟨Z3412,(R Z7578 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u39 39),Z5007,(R (R (R u7 Z317 7) u15 15) u39 39),(R (R (R u7 Z317 7) u15 15) u39 39)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z6040,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2282,Z6934,Z2282,Z2282⟩,⟨Z3661,(R Z7796 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R (R Z5157 u43 43) u45 45) u84 84) u109 109),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u96 Z1584 96),Z6332,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2670,(R Z7143 u116 116),Z2670,Z2670⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R u71 Z748 71),Z5449,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,Z6688,Z1820,Z1820⟩,⟨Z3018,Z7334,Z3018,Z3018⟩,Z4570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4881 u45 45) u76 76) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z5755 u43 43),Z1088,Z1088⟩,⟨(R u120 Z2075 120),(R Z6856 u99 99),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3456,(R Z7614 u99 99),Z3456,Z3456⟩⟩,⟨⟨Z334,Z5049,Z334,Z334⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6112,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u126 Z2394 126),Z6987,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3762,(R Z7851 u116 116),Z3762,Z3762⟩⟩,⟨⟨Z550,Z5212,Z550,Z550⟩,⟨(R u1 Z1674 1),Z6416,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2777 62),Z7184,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4084⟩,⟨⟨(R u65 Z845 65),(R (R Z5486 u45 45) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R Z6738 u28 28),Z1837,Z1837⟩,⟨(R (R Z3093 u28 28) u64 64),Z7439,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4643 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4757 u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z918,(R (R (R Z5561 u45 45) u93 93) u109 109),Z918,Z918⟩,⟨(R (R Z1921 u109 109) u117 117),Z6781,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3318,(R Z7488 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4929 u45 45) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5874,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,Z6886,Z2180,Z2180⟩,⟨Z3531,Z7708,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5103 u84 84) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1386,Z6204,Z1386,Z1386⟩,⟨Z2581,Z7056,Z2581,Z2581⟩,Z3861⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5260 u45 45) u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1739,(R Z6508 u99 99),Z1739,Z1739⟩,⟨(R u120 Z2908 120),Z7260,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4224 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4802 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z5670,Z969,Z969⟩,⟨Z1957,(R Z6808 u28 28),Z1957,Z1957⟩,⟨Z3372,(R Z7520 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z287,(R Z4973 u93 93),Z287,Z287⟩,⟨(R u71 Z1171 71),Z5988,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u48 Z2254 48),(R Z6915 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3610,(R (R Z7757 u28 28) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z436,(R Z5138 u84 84),Z436,Z436⟩,⟨(R Z1470 u61 61),Z6276,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2632,Z7077,Z2632,Z2632⟩,Z3883⟩,⟨⟨Z693,Z5298,Z693,Z693⟩,⟨Z1759,(R Z6596 u116 116),Z1759,Z1759⟩,⟨(R u121 Z2956 121),Z7299,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4847 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z5715,Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z6835,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3424,(R Z7589 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z321 71),Z5015,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z6056,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z2292 u76 76),Z6940,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3671,(R Z7806 u116 116),Z3671,Z3671⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R (R (R Z5167 u45 45) u84 84) u109 109),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R u96 Z1638 96),Z6356,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2680,Z7148,Z2680,Z2680⟩,(R Z4012 u76 76)⟩,⟨⟨(R u48 Z773 48),Z5458,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1824,Z6715,Z1824,Z1824⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7355 u28 28) u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4602 u43 43)⟩⟩,⟨⟨⟨Z157,(R Z4906 u84 84),Z157,Z157⟩,⟨Z1102,(R (R (R Z5764 u45 45) u109 109) u117 117),Z1102,Z1102⟩,⟨(R u121 Z2112 121),(R Z6861 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3471,(R Z7628 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z338 7),(R Z5062 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z6128,Z1341,Z1341⟩,⟨(R u48 (R u47 Z2461 47) 48),(R Z6996 u28 28),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,Z3778⟩,⟨⟨Z557,(R Z5223 u93 93),Z557,Z557⟩,⟨(R u65 Z1692 65),Z6432,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2790 62),Z7197,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4131 u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z5523 u43 43) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1857,Z6743,Z1857,Z1857⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7451 u28 28) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,(R Z4716 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4740 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,(R Z5536 u93 93),Z877,Z877⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z6754 u28 28),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u62 Z3193 62),Z7463,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z163,(R (R (R Z4913 u45 45) u84 84) u109 109),Z163,Z163⟩,⟨Z1112,(R (R (R Z5794 u43 43) u45 45) u109 109),Z1112,Z1112⟩,⟨Z2136,(R (R Z6867 u99 99) u116 116),Z2136,Z2136⟩,⟨Z3501,(R (R Z7650 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z343 7),(R Z5068 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),Z6148,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2509 57),Z7012,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3801⟩,⟨⟨(R Z572 u28 28),(R Z5229 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1706 u99 99),(R Z6456 u28 28),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2815 126),(R Z7217 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4155 u43 43) u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4763 u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,(R Z5575 u93 93),Z938,Z938⟩,⟨Z1928,(R Z6791 u116 116),Z1928,Z1928⟩,⟨Z3324,Z7497,Z3324,Z3324⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4952 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5926 u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u122 122),(R Z6891 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3548,Z7723,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5109 u84 84) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1391,Z6232,Z1391,Z1391⟩,⟨Z2605,Z7063,Z2605,Z2605⟩,Z3868⟩,⟨⟨Z657,(R Z5268 u43 43),Z657,Z657⟩,⟨Z1746,Z6532,Z1746,Z1746⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7273 u99 99),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4816 u76 76) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z977,(R (R (R Z5683 u45 45) u109 109) u117 117),Z977,Z977⟩,⟨Z1966,(R Z6816 u116 116),Z1966,Z1966⟩,⟨Z3380,(R Z7547 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z294,Z4992,Z294,Z294⟩,⟨Z1194,Z6008,Z1194,Z1194⟩,⟨(R u48 Z2260 48),Z6924,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3642,Z7772,Z3642,Z3642⟩⟩,⟨⟨(R Z464 u26 26),(R Z5146 u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 Z1520 62),Z6304,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2661 u116 116),Z7103,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5423 u45 45) u93 93) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1764,(R Z6636 u99 99),Z1764,Z1764⟩,⟨(R u121 Z2961 121),(R Z7305 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4484 u45 45) u109 109)⟩⟩,⟨⟨⟨Z87,(R Z4863 u76 76),Z87,Z87⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5728 u45 45) u109 109) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6843 u28 28),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3434,(R (R Z7595 u28 28) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z327 71),(R Z5024 u43 43),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R Z6076 u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6955,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3696,(R Z7819 u99 99),Z3696,Z3696⟩⟩,⟨⟨Z538,(R Z5181 u84 84),Z538,Z538⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6380,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2723,Z7158,Z2723,Z2723⟩,(R Z4028 u76 76)⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5468,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1830,(R Z6724 u99 99),Z1830,Z1830⟩,⟨(R u121 Z3048 121),(R Z7390 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4630 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4745 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 Z899 90),(R (R (R Z5543 u45 45) u93 93) u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1871,Z6760,Z1871,Z1871⟩,⟨(R u126 Z3207 126),(R Z7470 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4919 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,(R (R (R Z5824 u45 45) u109 109) u117 117),Z1121,Z1121⟩,⟨Z2161,Z6874,Z2161,Z2161⟩,⟨Z3512,(R (R Z7671 u99 99) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z363 71),(R Z5090 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,Z6176,Z1373,Z1373⟩,⟨(R u121 Z2541 121),(R Z7032 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z5247,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1723,Z6472,Z1723,Z1723⟩,⟨(R u63 Z2836 63),Z7243,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4772 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R Z5659 u117 117),Z943,Z943⟩,⟨Z1950,Z6797,Z1950,Z1950⟩,⟨Z3339,Z7503,Z3339,Z3339⟩⟩,⟨⟨Z261,(R (R Z4958 u45 45) u109 109),Z261,Z261⟩,⟨(R u7 Z1149 7),Z5960,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2237 u99 99) u111 111),Z6895,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3575,(R (R Z7739 u28 28) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z421 65),(R Z5127 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1424 90),Z6248,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2611 u122 122),Z7069,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3876⟩,⟨⟨Z678,(R Z5273 u117 117),Z678,Z678⟩,⟨Z1752,(R Z6552 u28 28),Z1752,Z1752⟩,⟨(R u57 Z2939 57),Z7283,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R Z5698 u117 117),Z986,Z986⟩,⟨Z1972,Z6820,Z1972,Z1972⟩,⟨Z3386,(R Z7566 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z298,Z5002,Z298,Z298⟩,⟨(R (R Z1207 u32 32) u56 56),Z6028,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2270,Z6928,Z2270,Z2270⟩,⟨Z3649,(R Z7785 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u90 Z483 90),(R Z5152 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1568 63),Z6320,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2665 u99 99),(R Z7132 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u71 Z739 71),(R Z5445 u43 43),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1791 u39 39) u43 43),(R Z6668 u116 116),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4554 u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4870 u43 43) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5743 u117 117),Z1079,Z1079⟩,⟨(R u120 Z2068 120),(R Z6849 u99 99),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3446,Z7608,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5034 u45 45) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1322 90),Z6100,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u62 Z2368 62),(R Z6972 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3725,(R (R Z7828 u99 99) u116 116),Z3725,Z3725⟩⟩,⟨⟨(R Z544 u76 76),(R Z5208 u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1663 1),Z6404,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2741 u61 61),(R Z7168 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4064⟩,⟨⟨(R u1 Z823 1),(R (R Z5482 u45 45) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z6729 u116 116),Z1834,Z1834⟩,⟨(R Z3069 u127 127),(R Z7416 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R (R Z4636 u45 45) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4753 u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z910 90),(R (R (R (R Z5551 u43 43) u45 45) u93 93) u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1897 u39 39) u45 45),Z6775,(R (R Z1897 u39 39) u45 45),(R (R Z1897 u39 39) u45 45)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z7479,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4926,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R (R (R Z5833 u45 45) u109 109) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2173,(R Z6883 u116 116),Z2173,Z2173⟩,⟨Z3524,(R Z7693 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z367 71),(R Z5096 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1379,Z6192,Z1379,Z1379⟩,⟨(R Z2556 u117 117),(R Z7051 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3858⟩,⟨⟨(R Z646 u93 93),(R Z5254 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1732,(R Z6496 u28 28),Z1732,Z1732⟩,⟨(R u120 Z2858 120),(R Z7252 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4776 u45 45) u76 76) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z5666,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,Z6805,Z1954,Z1954⟩,⟨Z3355,(R Z7512 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z268,(R Z4969 u93 93),Z268,Z268⟩,⟨(R u71 Z1165 71),Z5976,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2241 u99 99) u111 111),Z6900,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3593,(R (R Z7750 u28 28) u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z428 65),(R Z5133 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z6264,Z1461,Z1461⟩,⟨Z2620,Z7074,Z2620,Z2620⟩,Z3880⟩,⟨⟨Z683,(R (R Z5287 u45 45) u109 109),Z683,Z683⟩,⟨Z1756,(R Z6576 u99 99),Z1756,Z1756⟩,⟨(R (R u57 Z2948 57) u61 61),Z7294,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R (R Z4391 u45 45) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4841 u45 45) u76 76) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,Z5711,Z1027,Z1027⟩,⟨Z1976,(R Z6829 u28 28),Z1976,Z1976⟩,⟨Z3413,Z7584,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z318 71),(R Z5008 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1222 96),Z6044,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2289 u112 112),Z6937,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3663,(R Z7798 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5159 u43 43) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 Z1585 96),(R Z6344 u116 116),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2674,(R Z7145 u99 99),Z2674,Z2674⟩,(R Z4004 u76 76)⟩,⟨⟨(R Z754 u111 111),(R Z5450 u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1821,(R Z6696 u116 116),Z1821,Z1821⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7337,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4889 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1097,(R (R Z5757 u43 43) u117 117),Z1097,Z1097⟩,⟨(R Z2078 u112 112),Z6857,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3458,(R (R Z7616 u99 99) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z335 7),(R Z5058 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6116,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R Z2396 u109 109) u112 112),Z6988,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3763⟩,⟨⟨Z551,(R (R Z5214 u45 45) u109 109),Z551,Z551⟩,⟨(R u1 Z1675 1),Z6420,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2780 62),(R Z7186 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4092 u45 45) u109 109)⟩,⟨⟨(R u65 Z847 65),(R Z5495 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,Z6739,Z1838,Z1838⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7442 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4644 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4758 u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z919,(R (R (R (R Z5562 u45 45) u93 93) u109 109) u117 117),Z919,Z919⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6783 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3319,Z7489,Z3319,Z3319⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4931,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z5878,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u122 122),Z6887,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3534,(R Z7710 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z387,(R (R Z5104 u84 84) u93 93),Z387,Z387⟩,⟨Z1387,(R Z6208 u99 99),Z1387,Z1387⟩,⟨Z2582,Z7059,Z2582,Z2582⟩,Z3862⟩,⟨⟨Z652,Z5262,Z652,Z652⟩,⟨Z1740,Z6512,Z1740,Z1740⟩,⟨(R u120 Z2914 120),(R Z7263 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4803 u76 76),Z35,Z35⟩,⟨Z971,(R (R (R Z5672 u43 43) u45 45) u109 109),Z971,Z971⟩,⟨Z1961,Z6810,Z1961,Z1961⟩,⟨Z3373,(R (R Z7529 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z288,(R Z4974 u93 93),Z288,Z288⟩,⟨(R u71 Z1172 71),(R Z5992 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2255 48),Z6918,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3613,(R Z7759 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z440,(R (R (R Z5140 u45 45) u84 84) u109 109),Z440,Z440⟩,⟨(R Z1472 u61 61),(R Z6288 u116 116),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2635,Z7078,Z2635,Z2635⟩,(R Z3895 u76 76)⟩,⟨⟨Z696,(R Z5299 u117 117),Z696,Z696⟩,⟨Z1760,Z6600,Z1760,Z1760⟩,⟨(R u121 Z2957 121),(R Z7300 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4849 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R (R Z5721 u43 43) u117 117),Z1046,Z1046⟩,⟨(R (R Z2024 u99 99) u111 111),(R Z6837 u116 116),(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨Z3425,(R (R Z7590 u28 28) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z322 71),Z5016,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z6060,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6941,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3675,Z7808,Z3675,Z3675⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R (R (R (R Z5168 u45 45) u84 84) u109 109) u117 117),(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨(R u96 Z1640 96),Z6360,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2681,(R Z7150 u116 116),Z2681,Z2681⟩,(R (R Z4014 u43 43) u76 76)⟩,⟨⟨(R u48 Z776 48),Z5459,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1825,Z6716,Z1825,Z1825⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7358 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4603 u43 43)⟩⟩,⟨⟨⟨Z158,(R (R Z4907 u84 84) u93 93),Z158,Z158⟩,⟨Z1103,(R (R Z5766 u45 45) u109 109),Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6862,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3472,(R Z7632 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z339 7),(R Z5063 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,(R Z6132 u28 28),Z1355,Z1355⟩,⟨(R u48 (R u47 Z2463 47) 48),(R (R Z6999 u28 28) u116 116),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,Z3780⟩,⟨⟨Z559,(R Z5224 u93 93),Z559,Z559⟩,⟨(R u65 Z1694 65),Z6436,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2792 62),Z7198,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4132 u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5524 u45 45) u93 93) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,Z6744,Z1859,Z1859⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7454 u99 99),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,(R (R Z4733 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4741 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u26 26),(R Z5537 u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6756,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7464,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z164,(R Z4915 u84 84),Z164,Z164⟩,⟨Z1114,(R Z5802 u43 43),Z1114,Z1114⟩,⟨Z2151,Z6869,Z2151,Z2151⟩,⟨Z3503,(R Z7658 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5069 u84 84) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),Z6152,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2512 57),(R Z7018 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨Z599,(R Z5230 u93 93),Z599,Z599⟩,⟨Z1712,Z6460,Z1712,Z1712⟩,⟨(R u126 Z2816 126),(R Z7220 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4158 u45 45) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,(R (R Z5577 u93 93) u117 117),Z940,Z940⟩,⟨Z1931,Z6793,Z1931,Z1931⟩,⟨Z3325,(R Z7499 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4954,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z5934,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2219,Z6892,Z2219,Z2219⟩,⟨Z3550,(R Z7725 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5110 u84 84) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1392,Z6236,Z1392,Z1392⟩,⟨(R (R Z2607 u116 116) u122 122),Z7064,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3873⟩,⟨⟨Z661,(R (R Z5269 u45 45) u109 109),Z661,Z661⟩,⟨Z1749,(R Z6536 u28 28),Z1749,Z1749⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z7276 u99 99) u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R Z4335 u43 43)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4817 u43 43) u76 76) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R Z5685 u45 45) u109 109),Z980,Z980⟩,⟨Z1968,Z6817,Z1968,Z1968⟩,⟨Z3382,(R Z7548 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z295,(R (R Z4994 u45 45) u109 109),Z295,Z295⟩,⟨(R Z1203 u32 32),Z6012,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u48 Z2261 48),(R Z6925 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3644,(R Z7777 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z5148 u43 43) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1553,Z6308,Z1553,Z1553⟩,⟨(R (R Z2662 u99 99) u116 116),Z7124,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z704 u94 94),(R Z5425 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1787 u39 39) u43 43),(R (R Z6648 u99 99) u116 116),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u121 Z2962 121),Z7308,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4516⟩⟩,⟨⟨⟨Z88,(R (R Z4864 u76 76) u117 117),Z88,Z88⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5730 u45 45) u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2057,(R Z6844 u28 28),Z2057,Z2057⟩,⟨Z3441,(R Z7596 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5030 u45 45) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),Z6080,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6957 u116 116),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3708,(R (R Z7821 u99 99) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5183 u84 84) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6384,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2729,Z7159,Z2729,Z2729⟩,(R Z4030 u76 76)⟩,⟨⟨Z811,(R Z5469 u117 117),Z811,Z811⟩,⟨Z1831,Z6725,Z1831,Z1831⟩,⟨(R u121 Z3058 121),(R Z7393 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4631 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4747 u76 76) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z907 90),(R Z5545 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1877,(R Z6762 u116 116),Z1877,Z1877⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R Z7472 u99 99) u116 116),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R Z189 u76 76),Z4922,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1123 u94 94),(R (R Z5826 u45 45) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2162,(R Z6876 u116 116),Z2162,Z2162⟩,⟨Z3517,(R Z7680 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z364 71),(R Z5091 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,Z6180,Z1375,Z1375⟩,⟨(R u121 Z2542 121),(R Z7043 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨(R (R Z623 u15 15) u45 45),Z5248,(R (R Z623 u15 15) u45 45),(R (R Z623 u15 15) u45 45)⟩,⟨Z1724,Z6476,Z1724,Z1724⟩,⟨(R u63 Z2840 63),(R Z7246 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4773 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,Z5661,Z958,Z958⟩,⟨Z1951,(R Z6799 u99 99),Z1951,Z1951⟩,⟨Z3351,Z7506,Z3351,Z3351⟩⟩,⟨⟨Z263,Z4960,Z263,Z263⟩,⟨(R u71 Z1158 71),Z5964,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2238 u111 111),Z6896,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3579,(R (R Z7741 u28 28) u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z422 65),(R Z5128 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1427 96),Z6252,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7070,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3877⟩,⟨⟨Z679,Z5275,Z679,Z679⟩,⟨Z1753,(R (R Z6564 u28 28) u116 116),Z1753,Z1753⟩,⟨(R u57 Z2940 57),(R Z7285 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4352⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4838 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,Z5700,Z989,Z989⟩,⟨Z1973,(R Z6822 u99 99),Z1973,Z1973⟩,⟨Z3388,(R Z7568 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5004 u45 45) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6032,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2271,Z6932,Z2271,Z2271⟩,⟨Z3651,Z7787,Z3651,Z3651⟩⟩,⟨⟨Z484,(R (R Z5153 u84 84) u117 117),Z484,Z484⟩,⟨(R u63 Z1571 63),(R Z6324 u99 99),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2668,(R Z7133 u28 28),Z2668,Z2668⟩,(R Z3991 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5446 u45 45) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,Z6672,Z1818,Z1818⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7332,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4560 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4874 u43 43) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,(R Z5748 u117 117),Z1080,Z1080⟩,⟨Z2069,Z6852,Z2069,Z2069⟩,⟨Z3447,(R Z7610 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z332 71),(R Z5043 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1328 90),Z6104,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u126 Z2391 126),Z6978,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3756,(R (R Z7832 u99 99) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z547,Z5210,Z547,Z547⟩,⟨(R u1 Z1666 1),Z6408,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2744 u61 61),Z7176,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4080⟩,⟨⟨(R u65 Z840 65),(R (R Z5483 u45 45) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,Z6732,Z1835,Z1835⟩,⟨Z3071,Z7429,Z3071,Z3071⟩,(R (R Z4641 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R Z5553 u43 43) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1919 u109 109),(R Z6777 u116 116),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7481 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4927,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),Z5855,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2175,Z6884,Z2175,Z2175⟩,⟨Z3525,(R (R Z7695 u28 28) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z368 71),(R Z5097 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1381,(R Z6196 u28 28),Z1381,Z1381⟩,⟨Z2560,Z7054,Z2560,Z2560⟩,Z3859⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5256,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1734,Z6500,Z1734,Z1734⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7253 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4782 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z5667,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,Z6806,Z1955,Z1955⟩,⟨Z3357,Z7513,Z3357,Z3357⟩⟩,⟨⟨Z269,(R (R Z4970 u43 43) u93 93),Z269,Z269⟩,⟨(R u71 Z1167 71),Z5980,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z6912,Z2242,Z2242⟩,⟨Z3594,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5134 u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,(R Z6268 u99 99),Z1464,Z1464⟩,⟨Z2623,(R Z7075 u99 99),Z2623,Z2623⟩,Z3881⟩,⟨⟨Z689,(R (R (R Z5288 u45 45) u109 109) u117 117),Z689,Z689⟩,⟨Z1757,Z6580,Z1757,Z1757⟩,⟨(R u121 Z2954 121),Z7295,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4392 u45 45) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4844 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,Z5712,Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z6831,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3415,(R Z7586 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z319 71),Z5010,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z6048,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6938,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3666,(R Z7799 u99 99),Z3666,Z3666⟩⟩,⟨⟨Z493,(R (R Z5163 u43 43) u84 84),Z493,Z493⟩,⟨(R (R Z1605 u93 93) u127 127),Z6348,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2675,Z7146,Z2675,Z2675⟩,(R Z4008 u76 76)⟩,⟨⟨Z758,Z5452,Z758,Z758⟩,⟨Z1822,(R Z6712 u116 116),Z1822,Z1822⟩,⟨(R u57 Z3020 57),Z7338,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4590 u43 43) u45 45) u109 109)⟩⟩,⟨⟨⟨Z141,(R Z4892 u76 76),Z141,Z141⟩,⟨Z1098,(R Z5759 u43 43),Z1098,Z1098⟩,⟨Z2083,Z6858,Z2083,Z2083⟩,⟨Z3469,Z7623,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5059 u84 84) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6120,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u48 (R u47 Z2458 47) 48),(R Z6990 u116 116),(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩,Z3775⟩,⟨⟨Z553,Z5216,Z553,Z553⟩,⟨(R u1 Z1677 1),(R Z6424 u99 99),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2781 62),(R Z7192 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4102⟩,⟨⟨(R u65 Z849 65),(R Z5521 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1844,Z6740,Z1844,Z1844⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7446 u28 28) u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4680 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4759 u43 43) u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R (R (R Z5564 u45 45) u93 93) u109 109),Z922,Z922⟩,⟨(R (R Z1923 u109 109) u117 117),Z6785,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3320,Z7490,Z3320,Z3320⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4932,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5886,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u122 122),Z6888,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3545,(R Z7713 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5105 u84 84) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,Z6212,Z1388,Z1388⟩,⟨Z2585,Z7060,Z2585,Z2585⟩,Z3863⟩,⟨⟨Z653,Z5263,Z653,Z653⟩,⟨Z1741,Z6516,Z1741,Z1741⟩,⟨(R u120 Z2920 120),(R Z7265 u99 99),(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4807 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R Z5678 u43 43),Z973,Z973⟩,⟨Z1962,(R Z6811 u99 99),Z1962,Z1962⟩,⟨Z3375,(R Z7537 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z289,(R (R Z4975 u93 93) u117 117),Z289,Z289⟩,⟨(R u71 Z1174 71),Z5996,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2256,Z6919,Z2256,Z2256⟩,⟨Z3620,(R (R Z7761 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z453,(R Z5142 u84 84),Z453,Z453⟩,⟨(R Z1473 u61 61),Z6292,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2652,(R Z7080 u116 116),Z2652,Z2652⟩,Z3898⟩,⟨⟨(R Z699 u94 94),Z5301,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1761,(R Z6604 u99 99),Z1761,Z1761⟩,⟨(R u121 Z2958 121),Z7301,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4478 u43 43)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4857 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,(R Z5723 u43 43),Z1049,Z1049⟩,⟨Z2030,(R Z6840 u28 28),Z2030,Z2030⟩,⟨Z3427,(R Z7591 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z324 71),(R Z5017 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6064 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6942,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3677,(R Z7810 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R (R (R Z5170 u45 45) u84 84) u109 109),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨(R u96 Z1649 96),(R Z6364 u28 28),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2682,(R Z7153 u99 99),Z2682,Z2682⟩,(R (R (R Z4019 u45 45) u76 76) u109 109)⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5460 u117 117),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1826,Z6719,Z1826,Z1826⟩,⟨(R u57 Z3033 57),Z7373,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4606 u43 43) u117 117)⟩⟩,⟨⟨⟨Z160,(R Z4909 u84 84),Z160,Z160⟩,⟨Z1105,(R (R (R Z5790 u43 43) u45 45) u109 109),Z1105,Z1105⟩,⟨(R u121 Z2119 121),(R Z6863 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3488,Z7639,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5064 u43 43) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z6136,Z1358,Z1358⟩,⟨(R u48 Z2472 48),(R Z7007 u116 116),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3782⟩,⟨⟨Z561,(R Z5225 u93 93),Z561,Z561⟩,⟨(R u65 Z1695 65),(R Z6444 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7200 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4148 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z5528 u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1862,(R Z6746 u116 116),Z1862,Z1862⟩,⟨(R (R Z3120 u122 122) u128 128),Z7456,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4734 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4742 u43 43) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z895 90),(R (R Z5538 u93 93) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6757 u99 99),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u126 Z3197 126),(R Z7466 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z165,(R Z4916 u84 84),Z165,Z165⟩,⟨Z1115,(R Z5805 u43 43),Z1115,Z1115⟩,⟨Z2157,Z6870,Z2157,Z2157⟩,⟨Z3505,Z7659,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z361 71),(R Z5071 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z6168,Z1369,Z1369⟩,⟨(R u57 Z2518 57),(R (R Z7020 u99 99) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩,⟨⟨Z605,(R (R Z5231 u93 93) u117 117),Z605,Z605⟩,⟨Z1714,Z6464,Z1714,Z1714⟩,⟨(R u126 Z2818 126),(R Z7228 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4160 u45 45) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4766 u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R (R Z5655 u45 45) u109 109),Z941,Z941⟩,⟨Z1937,Z6795,Z1937,Z1937⟩,⟨Z3326,Z7500,Z3326,Z3326⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4955,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5950,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2225,Z6893,Z2225,Z2225⟩,⟨Z3572,(R Z7728 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,Z6240,Z1393,Z1393⟩,⟨(R (R Z2608 u116 116) u122 122),Z7067,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3874⟩,⟨⟨Z663,Z5271,Z663,Z663⟩,⟨Z1750,(R (R Z6544 u28 28) u99 99),Z1750,Z1750⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7279,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,(R (R Z4338 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4818 u45 45) u76 76) u93 93) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,Z5693,Z982,Z982⟩,⟨Z1969,Z6818,Z1969,Z1969⟩,⟨Z3384,Z7557,Z3384,Z3384⟩⟩,⟨⟨Z296,Z4997,Z296,Z296⟩,⟨(R Z1205 u56 56),Z6016,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2262,Z6926,Z2262,Z2262⟩,⟨Z3645,(R (R Z7780 u99 99) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z473,(R (R (R Z5149 u45 45) u84 84) u109 109),Z473,Z473⟩,⟨Z1564,(R Z6312 u28 28),Z1564,Z1564⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7126 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z5426 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1788 u39 39),(R Z6652 u99 99),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 Z2963 121),Z7309,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4524 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4866 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5739 u117 117),Z1076,Z1076⟩,⟨(R u120 Z2059 120),(R (R Z6846 u28 28) u116 116),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3443,(R Z7605 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5031 u45 45) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1316 90),Z6084,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u62 Z2365 62),(R Z6961 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3710,(R Z7823 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R Z541 u76 76),(R Z5185 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z6396 u116 116),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2735,Z7163,Z2735,Z2735⟩,(R Z4042 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5473 u43 43) u45 45) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,Z6726,Z1832,Z1832⟩,⟨(R u121 Z3059 121),Z7399,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4632 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4749 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z908 90),(R Z5546 u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1893 u39 39) u45 45),Z6764,(R (R Z1893 u39 39) u45 45),(R (R Z1893 u39 39) u45 45)⟩,⟨(R u63 (R u47 Z3228 47) 63),Z7474,(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4923 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1124 u94 94),(R (R (R Z5828 u45 45) u109 109) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2164,(R Z6879 u116 116),Z2164,Z2164⟩,⟨Z3519,(R Z7683 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z365 71),(R Z5092 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1376,Z6184,Z1376,Z1376⟩,⟨(R u121 Z2547 121),Z7048,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R Z5250 u45 45) u109 109),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1726,(R Z6488 u116 116),Z1726,Z1726⟩,⟨(R (R Z2848 u39 39) u56 56),(R Z7249 u28 28),(R (R Z2848 u39 39) u56 56),(R (R Z2848 u39 39) u56 56)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4774 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R Z5663 u43 43),Z961,Z961⟩,⟨Z1952,Z6802,Z1952,Z1952⟩,⟨Z3352,Z7508,Z3352,Z3352⟩⟩,⟨⟨Z266,(R Z4967 u93 93),Z266,Z266⟩,⟨(R u71 Z1161 71),Z5968,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2239 u99 99),Z6897,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3589,(R (R Z7746 u28 28) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5129 u43 43) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z6256 u28 28),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2613,(R Z7072 u28 28),Z2613,Z2613⟩,Z3878⟩,⟨⟨Z680,(R (R (R Z5277 u43 43) u45 45) u109 109),Z680,Z680⟩,⟨Z1754,(R Z6568 u28 28),Z1754,Z1754⟩,⟨(R u57 Z2945 57),(R Z7288 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4839 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z992 u28 28),(R Z5703 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1974,Z6825,Z1974,Z1974⟩,⟨Z3390,(R Z7576 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z309 7),Z5006,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1212 120),Z6036,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2276,Z6933,Z2276,Z2276⟩,⟨Z3656,(R Z7792 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u90 Z485 90),(R Z5155 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6328,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2669,Z7141,Z2669,Z2669⟩,(R Z3992 u76 76)⟩,⟨⟨(R u71 Z745 71),Z5448,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,(R Z6684 u116 116),Z1819,Z1819⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z4879 u45 45) u76 76) u109 109) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R (R Z5753 u43 43) u45 45) u109 109),Z1082,Z1082⟩,⟨(R u120 Z2072 120),(R Z6854 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3449,(R Z7613 u99 99),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z333 71),(R Z5047 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6108,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2393 126),(R Z6980 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3759,(R Z7844 u116 116),Z3759,Z3759⟩⟩,⟨⟨Z548,Z5211,Z548,Z548⟩,⟨(R u1 Z1672 1),(R Z6412 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2772,Z7183,Z2772,Z2772⟩,Z4082⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5484 u45 45) u109 109) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z6733,Z1836,Z1836⟩,⟨(R Z3092 u64 64),(R Z7437 u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4642 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4756 u76 76) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R (R Z5560 u45 45) u93 93) u109 109),Z917,Z917⟩,⟨(R Z1920 u117 117),Z6780,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3317,(R Z7484 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z194,(R Z4928 u43 43),Z194,Z194⟩,⟨Z1129,(R Z5858 u117 117),Z1129,Z1129⟩,⟨Z2177,Z6885,Z2177,Z2177⟩,⟨Z3528,Z7707,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5098 u84 84) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1384,Z6200,Z1384,Z1384⟩,⟨Z2576,Z7055,Z2576,Z2576⟩,Z3860⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5258,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1735,Z6504,Z1735,Z1735⟩,⟨(R u120 Z2907 120),(R (R Z7255 u28 28) u116 116),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R (R Z4221 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4801 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R Z5668 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1956,Z6807,Z1956,Z1956⟩,⟨Z3359,Z7518,Z3359,Z3359⟩⟩,⟨⟨Z270,(R (R (R Z4971 u45 45) u93 93) u109 109),Z270,Z270⟩,⟨(R u71 Z1169 71),Z5984,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u48 Z2253 48),Z6913,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3608,(R (R Z7753 u28 28) u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z431 65),(R Z5136 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u61 61),Z6272,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2629,Z7076,Z2629,Z2629⟩,Z3882⟩,⟨⟨Z691,(R (R Z5290 u45 45) u109 109),Z691,Z691⟩,⟨Z1758,Z6584,Z1758,Z1758⟩,⟨(R u121 Z2955 121),Z7298,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4845 u76 76) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z5713 u117 117),Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R Z6832 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3422,(R Z7588 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5013 u45 45) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1224 120),Z6052,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6939 u99 99),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3670,(R (R Z7801 u99 99) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5166 u45 45) u84 84) u109 109),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1637 96),Z6352,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2676,Z7147,Z2676,Z2676⟩,(R Z4010 u76 76)⟩,⟨⟨(R u48 Z771 48),Z5454,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1823,Z6713,Z1823,Z1823⟩,⟨(R u57 Z3022 57),(R Z7341 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4592 u43 43) u45 45) u109 109)⟩⟩,⟨⟨⟨Z156,(R Z4904 u84 84),Z156,Z156⟩,⟨Z1101,(R (R Z5762 u45 45) u109 109),Z1101,Z1101⟩,⟨(R u57 Z2093 57),Z6859,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3470,(R Z7625 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z337 7),(R Z5061 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6124,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u48 (R u47 Z2459 47) 48),(R (R Z6994 u28 28) u99 99),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,Z3776⟩,⟨⟨Z555,Z5217,Z555,Z555⟩,⟨(R u1 Z1678 1),Z6428,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2789 62),(R Z7195 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5522 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1855,(R Z6741 u99 99),Z1855,Z1855⟩,⟨Z3107,(R Z7449 u28 28),Z3107,Z3107⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4760 u45 45) u76 76) u84 84) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R Z5572 u93 93),Z926,Z926⟩,⟨Z1924,(R Z6786 u99 99),Z1924,Z1924⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4933 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5894,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2186 u122 122),Z6889,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3546,(R Z7714 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5106 u43 43) u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,Z6216,Z1389,Z1389⟩,⟨Z2586,(R Z7061 u99 99),Z2586,Z2586⟩,Z3864⟩,⟨⟨Z654,(R Z5264 u117 117),Z654,Z654⟩,⟨Z1743,Z6520,Z1743,Z1743⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7268,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,Z4327⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4814 u76 76) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,(R (R Z5681 u45 45) u109 109),Z974,Z974⟩,⟨Z1963,Z6813,Z1963,Z1963⟩,⟨Z3376,Z7541,Z3376,Z3376⟩⟩,⟨⟨Z291,(R Z4977 u93 93),Z291,Z291⟩,⟨(R u71 Z1175 71),Z6000,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,Z6920,Z2258,Z2258⟩,⟨Z3632,(R (R Z7764 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z461 u26 26),(R Z5143 u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1509 62),Z6296,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2657,Z7081,Z2657,Z2657⟩,Z3899⟩,⟨⟨(R Z701 u94 94),(R Z5303 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1762,Z6628,Z1762,Z1762⟩,⟨(R u121 Z2959 121),Z7302,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4482 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4859 u43 43) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u117 117),(R (R Z5726 u45 45) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u48 Z2041 48),(R (R Z6841 u28 28) u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3428,(R Z7592 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z325 71),Z5019,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6068,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2348,(R Z6944 u116 116),Z2348,Z2348⟩,⟨Z3689,(R Z7813 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z531,(R Z5178 u84 84),Z531,Z531⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6368,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2686,(R Z7154 u99 99),Z2686,Z2686⟩,(R (R (R Z4020 u45 45) u76 76) u109 109)⟩,⟨⟨(R u96 Z787 96),(R Z5464 u43 43),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1827,(R Z6721 u28 28),Z1827,Z1827⟩,⟨(R u121 Z3046 121),(R Z7378 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4614 u43 43)⟩⟩,⟨⟨⟨Z161,(R Z4910 u84 84),Z161,Z161⟩,⟨Z1106,(R (R (R Z5791 u43 43) u45 45) u109 109),Z1106,Z1106⟩,⟨(R u121 Z2123 121),(R Z6864 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3498,(R Z7641 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5065 u45 45) u84 84) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1361,Z6140,Z1361,Z1361⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z7009 u99 99),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3789⟩,⟨⟨Z564,(R (R Z5226 u43 43) u93 93),Z564,Z564⟩,⟨(R u65 Z1703 65),Z6448,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7203,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4152 u84 84)⟩,⟨⟨Z859,(R Z5530 u93 93),Z859,Z859⟩,⟨(R (R Z1865 u99 99) u116 116),Z6749,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7457,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,(R (R Z4737 u76 76) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33404 ok33404)
