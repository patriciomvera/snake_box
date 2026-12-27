import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s40532 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 8191048004439824875540) (lf 90117)) (node (lf 1876101) (lf 963856088204754972) (lf 1071984269159415896) (lf 1876101)) (node (lf 1477229061188665352) (lf 125351439925306) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7584194661) (lf 1130500273425743892) (lf 7584194661) (lf 7584194661))) (node (node (lf 614411) (lf 136348502523944) (lf 127555698081814) (lf 614411)) (node (lf 11879702695) (lf 1117024657037197352) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1026932871938015304) (lf 1744981) (lf 1744981)) (node (lf 991349) (lf 1130514568553513002) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 125353386082376) (lf 909835981346619424) (lf 12013756563)) (node (lf 105015642841255) (lf 94565114265644) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 1035940071595622476) (lf 15101272277) (lf 15101272277)) (node (lf 3482023) (lf 7453115184498247565320) (lf 3482023) (lf 3482023))) (node (node (lf 86871821664394) (lf 8412490002516081475612) (lf 7453376415266868084784) (lf 86871821664394)) (node (lf 140750441922744) (lf 117659958689846) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369789635) (lf 126458870415456) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 8191246156226359771144) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3375481) (lf 7231916391796985692180) (lf 1204359)) (node (lf 1035923583015338118) (lf 125354795368476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624688778) (lf 1080969471201968192) (lf 13624688778) (lf 13624688778)) (node (lf 62129856897103) (lf 1130514567211335702) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 6346382602072256233604) (lf 864791193341919286) (lf 972862187813208090) (lf 6346382602072256233604)) (node (lf 26941055115281) (lf 954857684640153644) (lf 26941055115281) (lf 26941055115281)) (node (lf 972894631594852500) (lf 1080981565829988424) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2039929) (lf 138004279984176) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 117656804606038) (lf 909828290939273254) (lf 14295408773)) (node (lf 136902151184567) (lf 9150666019036560490540) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 1080980466318393428) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 6124994647185017716744) (lf 3162383) (lf 3162383))) (node (node (lf 121506572181645) (lf 864776894657544220) (lf 891820490707484740) (lf 121506572181645)) (node (lf 14161633475) (lf 105557948629050) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 137998776573974) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 6272586616372495335436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 7453376399873705295892) (lf 4630683653)) (node (lf 783720904639398026) (lf 105557411708968) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758931085) (lf 8486457142587358347328) (lf 13758931085) (lf 13758931085)) (node (lf 202317723697200) (lf 1130525562596212762) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 1433745) (lf 9060286522) (lf 1071957876719599642) (lf 1433745)) (node (lf 132504104607889) (lf 864785693569187884) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441649815) (lf 136347495776328) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 1130525565012131902) (lf 1007707) (lf 1007707))) (node (node (lf 10134659209) (lf 1106010) (lf 1044943976341749798) (lf 10134659209)) (node (lf 4362575917) (lf 7822284278442500816950) (lf 4362575917) (lf 4362575917)) (node (lf 53332690034775) (lf 136353669906516) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 909801896485847048) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 8412580074508629049372) (lf 130857454469230) (lf 6375858207)) (node (lf 125908377247941) (lf 589882) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 138001058430984) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391821) (lf 7305658327697637818380) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122439) (lf 85771235835932) (lf 891795194289324054) (lf 1122439)) (node (lf 15906250925) (lf 1117004865827602472) (lf 15906250925) (lf 15906250925)) (node (lf 16107962572) (lf 8855446067257749012544) (lf 16107962572) (lf 16107962572)) (node (lf 1007715) (lf 101166210785318) (lf 1007715) (lf 1007715))) (node (node (lf 1187981) (lf 918839886428602432) (lf 127554489204768) (lf 1187981)) (node (lf 12349489300) (lf 8855355984270085161004) (lf 12349489300) (lf 12349489300)) (node (lf 48934106603593) (lf 9150548943038434689100) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018081) (lf 138004280197194) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 131950724382826) (lf 7453376411968333201450) (lf 1269787)) (node (lf 105565935550622) (lf 918834385582129206) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332555800609) (lf 123152416637018) (lf 53332555800609) (lf 53332555800609)) (node (lf 3408169) (lf 7453277314084833198088) (lf 3408169) (lf 3408169))) (node (node (lf 2886000675) (lf 7896125283639350624284) (lf 8781541999571487998020) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1080980466318344250) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355549880550) (lf 792710508485935116) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490139) (lf 7453376395475658784780) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 891794094777696276) (lf 155659)) (node (lf 30239724216359) (lf 1008892084881145884) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829174317131) (lf 15435874362) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315693613) (lf 1130522263658627092) (lf 7315693613) (lf 7315693613))) (node (node (lf 1663115) (lf 94567328596012) (lf 7969876227838769135638) (lf 1663115)) (node (lf 12819226795) (lf 7084369473998944649260) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 13690830920) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 1130534359763107882) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243008891726479364) (lf 1138760) (lf 1071965570347876384) (lf 1243008891726479364)) (node (lf 135802505322647) (lf 8486511174787770613804) (lf 135802505322647) (lf 135802505322647)) (node (lf 52233044189259) (lf 13691076684) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178761) (lf 666607513789169672) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477275) (lf 9150359765465805717532) (lf 8781541988576371720240) (lf 33537319477275)) (node (lf 4765294659) (lf 1080963973643976758) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1080989262411546724) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 1044953869933281288) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3473785) (lf 882806691967041556) (lf 1335435)) (node (lf 26940786663433) (lf 10469851164) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 7896125303430559924288) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503521126143666798638) (lf 1130534358420930582) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7527046286980775231620) (lf 963870384875814966) (lf 1044926383350136858) (lf 7527046286980775231620)) (node (lf 35737416572945) (lf 1026915279751823404) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775721031) (lf 7114276936) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307144792) (lf 107764488560708) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1237015) (lf 1035945568885194763) (lf 1071957877524906022) (lf 1237015)) (node (lf 2039993) (lf 100060390441014) (lf 2039993) (lf 2039993)) (node (lf 6510321741) (lf 1008922871877861460) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 7969669054559328321544) (lf 3293455) (lf 3293455))) (node (node (lf 990878240020267148) (lf 85767947239452) (lf 1071964475802632260) (lf 990878240020267148)) (node (lf 46734143692867) (lf 1008911876090232890) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012121219142) (lf 138001460928574) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211591) (lf 7969687071156861091852) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 136348502523915) (lf 8781541973183208931348) (lf 13221568645)) (node (lf 1417261) (lf 126450682773544) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 963875879414054976) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194289) (lf 138000118136864) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433735) (lf 7114014727) (lf 8191210137324945391642) (lf 1433735)) (node (lf 8855301943827497320592) (lf 918828887084433452) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804653068487) (lf 16643981384) (lf 135804653068487) (lf 135804653068487)) (node (lf 893021) (lf 1130514570298343492) (lf 893021) (lf 893021))) (node (node (lf 14563860617) (lf 15033491552) (lf 1044953871946547238) (lf 14563860617)) (node (lf 35738356244535) (lf 105565330604086) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 14362034262) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391773) (lf 1071931485487104008) (lf 3391773) (lf 3391773))) (node (node (lf 12819095703) (lf 105563585773596) (lf 7969885257028256448574) (lf 12819095703)) (node (lf 1026937276964839618) (lf 1008918473160097850) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8781695141208057757862) (lf 1130514566271811592) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375445) (lf 7231916387398939181068) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 85771235967004) (lf 7231871356900223533078) (lf 1122313)) (node (lf 1433647) (lf 1117009263874179112) (lf 1433647) (lf 1433647)) (node (lf 16107962512) (lf 1035933474525855808) (lf 16107962512) (lf 16107962512)) (node (lf 111830139851395718072385586) (lf 1130511269750145062) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 963875882433953856) (lf 882802288551657504) (lf 1204243)) (node (lf 30239992635415) (lf 954857685043019820) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882121) (lf 112157300310092) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248821441) (lf 138004280361054) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738724379) (lf 16107266160) (lf 855785096081817648) (lf 50031738724379)) (node (lf 1581121) (lf 8855355989767643299894) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098144) (lf 1080989262411497562) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244331) (lf 891813890416492552) (lf 3244331) (lf 3244331))) (node (node (lf 1400995) (lf 8486421093999130017820) (lf 1071984267817238596) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 1080981565829988410) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930565173291) (lf 1130511268005314572) (lf 59930565173291) (lf 59930565173291)) (node (lf 3342687) (lf 1044953870201716748) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548883) (lf 3375473) (lf 828753600833699860) (lf 548883)) (node (lf 88858040197222780681601030) (lf 10469720092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 16107044922) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177901) (lf 137998775877654) (lf 16175177901) (lf 16175177901))) (node (node (lf 42334217805837) (lf 94567328710700) (lf 8191246163922941165590) (lf 42334217805837)) (node (lf 16040583343) (lf 8264961094718503436332) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 1026937269984591944) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 1130507971886301232) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220755) (lf 1117004867103031372) (lf 1044928583178731558) (lf 1220755)) (node (lf 9076653869361651925142) (lf 1026915280154820652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 8265105231896812109908) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 7305577260705321746440) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025421) (lf 819740898920677404) (lf 1044957171152568368) (lf 33537051025421)) (node (lf 6644359235) (lf 9150593966940080570422) (lf 6644359235) (lf 6644359235)) (node (lf 1603345245797105732) (lf 131956697071716) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3244351) (lf 7010429357724455305228) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 3219847) (lf 7305766418486741418004) (lf 1597603)) (node (lf 1400875) (lf 918828887084204072) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601103884) (lf 8486421113790339317824) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16108085422) (lf 1130496975293464602) (lf 16108085422) (lf 16108085422))) (node (node (lf 385035) (lf 1026920779927552054) (lf 7969759136447480545306) (lf 385035)) (node (lf 91882494582086001678942224) (lf 11543199788) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65427317907527) (lf 123152416637000) (lf 65427317907527) (lf 65427317907527)) (node (lf 136904835801273) (lf 138003206307928) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777044239291965446) (lf 14362402902) (lf 8781505954281794551846) (lf 10256777044239291965446)) (node (lf 34638576050203) (lf 100061598400566) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 1026937270387376212) (lf 6241755165) (lf 6241755165)) (node (lf 3227925) (lf 7305604282303086018568) (lf 3227925) (lf 3227925))) (node (node (lf 2214846487) (lf 1116978477548388380) (lf 127556637884486) (lf 2214846487)) (node (lf 55531042054213) (lf 1116998268757737530) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 1130480481410842632) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 101164465258508) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1220741) (lf 864776894657298439) (lf 1044953870738587668) (lf 1220741)) (node (lf 59926403964941) (lf 954868679756480552) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731147) (lf 117660629778496) (lf 7449731147) (lf 7449731147)) (node (lf 17248952553) (lf 138001863180320) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140957193) (lf 136348770959418) (lf 7453376403172240179226) (lf 1140957193)) (node (lf 1499315) (lf 1116987273641525292) (lf 1499315) (lf 1499315)) (node (lf 9076798002144061571270) (lf 8486457149184428113996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105595) (lf 1130534361507938372) (lf 2105595) (lf 2105595))) (node (node (lf 14564139157) (lf 1117018060974129252) (lf 891813892698193962) (lf 14564139157)) (node (lf 34638576148511) (lf 100061598515254) (lf 34638576148511) (lf 34638576148511)) (node (lf 15034212566) (lf 9150593984532266614870) (lf 15034212566) (lf 15034212566)) (node (lf 3244321) (lf 7453232278088559411208) (lf 3244321) (lf 3244321))) (node (node (lf 35736342749213) (lf 85767947354140) (lf 7969903271426765963326) (lf 35736342749213)) (node (lf 8412670172895966150788) (lf 1080976068271767610) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404901) (lf 1130534357481406472) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490133) (lf 855785093665898508) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205138888510980100) (lf 100064886702120) (lf 828759098526138390) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 136347495645224) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 12885770304) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 1130525563401519142) (lf 2023603) (lf 2023603))) (node (node (lf 5570224147) (lf 105562445267008) (lf 107764488110112) (lf 5570224147)) (node (lf 65424633159703) (lf 8855392013067104190508) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769417) (lf 8412724216084984234060) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 5534653800828964536328) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 6715389547731715719196) (lf 999900284157935664) (lf 85232590831888008332066826)) (node (lf 35738221944865) (lf 8265096208204882935862) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101305049) (lf 131948912394330) (lf 15101305049) (lf 15101305049)) (node (lf 3391789) (lf 1071957875511640072) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 7896161312436369653788) (lf 8781560015069509140550) (lf 12013854883)) (node (lf 1035945575395639430) (lf 125351037190202) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030076604459) (lf 1130525561656688652) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473761) (lf 7969669061156398088212) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1044926382947483668) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 9150593952646429409308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 963875879145504832) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 138001058545686) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098442) (lf 11543863340) (lf 765696601867157530) (lf 81000834017453136398098442)) (node (lf 35737416622125) (lf 100067101294636) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 14227767368) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 972874284387729456) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 1035944471588290644) (lf 7305703377987562766374) (lf 10537312389)) (node (lf 12953526455) (lf 1035922479409578028) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 9150548947436481200212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 1044916486537379848) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280084) (lf 819740900128636956) (lf 972881985465417790) (lf 85837127663781805736280084)) (node (lf 15235326147) (lf 126456051843126) (lf 15235326147) (lf 15235326147)) (node (lf 15906709733) (lf 16107044970) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 8191020978444014092300) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 7969876226739257507860) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 1116987273641295912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980237) (lf 112163071557696) (lf 13758980237) (lf 13758980237)) (node (lf 62129856946225) (lf 1130511268944838682) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81605370723245044590002182) (lf 1116992772206690358) (lf 882806692369694746) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 7896071249239915102252) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748167) (lf 1080989262411497544) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121531562716496056) (lf 1130511271360757822) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14429708439) (lf 7114276871) (lf 8781532975879558823974) (lf 14429708439)) (node (lf 94905178115550791936065562) (lf 100062672142390) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832804045) (lf 1117009263874359380) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 101164196823048) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 7822284264148849655836) (lf 999917876880851032) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 6040387642) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 137997836353544) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162443) (lf 999876089398689804) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 954848892238331932) (lf 828747003898052630) (lf 73735)) (node (lf 97318390292621) (lf 12885426216) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079629) (lf 1116998268757950528) (lf 16175079629) (lf 16175079629)) (node (lf 9445818464107210014896) (lf 16846225440) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3288473609) (lf 105557948629003) (lf 8781623041275036631066) (lf 3288473609)) (node (lf 12282388627) (lf 8265060173910305767468) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 116561923440716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105565) (lf 138004280164422) (lf 2105565) (lf 2105565))) (node (node (lf 118759605059732) (lf 1117019160485757030) (lf 127555698245674) (lf 118759605059732)) (node (lf 11732412989545260630046) (lf 1116992771199664182) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967029918) (lf 126458199326806) (lf 14967029918) (lf 14967029918)) (node (lf 3227943) (lf 7453250292487068925960) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884652048) (lf 1080949679992668188) (lf 1071984267414585406) (lf 10625756950164884652048)) (node (lf 47834058006599) (lf 116554273030202) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465828) (lf 137998104789004) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359067) (lf 8191210129628363997196) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 126450682626059) (lf 882806692101259286) (lf 1138699)) (node (lf 4228243495) (lf 15435874344) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 954875276826345544) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 138001058709546) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 112159246352456) (lf 127556100014112) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 8855401020266358947884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384981) (lf 1026932872340865100) (lf 14564384981) (lf 14564384981)) (node (lf 3260675) (lf 6493884492663606050824) (lf 3260675) (lf 3260675))) (node (node (lf 711654513434574986) (lf 7527046286976412385308) (lf 7453367408067613327408) (lf 711654513434574986)) (node (lf 106115691389105) (lf 116560447045686) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 16643981402) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 7453367386077380771848) (lf 3178801) (lf 3178801))) (node (node (lf 1417379) (lf 8486457122796149047324) (lf 1071984267951456326) (lf 1417379)) (node (lf 40136939708425) (lf 1026943867054456890) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194667) (lf 1130488178797658132) (lf 7584194667) (lf 7584194667)) (node (lf 3391845) (lf 828747003763834900) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 8781343814799604269076) (lf 155653)) (node (lf 125355869618308) (lf 8412679153700431380508) (lf 125355869618308) (lf 125355869618308)) (node (lf 1477229061188648968) (lf 1117018059967332410) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7584194637) (lf 138001058529300) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155211) (lf 136347495235595) (lf 1044939577221431318) (lf 1155211)) (node (lf 12819243183) (lf 16107044904) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 112157300195400) (lf 51132995625029) (lf 51132995625029)) (node (lf 958565) (lf 1130522265135022122) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 126452897726536) (lf 972886377069330464) (lf 14161240211)) (node (lf 105015642841239) (lf 1080958476085837868) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 126457528238156) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 8190984947447971807240) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 8486276978811053899804) (lf 7969885249331675054128) (lf 1286173)) (node (lf 140750441922736) (lf 1008906378532306998) (lf 140750441922736) (lf 140750441922736)) (node (lf 15369789603) (lf 1080987063388291168) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 1044943974328483848) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3408249) (lf 7305703368091958116372) (lf 1335431)) (node (lf 1035927981061849222) (lf 1035913683316555804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1116998268757803072) (lf 1679437) (lf 1679437)) (node (lf 62129856897071) (lf 1130522263792844822) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7526974222789667537028) (lf 100060390408199) (lf 1071941381091754010) (lf 7526974222789667537028)) (node (lf 62125695672361) (lf 963864884029112364) (lf 62125695672361) (lf 62125695672361)) (node (lf 990909030104334484) (lf 1117010363385823304) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988264583256) (lf 1130534360165761072) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1745045) (lf 1008923973335646294) (lf 972878685722574886) (lf 1745045)) (node (lf 16711622839) (lf 131952938975276) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 1117009263874228308) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 828744803935240200) (lf 3211535) (lf 3211535))) (node (node (lf 86321998758028) (lf 85766739279900) (lf 972885284000301124) (lf 86321998758028)) (node (lf 15235375299) (lf 918839882200645690) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 137999045009434) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178821) (lf 828747003226963980) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 85770966892555) (lf 7969885233938512265236) (lf 9463472261)) (node (lf 95669055742090) (lf 112155286781992) (lf 95669055742090) (lf 95669055742090)) (node (lf 14832738445) (lf 954868681233039424) (lf 14832738445) (lf 14832738445)) (node (lf 16175194345) (lf 138004279803930) (lf 16175194345) (lf 16175194345))) (node (node (lf 1302667) (lf 9328721978) (lf 7305766421785276301338) (lf 1302667)) (node (lf 864788446912544912) (lf 8855301941074556616748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976631495) (lf 868424) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007675) (lf 138004280098878) (lf 1007675) (lf 1007675))) (node (node (lf 12416376981) (lf 1138778) (lf 8781541983078813581350) (lf 12416376981)) (node (lf 4362575901) (lf 7896071254737473241142) (lf 4362575901) (lf 4362575901)) (node (lf 53332690001999) (lf 1026938369496268886) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244315) (lf 972852292208558088) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 8486367050803601473564) (lf 7305793463174249873470) (lf 10671579287)) (node (lf 117111747289221) (lf 954875276826345530) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 1130507969201946632) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440973) (lf 1044926382410612748) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1237127) (lf 1026906486007955484) (lf 127553415413782) (lf 1237127)) (node (lf 130304007577741) (lf 963886874261880872) (lf 130304007577741) (lf 130304007577741)) (node (lf 15034056848) (lf 123158187999296) (lf 15034056848) (lf 15034056848)) (node (lf 1007699) (lf 101166210834470) (lf 1007699) (lf 1007699))) (node (node (lf 11879456905) (lf 954868679756480519) (lf 101166478606368) (lf 11879456905)) (node (lf 1499191) (lf 9150503889449974857772) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 117661435084876) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018049) (lf 1130534361910591562) (lf 17249018049) (lf 17249018049))) (node (node (lf 50029859676187) (lf 136348770959466) (lf 1044943976610185258) (lf 50029859676187)) (node (lf 105565935485086) (lf 8265060179407863906358) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457348696) (lf 15033172058) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457321) (lf 1044931879700398088) (lf 3457321) (lf 3457321))) (node (node (lf 3422871587) (lf 918820091930968092) (lf 1044946177378304068) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 14227767354) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355549880548) (lf 1130500272888872972) (lf 136355549880548) (lf 136355549880548)) (node (lf 3211615) (lf 7969885229540465754124) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 972858889278324756) (lf 286731)) (node (lf 56628540153895) (lf 1026906483659063324) (lf 56628540153895) (lf 56628540153895)) (node (lf 50032947060803) (lf 131948912394298) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315497005) (lf 1130525562193559572) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 864785690750451719) (lf 8191237156723686408214) (lf 1155085)) (node (lf 16040452267) (lf 819749695013699628) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 963886874261880904) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 101166881873968) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 954875280248963148) (lf 127557845057568) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 1008900881645305900) (lf 135801968320663) (lf 135801968320663)) (node (lf 52233044189211) (lf 9150666036628746534988) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211529) (lf 6124985639985762959368) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521691) (lf 94568469331996) (lf 7969903263730184568880) (lf 51129505521691)) (node (lf 5033730115) (lf 12214550582) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520133) (lf 1117018059967381604) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359035) (lf 1044957168468213768) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3506553) (lf 891813891221798932) (lf 1597579)) (node (lf 162730942472230) (lf 131951865233436) (lf 162730942472230) (lf 162730942472230)) (node (lf 12249124504285601153092) (lf 918839883140268096) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13503521126143398363182) (lf 137999044313114) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 139271) (lf 963870385144250422) (lf 828755800259641370) (lf 139271)) (node (lf 62126769446953) (lf 94565114003500) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232775720983) (lf 131948912263240) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456473) (lf 138001998348358) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256632915856606773254) (lf 117657073172566) (lf 7305766428382346068006) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 918834384642457654) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 8855446078252865290324) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 1044917586049024008) (lf 3326223) (lf 3326223))) (node (node (lf 120956816359564) (lf 1008892084880883740) (lf 909835988728627270) (lf 120956816359564)) (node (lf 55531042021443) (lf 1026926274868150330) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219110) (lf 138002266234954) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227975) (lf 8781343810401557757964) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 85770966990876) (lf 8191264177221939052564) (lf 10000375941)) (node (lf 33538393350187) (lf 7114014760) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854107422429315212) (lf 8265105220901695832128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177961) (lf 138000520839200) (lf 16175177961) (lf 16175177961))) (node (node (lf 1433759) (lf 9060565050) (lf 1044939577489866778) (lf 1433759)) (node (lf 1080969475564880016) (lf 1026915279751938092) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122609976533143) (lf 954875277229064268) (lf 122609976533143) (lf 122609976533143)) (node (lf 892989) (lf 1130522266879852612) (lf 892989) (lf 892989))) (node (node (lf 14564139159) (lf 15033524320) (lf 1044957170481479718) (lf 14564139159)) (node (lf 35738356244527) (lf 918834384642572342) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393488019486) (lf 8412724221582542372950) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490077) (lf 828753600028393480) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 918820090991411228) (lf 8191246185913173721150) (lf 14966579351)) (node (lf 954875284410613892) (lf 1026932871938015290) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076843046387410583718) (lf 1130522262853320712) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391829) (lf 7305703363693911605260) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40134925950981) (lf 1116978478555529244) (lf 7305658333195195957270) (lf 40134925950981)) (node (lf 3288719403) (lf 14227767336) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 126456722931776) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 1130512369261789222) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 963875879145439243) (lf 891809487940616224) (lf 1543675923)) (node (lf 34638307581975) (lf 8265096202707324796972) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 1080976068271882316) (lf 53332287332425) (lf 53332287332425)) (node (lf 1157561459784024256) (lf 1130534363252768862) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 50031738740763) (lf 16644137080) (lf 882806693846089776) (lf 50031738740763)) (node (lf 35738356260913) (lf 112162400469046) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101321437) (lf 15301640282) (lf 15101321437) (lf 15101321437)) (node (lf 3260715) (lf 972878683709308936) (lf 3260715) (lf 3260715))) (node (node (lf 1466531) (lf 918820093004709916) (lf 7969903275824812474438) (lf 1466531)) (node (lf 127008023044291) (lf 1117010363385823290) (lf 127008023044291) (lf 127008023044291)) (node (lf 59930564976683) (lf 891789700288266252) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375457) (lf 1044957168736649228) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548899) (lf 3408241) (lf 7231871355800711905300) (lf 548899)) (node (lf 88859811084653856798556166) (lf 8412724189696705167388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 16643981370) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676941) (lf 1130494776001740822) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 94567328989228) (lf 1044943975268007958) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 8412535047308448284716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112149942421) (lf 116555346772040) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 1130511270421233712) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408787) (lf 963886877550231636) (lf 8781415882289246978086) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 8855464070661142249516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 8412679184486756958292) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7453151213295266594824) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 7527091322972686172188) (lf 882809992917844030) (lf 18143888187405)) (node (lf 13356277955) (lf 123157516910646) (lf 13356277955) (lf 13356277955)) (node (lf 1603345246266892356) (lf 136354743648356) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3277119) (lf 7231790286609372577804) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 1044939577087213588) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 1008900880973791272) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980293) (lf 918839884214009920) (lf 13758980293) (lf 13758980293)) (node (lf 131957436235950) (lf 1130500273828397082) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 385055) (lf 1035927979182309430) (lf 828759098794573850) (lf 385055)) (node (lf 91882494649641645491191824) (lf 864785691287486508) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641372183) (lf 1117015860944044104) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315186392) (lf 138003608961118) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 84023517546408279781031942) (lf 14362435670) (lf 7305793449980110340134) (lf 84023517546408279781031942)) (node (lf 94905178124558541550665770) (lf 1008906378532044854) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305045) (lf 9150611997831264501844) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 1044919785072312328) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 10469457948) (lf 1071965575314260038) (lf 4228128799)) (node (lf 55531042086981) (lf 12885426234) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 1130484879457419272) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408201) (lf 855760899175350284) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221666949) (lf 864776899690758172) (lf 1044957169273520148) (lf 13221666949)) (node (lf 33538393350157) (lf 105559156588584) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 1008911876090445888) (lf 6375989319) (lf 6375989319)) (node (lf 141303419314353) (lf 138001997414432) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214731789) (lf 1105978) (lf 7969885237237047148570) (lf 2214731789)) (node (lf 1466531) (lf 11543314476) (lf 1466531) (lf 1466531)) (node (lf 8191327264458147414166) (lf 954875278302806092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056429) (lf 1130514570432561222) (lf 2056429) (lf 2056429))) (node (node (lf 14564139145) (lf 15301959780) (lf 909828291207708714) (lf 14564139145)) (node (lf 96111964126363120197550110) (lf 1008906378532159542) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269340830) (lf 123159664394326) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277089) (lf 1044926382142177288) (lf 3277089) (lf 3277089))) (node (node (lf 35736342732817) (lf 1008892084880998428) (lf 1044946176975650878) (lf 35736342732817)) (node (lf 1026937276964839556) (lf 1117004865827602490) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136904835916005) (lf 1130484879725854732) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359063) (lf 891813890684928012) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605864921497911300) (lf 116557292929064) (lf 7231916392896497319958) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 737320) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 9150666030031676768320) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 138004279902246) (lf 2056419) (lf 2056419))) (node (node (lf 5570256915) (lf 1116998269764829248) (lf 108863999754272) (lf 5570256915)) (node (lf 11437512784544503578662) (lf 116559775957036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691792317210438565960) (lf 1008918473831350348) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3219847) (lf 5682227753418909384712) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897477251082) (lf 774704901707366428) (lf 127555698294832) (lf 85232590957989897477251082)) (node (lf 1441187619047702576) (lf 8412670160794827784246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17248821465) (lf 136347495776346) (lf 17248821465) (lf 17248821465)) (node (lf 3440941) (lf 7305766411889671651336) (lf 3440941) (lf 3440941))) (node (node (lf 15235080355) (lf 954848888949997596) (lf 1044953874094030918) (lf 15235080355)) (node (lf 126458200121478) (lf 7114276922) (lf 126458200121478) (lf 126458200121478)) (node (lf 58830516477995) (lf 138004279689228) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490145) (lf 8191029990041315360788) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 8781397857995132813332) (lf 1204357)) (node (lf 127005875298467) (lf 123155772080156) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 1008911876090298432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 1130507970141470742) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 86321394720901) (lf 100059450884103) (lf 101165404782618) (lf 86321394720901)) (node (lf 35737416622121) (lf 864785690750566444) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330671253) (lf 1008923970718318664) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 972874284790382640) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286293) (lf 116557561544788) (lf 855785095410728998) (lf 1286293)) (node (lf 1515703) (lf 1080958476085968940) (lf 1515703) (lf 1515703)) (node (lf 104576584816600607743361050) (lf 117661971955796) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260685) (lf 8781316786604770230280) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 8264961085922410414108) (lf 999903583229689918) (lf 86322065875085)) (node (lf 13624729795) (lf 12214681654) (lf 13624729795) (lf 13624729795)) (node (lf 15638241477) (lf 16643981418) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 1044916486805815308) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 8191237155624174780436) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 11543085096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 7896161332227578953792) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713644) (lf 1130512368456482842) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1187979) (lf 12214951990) (lf 972878684917268506) (lf 1187979)) (node (lf 132504104607919) (lf 8265006130714777223212) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110881991) (lf 1117018059967332424) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153058409375531192) (lf 1130512370872401982) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14429905047) (lf 9329000538) (lf 7453376409769309945894) (lf 14429905047)) (node (lf 4362575931) (lf 12214288438) (lf 4362575931) (lf 4362575931)) (node (lf 14832803997) (lf 14227947604) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 855758700152094728) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 7896071240443822080028) (lf 127557845844056) (lf 6375596059)) (node (lf 117111747289283) (lf 125351037042746) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 1130494775062216712) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195211) (lf 127552744325132) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 963856091224653852) (lf 7231817313704694988822) (lf 188423)) (node (lf 11611234445) (lf 123151745351720) (lf 11611234445) (lf 11611234445)) (node (lf 15101173905) (lf 12885639232) (lf 15101173905) (lf 15101173905)) (node (lf 1007735) (lf 138004682096672) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 105562444988480) (lf 101166210138144) (lf 3288604689)) (node (lf 1515699) (lf 8412634126500250615852) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 963882476483821644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1941725) (lf 1130534361642156102) (lf 1941725) (lf 1941725))) (node (node (lf 972878684649324680) (lf 15436144742) (lf 8191210146121038413866) (lf 972878684649324680)) (node (lf 106115691372703) (lf 12214403126) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 1117010363385987158) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 1044928581165465608) (lf 3260711) (lf 3260711))) (node (node (lf 87046201075363972919820304) (lf 1116978477548503068) (lf 7453376426261984362564) (lf 87046201075363972919820304)) (node (lf 56630151028807) (lf 1008922871206674490) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117024664621465828) (lf 1130494775330652172) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391835) (lf 1044939576550342668) (lf 3391835) (lf 3391835)))) (node (node (node (lf 106507) (lf 126453166161960) (lf 891813891356016662) (lf 106507)) (node (lf 7449468967) (lf 131948912394280) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 963882476215304264) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 1130507971483648042) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 112155286896651) (lf 891820483057057824) (lf 14161191059)) (node (lf 105015777091751) (lf 9150548925446248644652) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930391) (lf 8855464088253328293964) (lf 136904298930391) (lf 136904298930391)) (node (lf 3285391) (lf 828739306377019400) (lf 3285391) (lf 3285391))) (node (node (lf 711654513434574986) (lf 7822194192156302082076) (lf 7969876242132420296752) (lf 711654513434574986)) (node (lf 141300197695665) (lf 963870381855916086) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 1026943867457142880) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 1044942874816839688) (lf 3211569) (lf 3211569))) (node (node (lf 1876131) (lf 954848890023739420) (lf 1044953874362466378) (lf 1876131)) (node (lf 48933166964745) (lf 123152416636986) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 137998641659924) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 7010456383720266088468) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 101165002129428) (lf 286725)) (node (lf 1368103) (lf 963856089278496796) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 15301640250) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 1130507970007253012) (lf 7584194605) (lf 7584194605))) (node (node (lf 1269899) (lf 1105960) (lf 7305793441184017317910) (lf 1269899)) (node (lf 16040468655) (lf 16643981352) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 1080976068271767624) (lf 46734814781461) (lf 46734814781461)) (node (lf 958549) (lf 1130525563669954602) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 9329000520) (lf 999907975236206624) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 11543461932) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 1080976068272013388) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 1044912088490803208) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 774704904928591900) (lf 8191246178216592326704) (lf 18143888236565)) (node (lf 140750441873584) (lf 1026920777310224438) (lf 140750441873584) (lf 140750441873584)) (node (lf 15504007363) (lf 15033253984) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 7969903241739952013320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3424633) (lf 1044931880505704468) (lf 1597575)) (node (lf 1035927981531652230) (lf 126454307012636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 42336231399437) (lf 12885491776) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 1130525562327777302) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046280383705464964) (lf 100064886849590) (lf 828753601236353050) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 94564040261676) (lf 62126769446957) (lf 62126769446957)) (node (lf 990910679573102740) (lf 14362001480) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 206716307161204) (lf 138001461477438) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14295474325) (lf 1026938372113596502) (lf 999900283486847014) (lf 14295474325)) (node (lf 1581241) (lf 136350985551916) (lf 1581241) (lf 1581241)) (node (lf 6241869853) (lf 14227816532) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 7305586267904576503816) (lf 3244303) (lf 3244303))) (node (node (lf 120956816408724) (lf 954848888547131420) (lf 999906881764573252) (lf 120956816408724)) (node (lf 8338874188302428700867) (lf 954868679756480570) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65428391780391) (lf 137999850315814) (lf 65428391780391) (lf 65428391780391)) (node (lf 3195205) (lf 7010456379322219577356) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 117656804573195) (lf 8191246162823429537812) (lf 10000343173)) (node (lf 94569476931722) (lf 116553870164008) (lf 94569476931722) (lf 94569476931722)) (node (lf 15906480269) (lf 8855392024062220468288) (lf 15906480269) (lf 15906480269)) (node (lf 132507192074417) (lf 1130534358689366042) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433739) (lf 9328869434) (lf 7453340374375221149722) (lf 1433739)) (node (lf 1080969475564880044) (lf 9150449846254446313516) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122609976631447) (lf 1117024657037197384) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007725) (lf 1130534361105285182) (lf 1007725) (lf 1007725))) (node (node (lf 14563860629) (lf 123154631311456) (lf 7969903258232626429990) (lf 14563860629)) (node (lf 4094009373) (lf 8265006136212335362102) (lf 4094009373) (lf 4094009373)) (node (lf 53332690001951) (lf 117654858448982) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277083) (lf 999873890375434248) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 864776897476165660) (lf 8191237178713918963774) (lf 12819095707)) (node (lf 125907840311429) (lf 963882476215304250) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394310) (lf 1130511267736879112) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457357) (lf 828755799320117260) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1368199) (lf 1026906486276390940) (lf 828753600967917590) (lf 1368199)) (node (lf 15906218125) (lf 1008922871206674472) (lf 15906218125) (lf 15906218125)) (node (lf 16107798672) (lf 1026926275271098432) (lf 16107798672) (lf 16107798672)) (node (lf 811091) (lf 138001058676774) (lf 811091) (lf 811091))) (node (node (lf 1187977) (lf 954868679756480523) (lf 891806189405683744) (lf 1187977)) (node (lf 34638307680295) (lf 112161729380396) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348809) (lf 1008918473160212556) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952545) (lf 138004280311896) (lf 17248952545) (lf 17248952545))) (node (node (lf 32437539397651) (lf 1138794) (lf 8781541985277836836906) (lf 32437539397651)) (node (lf 864796144030826654) (lf 8412634131997808754742) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738600517664) (lf 1035953265466703962) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522857) (lf 855785093397463048) (lf 3522857) (lf 3522857))) (node (node (lf 6644097059) (lf 8265060165114212745244) (lf 1044953873959813188) (lf 6644097059)) (node (lf 98531217821732469624815622) (lf 1008923970718318650) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030211084363) (lf 138001058463756) (lf 61030211084363) (lf 61030211084363)) (node (lf 3277151) (lf 1044943974596919308) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 999880487445200916) (lf 548875)) (node (lf 30239724199971) (lf 85769021243420) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829040083011) (lf 136347495776314) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175177957) (lf 1130534358286712852) (lf 16175177957) (lf 16175177957))) (node (node (lf 24740152582149) (lf 864785690750451723) (lf 1044942875756363798) (lf 24740152582149)) (node (lf 12819226791) (lf 7527091331768779194412) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632852) (lf 116554273030216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 138001058758704) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039678052057092) (lf 1026932874287022156) (lf 127558247759904) (lf 1243039678052057092)) (node (lf 7010591510958326464662) (lf 8855446056262632734764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398212635) (lf 136353133035596) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 6493920521460625080328) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 819740897981153308) (lf 1044953872617635888) (lf 15944730714125)) (node (lf 5033746499) (lf 8412724203990356328502) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426180) (lf 15301689444) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391803) (lf 1071984263790706696) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3539321) (lf 972878684514615316) (lf 1335443)) (node (lf 162730472685576) (lf 136349911810076) (lf 162730472685576) (lf 162730472685576)) (node (lf 12249124504285601153036) (lf 8265060184905422045248) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16108085478) (lf 1130494776270176282) (lf 16108085478) (lf 16108085478))) (node (node (lf 253969) (lf 100064886997046) (lf 7010528444612839030810) (lf 253969)) (node (lf 62125695639569) (lf 1080958476085575724) (lf 62125695639569) (lf 62125695639569)) (node (lf 48934106488855) (lf 136347495645256) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185305) (lf 138002266783818) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10256777031044682629126) (lf 1080981567373705302) (lf 7969849215037097885734) (lf 10256777031044682629126)) (node (lf 34638710399003) (lf 954863182198292534) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820749) (lf 9150593983432754987092) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 693629111553441800) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 1026906483658801180) (lf 972886383511928902) (lf 1302559)) (node (lf 46734412161093) (lf 105560230330426) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238163494748198) (lf 138003608412254) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260743) (lf 747674506507845644) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155205) (lf 774704907143184412) (lf 1044946174157078548) (lf 1155205)) (node (lf 26941055131661) (lf 131948912001064) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 963875880487796800) (lf 5302214727) (lf 5302214727)) (node (lf 132507057856689) (lf 16845832224) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 783713206245867654) (lf 9329000506) (lf 8781505947684724785178) (lf 783713206245867654)) (node (lf 1080969475564863632) (lf 94565114118188) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804653068439) (lf 8265096220299510841420) (lf 135804653068439) (lf 135804653068439)) (node (lf 761917) (lf 1130525565414785092) (lf 761917) (lf 761917))) (node (node (lf 12416360585) (lf 1035953267681312868) (lf 828759099868315690) (lf 12416360585)) (node (lf 35738356211759) (lf 954863182198407222) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913148743045081579550) (lf 1008923971389489238) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178785) (lf 7231871349203642138632) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 954848888547246108) (lf 1044943977952362558) (lf 14966841503)) (node (lf 1026932878448541828) (lf 1035940071326974010) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 1130525561388253192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424597) (lf 8191147079233580695564) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40134926016521) (lf 1116978478823964700) (lf 1044926383081701398) (lf 40134926016521)) (node (lf 3288719399) (lf 1008923970718318632) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 1080969471202246720) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 1130514568285077542) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 105562445135936) (lf 127555160375328) (lf 1812111379)) (node (lf 65425170161703) (lf 8412670155297269645356) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 1117004865827717196) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 138004683096174) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 963856087935942684) (lf 891813893100847152) (lf 50031738707987)) (node (lf 35738356260897) (lf 7896161326730020814902) (lf 35738356260897) (lf 35738356260897)) (node (lf 15101321433) (lf 126450951569498) (lf 15101321433) (lf 15101321433)) (node (lf 3309867) (lf 999900281473581064) (lf 3309867) (lf 3309867))) (node (node (lf 1859747) (lf 9150503880653881835548) (lf 8191264204709729747014) (lf 1859747)) (node (lf 117661100425350) (lf 14362001466) (lf 117661100425350) (lf 117661100425350)) (node (lf 61030076801099) (lf 1130512367516958732) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408225) (lf 7231799298206673846292) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 7305658332095684329492) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 8486511165991677591580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 918839882200711232) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 1130496975025029142) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 1080958477897957420) (lf 1044953870872805398) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 819749697295401004) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 1080980466318344264) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 1130512369932877872) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 116557561413716) (lf 828759099599880230) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 9150611975841031946284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 963886875604074580) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 7969660047360073564168) (lf 3178765) (lf 3178765))) (node (node (lf 33537319477261) (lf 7822239228152575868956) (lf 891817192172601406) (lf 33537319477261)) (node (lf 13624713411) (lf 1026920777712959542) (lf 13624713411) (lf 13624713411)) (node (lf 15638241507) (lf 136354877866086) (lf 15638241507) (lf 15638241507)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3391869) (lf 7305793440084505690132) (lf 1089541)) (node (lf 58827831877675) (lf 1035922479140667432) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738507) (lf 8855355995265201438784) (lf 14832738507) (lf 14832738507)) (node (lf 16040902830) (lf 138001058578458) (lf 16040902830) (lf 16040902830))) (node (node (lf 647199) (lf 100064887128118) (lf 7305703371390492999706) (lf 647199)) (node (lf 91882494649641645491159056) (lf 7527136367765052981292) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151174) (lf 15033172040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315186360) (lf 16846225592) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642899) (lf 123154631229530) (lf 8191237165519779430438) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 1026920777309962294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305037) (lf 125358553464916) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 747672307484590088) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 864776895194464284) (lf 999910180299456586) (lf 6375612447)) (node (lf 55531042021381) (lf 116553870278714) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777063) (lf 1130485978969063432) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457353) (lf 891789696731185164) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1613957) (lf 85771235688476) (lf 1071984264596013076) (lf 1613957)) (node (lf 11068532865974057410602) (lf 1008911876090232872) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449731143) (lf 1026926274868363328) (lf 7449731143) (lf 7449731143)) (node (lf 16175145137) (lf 138002265882656) (lf 16175145137) (lf 16175145137))) (node (node (lf 3288473613) (lf 1138746) (lf 7969903251635556663322) (lf 3288473613)) (node (lf 1466515) (lf 7822338316140471222316) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571222) (lf 8855392030659290234956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056413) (lf 1130522267014070342) (lf 2056413) (lf 2056413))) (node (node (lf 101165137297544) (lf 126453166194790) (lf 972878685991010346) (lf 101165137297544)) (node (lf 11732417495893935505438) (lf 1026920777310076982) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15034212510) (lf 1026938369899003990) (lf 15034212510) (lf 15034212510)) (node (lf 3162407) (lf 6494019600652427411464) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 1026906483658915868) (lf 1044953873557159998) (lf 53330676293661)) (node (lf 1630279) (lf 13690830906) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 1130485979237498892) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424599) (lf 127555697999884) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205152083120300038) (lf 117656804573224) (lf 7305703369191469744150) (lf 9740205152083120300038)) (node (lf 4228243499) (lf 15033172008) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 131954281152576) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 12885426187) (lf 15570763808) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 8265105209906579554348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987498056) (lf 9150593979034708475980) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3227907) (lf 630578716770140168) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 7084324429206577840156) (lf 1071957878195994672) (lf 85232590957989897410068490)) (node (lf 1441187619047702560) (lf 8855392018564662329398) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1153045214564942040) (lf 868442) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457325) (lf 1044939576281907208) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 8265096193911231774748) (lf 1044957172628963398) (lf 12013887651)) (node (lf 1035945575395639430) (lf 136347495645242) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133265261609034) (lf 1130534357749841932) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3514795) (lf 1044917586854330388) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 7231889370199221420052) (lf 1335429)) (node (lf 127005875364007) (lf 1026906484061798428) (lf 127005875364007) (lf 127005875364007)) (node (lf 112163810721930) (lf 1026926274868215872) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856929871) (lf 1130511268676403222) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552835717) (lf 100064886734902) (lf 855768595756744730) (lf 112711552835717)) (node (lf 62126769446959) (lf 94562832302124) (lf 62126769446959) (lf 62126769446959)) (node (lf 990910679573217476) (lf 1026938369496236104) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577781943) (lf 1130522265537675312) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295474325) (lf 1117009264881107028) (lf 882806693175001126) (lf 14295474325)) (node (lf 16711622839) (lf 1116987273641803820) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 1008922871206723668) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 5682272789415183171592) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230805) (lf 8412535038512355262492) (lf 127556101013566) (lf 121506572230805)) (node (lf 14161600707) (lf 131953610063926) (lf 14161600707) (lf 14161600707)) (node (lf 15906676933) (lf 136355548954736) (lf 15906676933) (lf 15906676933)) (node (lf 3506497) (lf 7231799293808627335180) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1044942875622146068) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 1026920777309929512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14832738501) (lf 8265096213702441074752) (lf 14832738501) (lf 14832738501)) (node (lf 1657386792662171696) (lf 1130514567479771162) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1187975) (lf 105557411708935) (lf 999900282681540634) (lf 1187975)) (node (lf 132504104607917) (lf 8412580083304722071596) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110881943) (lf 15301640264) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056315) (lf 1130514569895690302) (lf 2056315) (lf 2056315))) (node (node (lf 118209782145171) (lf 136348502523994) (lf 7969885243834116915238) (lf 118209782145171)) (node (lf 4094124077) (lf 864791188845625398) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 9150666041026793046100) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 882780298318970888) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 864776896402423836) (lf 127558248497246) (lf 4228112407)) (node (lf 125907840311491) (lf 131948912115770) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 1130496974085505032) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293515) (lf 828753600296828940) (lf 3293515) (lf 3293515)))) (node (node (node (lf 319495) (lf 963856091493089308) (lf 7305604289999667413014) (lf 319495)) (node (lf 15906218155) (lf 136347495497768) (lf 15906218155) (lf 15906218155)) (node (lf 16174915729) (lf 8412724209487914467392) (lf 16174915729) (lf 16174915729)) (node (lf 974947) (lf 1130496976098770982) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 918839882200645639) (lf 882796790993436704) (lf 9731940489)) (node (lf 1466517) (lf 8486421102795223040044) (lf 1466517) (lf 1466517)) (node (lf 1777753) (lf 8265105227498765598796) (lf 1777753) (lf 1777753)) (node (lf 140754267504860) (lf 1130522267282505802) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 118759605059720) (lf 15435874315) (lf 1044939578563608618) (lf 118759605059720)) (node (lf 864796144030826654) (lf 7822338321638029361206) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690051105) (lf 14362165334) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309863) (lf 828759097586614280) (lf 3309863) (lf 3309863))) (node (node (lf 10625756967207516225552) (lf 10469572636) (lf 8191246189211708604484) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 1026937269984591930) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957033582820) (lf 1130496974353940492) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440987) (lf 7305793435686459179020) (lf 3440987) (lf 3440987)))) (node (node (node (lf 221195) (lf 9329000488) (lf 972878684648833046) (lf 221195)) (node (lf 7449600047) (lf 136347495776296) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 112156226453576) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 1130511270018580522) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 117656804573256) (lf 999906875724562464) (lf 10403111059)) (node (lf 105015777091735) (lf 117659287601196) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 9150611993433217990732) (lf 15101272279) (lf 15101272279)) (node (lf 3318163) (lf 7231754255613330292744) (lf 3318163) (lf 3318163))) (node (node (lf 86871888846986) (lf 7895981168451274506268) (lf 8191237171017337569328) (lf 86871888846986)) (node (lf 106115624272048) (lf 8265105215404137693238) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 8855464099248444571744) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 7453376393276635529224) (lf 3244337) (lf 3244337))) (node (node (lf 1417349) (lf 9150539909450900865052) (lf 1071984268219891786) (lf 1417349)) (node (lf 48933166948361) (lf 1080987063388209210) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742797) (lf 1130494775867523092) (lf 7315742797) (lf 7315742797)) (node (lf 3457381) (lf 7231817312605183361044) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 855765297221861396) (lf 548869)) (node (lf 30239321546787) (lf 117658213859356) (lf 30239321546787) (lf 30239321546787)) (node (lf 50033081294923) (lf 126450951569466) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693645) (lf 1130514567077117972) (lf 7315693645) (lf 7315693645))) (node (node (lf 1400971) (lf 1138728) (lf 7453367393773962166294) (lf 1400971)) (node (lf 11745452199) (lf 819749694074175532) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076869) (lf 1117004865827602504) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 138004279935018) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1105992) (lf 127556636950560) (lf 1220629)) (node (lf 135802505322663) (lf 8412724198492798189612) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454570708) (lf 1117004865827848268) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3383707) (lf 5534689829625983565832) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 8855211860285916020764) (lf 1044943977012838448) (lf 18143888236557)) (node (lf 1597507) (lf 100062672404534) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 136354475212896) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 1044946173351772168) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3449251) (lf 855785094202769428) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1116978477548781596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688525) (lf 7822338327135587500096) (lf 51132458688525) (lf 51132458688525)) (node (lf 110620845065368920025317422) (lf 138004279771158) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980976582794) (lf 954863185889493046) (lf 7305658335394219212826) (lf 7527046286980976582794)) (node (lf 62125695672337) (lf 1008900880973905964) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 125351037190216) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583256) (lf 107764488511556) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295408773) (lf 1035945571099918422) (lf 127555698212902) (lf 14295408773)) (node (lf 16711688377) (lf 864791188308705334) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 8412724220483030745172) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 7453160220494521352200) (lf 3260687) (lf 3260687))) (node (node (lf 120956816408716) (lf 963856087936090140) (lf 127556503666756) (lf 120956816408716)) (node (lf 1613893) (lf 105559156588602) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 138000118751274) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 7305604284502109274124) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122437) (lf 123154362793995) (lf 1044943975133790228) (lf 1122437)) (node (lf 95668988559498) (lf 6040272936) (lf 95668988559498) (lf 95668988559498)) (node (lf 121509793800333) (lf 116561118134336) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248952559) (lf 137999849668640) (lf 17248952559) (lf 17248952559))) (node (node (lf 1302663) (lf 125353654517818) (lf 7969849208440028119066) (lf 1302663)) (node (lf 1080961229026328720) (lf 105564659515436) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 16107044936) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007709) (lf 1130512371275055172) (lf 1007709) (lf 1007709))) (node (node (lf 12416376969) (lf 1117015861950873696) (lf 1044946175365038118) (lf 12416376969)) (node (lf 1564735) (lf 8412580088802280210486) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 1117010363385856086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 127552475889672) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 9150449837458353291292) (lf 7453376422963449479230) (lf 14966579355)) (node (lf 125908377182341) (lf 112156226453562) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266394278) (lf 1130512367248523272) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490125) (lf 7453250294686092181516) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1630343) (lf 1035913685262712860) (lf 7010510428015306260502) (lf 1630343)) (node (lf 1062946280693907596) (lf 116555346772008) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131956429389968) (lf 125357211287616) (lf 131956429389968) (lf 131956429389968)) (node (lf 679987) (lf 1130507971215212582) (lf 679987) (lf 679987))) (node (node (lf 1450129) (lf 954868683447631936) (lf 127554757672992) (lf 1450129)) (node (lf 34638307680279) (lf 7896161321232462676012) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769431) (lf 1026932871938129996) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952513) (lf 1130534362850115672) (lf 17248952513) (lf 17248952513))) (node (node (lf 50029725442067) (lf 1117024658043895920) (lf 1044953872214982698) (lf 50029725442067)) (node (lf 105015575691422) (lf 8486421108292781178934) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457348640) (lf 125351439925338) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195179) (lf 882806691161735176) (lf 3195179) (lf 3195179))) (node (node (lf 1368227) (lf 8412634117704157593628) (lf 1044957172494745668) (lf 1368227)) (node (lf 98531217821735768226848774) (lf 1026938369496236090) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030211084331) (lf 1130507969470382092) (lf 61030211084331) (lf 61030211084331)) (node (lf 3318163) (lf 1044946173620207628) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 127553281196052) (lf 286739)) (node (lf 56628540137507) (lf 1116978477548650524) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979623499) (lf 868410) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177933) (lf 1130488178931875862) (lf 16175177933) (lf 16175177933))) (node (node (lf 24740957921293) (lf 864785695783780396) (lf 7969885235038023893014) (lf 24740957921293)) (node (lf 16040452263) (lf 7822239236948668891180) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 1008922871206674504) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798679) (lf 855780694075883568) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243039678521843716) (lf 112159515033676) (lf 828755801064947750) (lf 1243039678521843716)) (node (lf 9076653869361651925158) (lf 123156845821996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905995) (lf 963886874530332756) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260681) (lf 828743704423596040) (lf 3260681) (lf 3260681))) (node (node (lf 33537051025429) (lf 7084369465202851627036) (lf 8781623053369664536624) (lf 33537051025429)) (node (lf 5570617411) (lf 8855446061760190873654) (lf 5570617411) (lf 5570617411)) (node (lf 1603345246266892386) (lf 9150666049822886068324) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3522875) (lf 828743704692031500) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3187075) (lf 127555698065428) (lf 1597587)) (node (lf 162730942472200) (lf 864785690750451752) (lf 162730942472200) (lf 162730942472200)) (node (lf 100344827939107644646129676) (lf 8412634137495366893632) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957436235950) (lf 765696606900404250) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 385041) (lf 1008906381418037302) (lf 7453250302382673575962) (lf 385041)) (node (lf 91880723694654925561987088) (lf 1116987273641410604) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641470535) (lf 737352) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303956054201) (lf 118759604789336) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256777044238822162438) (lf 1117010364392734806) (lf 1044939578295173158) (lf 10256777044238822162438)) (node (lf 34638576115739) (lf 963870381587251254) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820701) (lf 123159530176596) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 828747002958528520) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 85769020981276) (lf 999907981276201030) (lf 2214846491)) (node (lf 55530505183301) (lf 1080969471201902650) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 138004682154094) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 792710503452639244) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 8191327227616722354196) (lf 13221601413)) (node (lf 59926672416811) (lf 475176) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989323) (lf 8855401031261475225664) (lf 6375989323) (lf 6375989323)) (node (lf 16175177905) (lf 138001460477984) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187857) (lf 131950724382778) (lf 7305793443383040573466) (lf 1187857)) (node (lf 3959873587) (lf 1080958476085690412) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 8412670172889455689804) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020074998952721350716) (lf 138004280148036) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 14563844233) (lf 125353654567012) (lf 7305703380186586021930) (lf 14563844233)) (node (lf 34638576148527) (lf 963870381587365942) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025162911) (lf 8855446079352376918102) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211553) (lf 7305658325498614562824) (lf 3211553) (lf 3211553))) (node (node (lf 999903581552459926) (lf 963856087936204828) (lf 8781541996272953114686) (lf 999903581552459926)) (node (lf 1026937276495052932) (lf 112157300195386) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870067985174806694) (lf 138004279656456) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 1044931879968833548) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740061023700435124228) (lf 10470121500) (lf 828755799991205910) (lf 9740061023700435124228)) (node (lf 4228259887) (lf 14362001448) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1116998268758081600) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 1130522264866586662) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 1008911878976176192) (lf 104465953177632) (lf 1812127763)) (node (lf 65425170161687) (lf 954857686116761644) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865737) (lf 13690945612) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 5460866824533992112136) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 1008892084880736284) (lf 972878686393663536) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 954863182601158710) (lf 35738356162593) (lf 35738356162593)) (node (lf 17248821471) (lf 15435874394) (lf 17248821471) (lf 17248821471)) (node (lf 3326251) (lf 127555697967112) (lf 3326251) (lf 3326251))) (node (node (lf 11476983971) (lf 112160655638556) (lf 1044946177512521798) (lf 11476983971)) (node (lf 126457193447558) (lf 123151745499194) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076801067) (lf 1130514566540247052) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440993) (lf 7305586274501646270484) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 8191102047635353419796) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 1008892085552283676) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 954868679756546112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 1130500273559961622) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 1116987274916986924) (lf 1071984264730230806) (lf 81000834017446539126980612)) (node (lf 26941189365801) (lf 8855256905078282829868) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510599237781) (lf 1117009263874179144) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130775) (lf 1130514568956166192) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408787) (lf 1026937272333533268) (lf 7231916401692590342182) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 125355869110316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 8855401042256591503444) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195149) (lf 8191020976244990836744) (lf 3195149) (lf 3195149))) (node (node (lf 51129505521677) (lf 7896026204447548293148) (lf 909831590682116158) (lf 51129505521677)) (node (lf 14161584323) (lf 125356540198966) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 1117024657037197418) (lf 15369789637) (lf 15369789637)) (node (lf 3375425) (lf 7969660049559096819724) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3416479) (lf 7453367392674450538516) (lf 872488965)) (node (lf 32438747488291) (lf 94565113888808) (lf 32438747488291) (lf 32438747488291)) (node (lf 15906480331) (lf 9150503900445091135552) (lf 15906480331) (lf 15906480331)) (node (lf 1974385) (lf 1130507970409906202) (lf 1974385) (lf 1974385))) (node (node (lf 647215) (lf 1080963975456096310) (lf 855785094605422618) (lf 647215)) (node (lf 106114751783085) (lf 7822284272944942678060) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511405016791359471638) (lf 125351439925320) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058410315055288) (lf 138004682702958) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12282224791) (lf 126453166162010) (lf 1044942876830105638) (lf 12282224791)) (node (lf 94905178124558541550600218) (lf 1035927976698921014) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304989) (lf 1080980466318524500) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 792708304429383688) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 7527136358968959959068) (lf 127556906319946) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 117653516124218) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 1130488177992351752) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490121) (lf 972854491231813644) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1105927) (lf 954848891969896476) (lf 6125012669280108625942) (lf 1105927)) (node (lf 11068532865974057410572) (lf 1116998268757737512) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7449862223) (lf 105560230543424) (lf 7449862223) (lf 7449862223)) (node (lf 17248952497) (lf 138003608223776) (lf 17248952497) (lf 17248952497))) (node (node (lf 2214731785) (lf 105557948628999) (lf 1044953871141240858) (lf 2214731785)) (node (lf 12282388643) (lf 7896125292435443646508) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 9150539935839179931724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105581) (lf 1130525565549002822) (lf 2105581) (lf 2105581))) (node (node (lf 118757323341960) (lf 1080990363735162982) (lf 999900283755282474) (lf 118757323341960)) (node (lf 11732417495893667069982) (lf 1080963973643829302) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269340830) (lf 8855464093750886432854) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211559) (lf 7305676339897124077576) (lf 3211559) (lf 3211559))) (node (node (lf 10625612834976808796176) (lf 85769021095964) (lf 1044957172092092478) (lf 10625612834976808796176)) (node (lf 47833655337027) (lf 963886874261880890) (lf 47833655337027) (lf 47833655337027)) (node (lf 136905372803301) (lf 1130488178260787212) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277145) (lf 7305766414088694906892) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79174032212100) (lf 123154362794024) (lf 8781442895090918227990) (lf 79174032212100)) (node (lf 7449468971) (lf 125351439925288) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 136352327729216) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 1130500274902138922) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 12886040640) (lf 891817184522125344) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 963864885371519020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509781) (lf 123158993305676) (lf 123709622509781) (lf 123709622509781)) (node (lf 3252619) (lf 6124949611188743929864) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769747) (lf 774704902646890524) (lf 7305793455477668479024) (lf 87421711769747)) (node (lf 1441187618913386528) (lf 9150539923744552026166) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1859683) (lf 16107044954) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 7305793433487435923464) (lf 3522861) (lf 3522861))) (node (node (lf 15235113123) (lf 8412670146501176623132) (lf 8781650087062056714310) (lf 15235113123)) (node (lf 48933166964805) (lf 737338) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 1130485979774369812) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 6272586620770541846548) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1044928581970771988) (lf 1597573)) (node (lf 819750800901554310) (lf 8855464061865049227292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13691871370) (lf 105560230395968) (lf 13691871370) (lf 13691871370)) (node (lf 62129856929839) (lf 1130512368188047382) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112711552966797) (lf 864791188308672523) (lf 891797393312579610) (lf 112711552966797)) (node (lf 35737416605737) (lf 918828887084318764) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573217428) (lf 117654858416200) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577650871) (lf 1130525564072607792) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220741) (lf 14228217940) (lf 891813892429758502) (lf 1220741)) (node (lf 12953526455) (lf 11543593004) (lf 12953526455) (lf 12953526455)) (node (lf 6510321755) (lf 116555346821204) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 675614713043927048) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 100066027552796) (lf 1071961177267748926) (lf 121506572230797)) (node (lf 15235342531) (lf 136351656640566) (lf 15235342531) (lf 15235342531)) (node (lf 1062977070778040516) (lf 137998105485324) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522881) (lf 1044917586317459468) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 8781532965983954173972) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 12214255656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480325) (lf 8412670166292385923136) (lf 15906480325) (lf 15906480325)) (node (lf 202317723713584) (lf 1130522264061280282) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302673) (lf 105562444922938) (lf 127555698114586) (lf 1302673)) (node (lf 132503030833297) (lf 8486367059599694495788) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415303) (lf 15435874376) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007723) (lf 1130522266477199422) (lf 1007723) (lf 1007723))) (node (node (lf 7896026205551422750854) (lf 136348770959450) (lf 8191246172719034187814) (lf 7896026205551422750854)) (node (lf 4094124061) (lf 7527136373262611120182) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 131955623329876) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 891787497707929608) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 8265006121918684200988) (lf 1071978769453793374) (lf 6375596055)) (node (lf 125908377182403) (lf 136347495497786) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 1130500272620437512) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375437) (lf 7231871351402665394188) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 85770967400476) (lf 882787994900365334) (lf 581639)) (node (lf 11879686285) (lf 589864) (lf 11879686285) (lf 11879686285)) (node (lf 16175079569) (lf 1008911876761583680) (lf 16175079569) (lf 16175079569)) (node (lf 974931) (lf 1130500274633703462) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 918839882200645643) (lf 891803990382395424) (lf 11879456909)) (node (lf 1515669) (lf 918828889097732140) (lf 1515669) (lf 1515669)) (node (lf 53332287348821) (lf 8412679180088710447180) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018097) (lf 1130525565817438282) (lf 17249018097) (lf 17249018097))) (node (node (lf 118759605043336) (lf 15436177510) (lf 1044942877098541098) (lf 118759605043336)) (node (lf 105565935550638) (lf 7896125297933001785398) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690018337) (lf 136353804124246) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326247) (lf 7305703361494888349704) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 7822338307344378200092) (lf 1044943978355015748) (lf 1335331)) (node (lf 56630687883331) (lf 116555346772026) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355080093924) (lf 792710508083281932) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473755) (lf 1044942875085275148) (lf 3473755) (lf 3473755)))) (node (node (node (lf 352267) (lf 131950724382760) (lf 999900282413105174) (lf 352267)) (node (lf 11879702699) (lf 868392) (lf 11879702699) (lf 11879702699)) (node (lf 963886882651390098) (lf 1008918473160097864) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1126035161941164210) (lf 1130512369530224682) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013723795) (lf 123154362794056) (lf 127556502716448) (lf 12013723795)) (node (lf 101717107859607) (lf 1008900880974168108) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 125358016593996) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 7305541231908302716936) (lf 3449251) (lf 3449251))) (node (node (lf 85772310036618) (lf 8264916049926136627228) (lf 1044942877501194288) (lf 85772310036618)) (node (lf 1153027620231119024) (lf 8412679167994082541622) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504023779) (lf 125359358771296) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 7969885227341442498568) (lf 3260721) (lf 3260721))) (node (node (lf 1876141) (lf 116558702215196) (lf 1044957173836922968) (lf 1876141)) (node (lf 1477229061188665412) (lf 15033172026) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7315742765) (lf 1130496974890811412) (lf 7315742765) (lf 7315742765)) (node (lf 3506533) (lf 7969687075554907602964) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p40532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22492f841f087237b29b6c0db01b236e29b5c1b1036e38aa9b4c03900dd4d9e73685a71da51dee3bd8096a6cb20c438b52b1a5620ac29b1d2c31bb54d8617192b6a6bf38b471e85a724be38ea913c6690d9e489c40d535d9bda4cac6f852c58b1e19a496287f6a6b703849acc04d01414d3e9a6934e8eaf01fc02e81e1267a08ec3ab935790621d9a989d3130eb14d5602e933ca4b339b46e4933d01b249629a9c1af030e02e404a93518e4220bc38a534f8106010c050534d8daa05040d2534b8daa010c02281a8a623114422a8ed28dfb1d543ae86ef0dfa1c243d79310a6931bdc9a3c72501714d1605c87210e4a1bbc37b87090f564c469888072a687207c3d5534180ba017c735533f83be091a99ec1e104254cee74a93398b4e0e341f452c381064b0a99bc6d10cee19ac189838506bd4cd61c6933389660fa2998c36105124cbe0168246a65b0a24123532b89961562994c45108aa4c9e74b925f1d294c962f8838d0a26106a982d25f1dad4bfe97f92ed24ca4c0c9828e78a6471cdc095530781d203bc95c8e30a60b4b24981828d0da201fc982838506be0d8c1718305035a07340e29306a64338ec92f8e3ca63f03bc37d4a4d94f608d4526531d80de000c095531b808e48fa159c2b301711dee38b88310ef54c167469303851a019417d929ca5ff0a3403281e7260a0a3496486d1260606b40e681c9038a0e141af82e325fd4c6698a80b88df71bec05c5317903e1cda97fc08325fe4c34746930784e238647268e3500b603bc06d812b260e4c5639b9313903e1c9237dc6fb0e4d4c0e14693030106019406642b38e520acc3c0c6fd0f014c4600383e2a61f17c4710530d80fa01fc718530b905e1cca96bc05b25ad4ab603780b9255a1c22984c4b302654c1e70c8eb300b6115c05c530585f6087a3a2c80b0e894c0e36880bf252d4c0611a8a4ea5ff07bc12352fd86d2075a97dc37905f60d7a979c2e306d24bca37dc6fb0e7204aa97cc26d00ba02e4959872506d21bdc1af875905c6084297bc36905c60d7a97ac1b702554bce157925704214bc64178754a5df20c43a052ed8da6099c975c08705124ba60f48246a5cf20bc3d352e590621c8a971c74d03b11bce077805b0de54b8606d92dea5331b4494c52df83ae02e4956874ca5bb02140be4e0d9c1a061c0418df4a5b71b441af836705060e12952c6770cd6018c032831325494b6605f82c2a5af03bc05c86f38e421c8c39286ef0de61bdc3a687410e6e07640b8854102594ae60e2836087b708a406d92b900ba075c3a687510dde1bdc39087550e1a02e4109807500de16841ed803b1db648dc76852d5825601bc969c73325a320bc38452cf864a0d7a966c74f259720c439752c9a5920c9475b52c986be0c6c75b52c788461052962c84110354b0e21c841ea5831bf43ae52bf8eba02e437e8728a57b1c6495dc6f70e62042295cc1ad035e06c47228e29256b021495a52b783c2084295ac0fd03014ace15792b181724abe3bc92ad905e1c82706c183030a061c7068df52557012c05052a988a6113c953cedb24be3b8a952c0c701920d9a951c0bf254303041b3529f80ca0a3494ec1e7043d4a6e18e86b4902f019414681e704411c063808816a53303040719297870a0d8a94ac04924691e2606e807686c302140c0435f86c2032c1af470589e249ba0f9c7050f1107c60f881f30cfd1c0e381882aa52704ec18952918d121a8a93ad2750f154a3e16882e0a51b1a64945c31d0d6d4a2634c86e306421ada939c6df24e54a1e09d84d68f2f07ac01947078e0e1e5a942c37505ea1e5c3c1c8410f054a0e19482e0a50304740d2527f88ea13e493ec53b023a127a93dc32502460b8293cc69709fe1b8c193c3270d6d1f3641387cca4ef0b8402882028fb321043ec527590822082939c5d50d651bfe37f878705e91f4e42087d2a4e30b0415d80cca4df1a8c936c56324d7209441387eea4d31a14270846d0915499e00d802f0795499604381e924c70a2412052618736107292fc0890736108292ec6e10d75496e37086e50bc5496615892578eaa20bc3bc525580ce0fbc34d83eca4a71eb4928c80b0e71493e1f785af8b5e16dc33f524d8d9e1fec413883883d707ac0f6867ea497019c1f652498dc61aea923c39707320b7433f52458c2e1b72921c5e30bba1a5435b86d10cfd490603080e300ed48fe030807689b304440fc8032883b022420e44d389b219bc269456f8ade15ac36e523d817e155291dcdc90a26373291cc4d509a61a6c91b523381120e54919523780ce0e4c1f7523580c2039403b523388661072918c47b08fa48b2917c6cf06e620d441b8798a45b08040fd8032a45714f436e52298a2e1b3c3ec9227908220ca912c6810d4a163c911c8230ff320dc3fc522184aa487e3678775103220ea90ec6752437185c90cc5350db9485e33e866f0386071418852158d82148c207851aa4271b8419192118a0a1ada0bdc10302f5353e33c866f0b961714147821e9a57484469584e31a9d484627384ed1a2d1a9e340868d0d4d483e23b84790065483630e861f0171482e30282a50c81482636182cf06920cec19952078a3e1b042a084730a2d306e90384e709d2306a903cc1909e2312a5bed207169e13c45be520789ce13a45a95205854a181412a5203841608aa351c6810d45) (ReplayFast.packedGroup 6 0x497c210881f1d760e1c3d59332a89b02fc065944b8caa0b2aa22c16127f2071495a80590da2384470d80d704f251141c193c904520dbc47a9449a56a38440e28e1b06de071c712943f035a4acc12493b31c2a08d45d95447a7b638a2a22d2b525fa375401b81c71c4a50fc0e28e1b04f2384406b81ad00b2032ca2180b90e4620c43788721105e1d34384871502c24fe405f80c300de081c206817f0306075c049836904920b0a206d2b51c22030c01780e901ee108400a8df71c4210340c98094a5fb4ad40e38e25287e071470d82791c22035c0d680590196510c05c8721105e1d349d792fd26b1510e03f807b1c2a09646ea543f889e114c710925f1c3d02c60e280cb0186016417593b11c9e035c03787090e1620bc41887210e661c5ca1f80b104da09cc7488e7b2766096412382491bce00b40499441830605faa1fc1c51c9e035c0e38ec1035a0164a1f8e0501d604b42598ebb24be3af4040844f017150fe0e28e4f01ae071c76081ad018601649d780f71bce05fc03d81830172113c22993891d794f2674882eb1c2d4bf60c192b5035a384497e93c8a87b09cc0f0807f0e4e1d6c05c82190b42189431a92a91dd54ed614193b4a87703bc0db807f06620baca1cc16f281650de98b8742a86b4f0c5d652e5802a02e497286f08edb1f9c3b654339cee50c604392e8a85f0a1431a542da85a3912a0bc1e9282d50b61988e88a857108474b542984fe39723d8c7950f61096604182590485509e9be8e75050a50963228630a6a34d4405c54238e4602e2397c72f0211508606b8e46a83f03b40758e2d256a384aa0ece7706623a42a0dc087278d50660c181871bcb4d646f25417810e4feaa0ad38503ad504e198816ea81f0164068940ea823035c0688e4b26b23762a07c09300e250369688718a81703bc0955409866208e2a03c51f08e6150428c540580ca4f62a01c1c528030a0c1b153ff80fe08e29f1d3e3017105f604286d505020b0c05f80df02fa0d8407b81aaa7fb0d0414f8376a7f709fc12353f98f164fbc034831b256a19dc335815527460c423c6c8370f194fde02c80d70362075c09593170ea14fd61468362a7e71db43f3871ca7e3037c12f82c2a7df1e2c18d8e34a6b3020c06f825f26b14fb6412879aa78f07bc14382468f171e2c36893c327820d1c9e353eb8502087a9f4c6a527cf1b3c411883710691d8e40c8762a7cb006c02181ab02fd4f8e4058726a7c31b440a68380a7bf1b449eec14307014f6e32486308e071c0c3e853d985024a729e4c6d5019602fc9e482c2a7ab0de41af478b8f16303a9d4c67727514f2612f81aa9b531bdc72f47db906e1f6a3c5c78b18e20c9433b93c91d491e2e35e836906760d7c6d48ea517360b3c19a878b108220849ea83291b354f5e1558372a7ab1a3435253d3a62e1da2412c82710494f4639480b8a79f38dc95a8e1aa79b4ad471a47cb906e1f2a9e5c11b05c14f2617093a31c694f1e1928380a78b091c73d53c386d24eec60753c1a7762eb29dfc05d256e084499f8e30a77b0de471a53bb97360d24638470786e61c1c3c553b9a6de3af29dbcebd08a23b129d9c08527654ed60e28366a7670914121802d01960d829ccd3991c1d4ad60e192b4a75f02149d753b1810a00dc01c8de71c0a4ebe07b819b02fd4eb622080a4a7570a4432186308e5f1cbc418870aa52f4a5c51d53a9a7460b829d3ce310be238f294bc295252e4bfc9678e650452370498d9299817e4a6294bd2cf052a1b4414893a7252d48ee91d8db6a74f0a449679265052a1b440d681c50392073431a930d070a4cdc2e0835f05c62b1c7558eb31476114c14d82a91c3238d425980ef26f14c26135826d1cb94c1e02d8e851cfe4c1c0df9308a6f7114c227937aa74b072417e8366a74703dc95c52ab817e030c9554dd3a7464e946e981851bad4e960c981871bf14e8e6fd8e2b031a37629d0c0db1bb14e7e16f8db2a73b39540d88e20a72b4e541b3536ba6d6383c0d78e10a73706b472481af036238c495a8e14a73304ac07780eb1bf14e5e05c92e50ecd4b3e18d92cea72b0c641b1539388aa1144030936f1bde4e460218788a71f4dbc01b806ea71b3a0492f8e7ea5f3078497c930114fd4e2e04382890486091c12481df25f14e2620f936f08464e1e01b80949c1307842d382188ddf072417e835f06ce0da414486ef028e4db2377d2b5261a1bbc72492b51c62051c0a1814b1b7a37fc7049369270b1d44968c81f0e191bbe95a86ef028e050c6db93851bf24b449b446ef828e050c0a593850dde1c243a68e091b724da46fd4e0983ae07740c2855b1c1215542af8e0aa70b017413887210eaa02e42288455270608a499e862514fd4e0e6e4925f1b8d4da602e822926d11bde964827125fe4df49c093310dee072495a82fd1c5a0d7c7238369035e051c0a18dbb1bfa01640c292de8def4bfc99893811c261bdc0d88e46a66301e403e807f1c5a39740e29330a703036c72346f7a5fe384c02d92c926fa09c405c87210e4a1bbc37b874d0e6e4bac72e8e4726e2016c095812d05c6129c1af836903ba156c2a88e71096615047358d7524be4dfe2f88e6ca6fb114422a937b9cda497c735537980b602e498a8132a6e303a40779370a6ef129c25985591ce14dd6420878aa6e7036406a92c31b614dc695c8e2ca6df)) (q (ReplayFast.packedGroup 6 0x1b5405881a7034a032c02c806f04520d2c991d3f11d2d0d2e06580c3083e027c9f8824305be4cdca0e417d8daa02c40d3818301ae04a40d680591c5a01f4077940b0e721cdc405881f0e4e1d0c0b7817102fa4b0c736417d80fa06b433b866b0a2639c40e683171cce4f0c1a58411017102c60d680cb018619dc33592b5038a071c058944128ea05f418b94211cce39c4723946d28d639749d98247049200b4018817f0842060c736808126460dbc5c58e5f28aa09644058ddb0e36024a991d46d2842075c9fb8753283e202c6fe871b275e024c6ed417d8196506ca07932302fa170622b8453255218d444f85c11db14c8e03f807b010237746fdd2c31d0105f6a0d9475288207140d6805902fa39ec72480d7266602e43928dfb103e000c9915333a836032c13e826f1d124c669ed8e769bf75104a0d8e4901ae071473d940f28ea06b405f80cb018601643908725105e207c38a874d0e6e04ac99980e906d20dbc0bf8e7703060b0c6fd8249012505f6a2c9475288207140d6805902fa000c9d8812b04ea4c620bed459281e51d4a2081c5035a032c06380c300b205f40bf802d005e03a4210812b0e72202c39387ad017209d413b82211d7a3b142d085c1266a3aeaa2cc06901ae4db406894671c9505f6034817d28b207140be947f0306503ca3a816127f206b402c80b90e4e37ec405947b0f26093411a83591d2151fe13a826b1d2105f6a0781c5035a032c02c817d28ce37ec05c827504ee4f6c7624dfba8ea51040e292b5035a016433b866b0e4a1c9c40f880b0e6e04ac0758dfb28aa2e2ca3ec31b062137ee6ec93af1bf5519e0b093f90196035c6ec92c328ce39520bec183038a1b54368808b035651ec124817d05be0e02a3dc0d1281e51d4a2081c5035a031c02c80930e321c5c40f88310e6e1c8c09880b9094e12cc13a82771d763b142e083f2a81f506ca3a9441038e07140d680bf0196030c02c8ec11cae3a1406b807f04ea503c05c87210e4a20bc40f87150e9a1cdc999812b06d20dbc074800301d63a7c0bf8e0b0586060c9d78249012637c2a07d41b038e3a1403f80cb018651e476f925f08423b5c017839508aa05fc7668eeb030600ec1fc92c30c6237c4324940f049a3a7aa3ac0b1038e0b8ca3a929d1ce151e6065844d08a23b5c77594778b8218d2a3ac0b10196030ca21946b28e74ba472e546b81624deca2081c51cce50840b093f9035a032c02c807f04ea02e4392881f0f5651ac73685f11cea18d42d093351cd651c62d98e72a8df192472f546d806e00e46ed93af1bf951ae058937b2882030c02c925f084239ac1c3839509660f841fc8e68a8d309f474454678be251969ed8e5aa8c70dbc15a544385c64a7606580c725395106058816127f2071c0e292b5035a01647098e111c363894a0d80d7287e385403f827501721c9440f87ab28820b8ca318e210be2510c71454638196031c061805924be108470f8031070e0e541138e1d0b4251261fc83e2a88b16841105443913e389aa20d2b5038e3894a1f81c51c3602c4709941b1c2a09d470880d7035a016403f80b90e4e202c3c994411c2e0dbc1ab5441a56a071c712943f038a386c0588e132836385413a8e1101ae06b402c807f01721ca43f3880d0e4e202c3c980cb018e079c11085a1288e06b405f80cb0c560d5c31b92fd86d20b2a44fc0cb081b16d431a40b182c24fe40e381c5256a06b406580c300b219dc3358205062e02c4a208e111c36389406b8279287e227ca2192fd017237543908723006e20bc41887150de2505c70a81e1081a05fc0c18093046a2cea99fc0cb01864adc108933f1c29227e95a81c52882386c13c8e1101ae02c433b866b040a0c5c0b093f900b21b441c18e1704520dbc44f9448a88301a4a20944528b3035c9b68e4aa88b510405892b5038a19dc3358205062e05849fc81c7035a032c02c945904523a7c7259433288a50f2a2cc0b1035a516413c92d4a8c3032c06192b70422517e99f8e48a5ab016498e87e70eba0844007800525a94c7602c87110e764c72a2ec45725514c4e9898216a8b302c495a81c50cee19ac1028317038e01649d88e4f1d82035c037870f288b202ca2a8b8aa8830714a209445289b51347615445819602fca2082cb28a202c495a81c50cee19ac102831702c24fe40e381ad00b25114a1e880b171651640e3945b28aa3bac3228ee8a8b739643228e5aa8b30164a28816127f2032c0d681c7016202fca2082cb288a50f440581e100fe17c4a2c86551dd1516613c80b1256a071433b866b040a0c5c0d6805908ae02e45c58725103e1d6410c85a728aa515e72a925f1ca551563a98739035a030c02c812b026203a42a0817f03060762a22d4170caa3a1aa20d451016201641b4944104f251140e394171d0a3a1c32a9417035a02fc06582c70c62097c7448ddd08ae01ec05c83570e4e202c3c95453a82e3922a28c0bf0196035c0688e591bb2097ca27c655058d511613c80b102c24fe40e381ad01960164a1e880b0f260d5a999c1ad018601649995441816205849fc81c7038a06b406580c300b2393c06b94171cf650f440587390ea64cce09581d701d25102058c16127f2071c0e281ad0196030c02c944505d602c47278ec10452082410580d71d223b0ca0b8e7b00fe19543188ec508ae17c405c8ebd0e4a) (q (ReplayFast.packedGroup 6 0x2c437982291c663a7c0c2855f1c02054474e46f3835a035c0eb818303ba1b4410a82e306be0d2c1c281cd016202fc06180591bfa03bc0c38de5025a1df4379881f1be21c3402680a300de00ec2208ecc9bfb3904379812d01d60b7c6fc4de5830607340d680ef030a061c09686f31d3e37c4705826d055e092495546f38a8229ca1a5c21505c607349ea8eb3016238d403e80d7035a030c02c9417283239e40eb86f304e61d4c05c880b089e114c38d93891d5908560e680d7016206b4065805926460d2c9fc8e33282e38c4a1e880b0ea638d40eb8379030608521a5c1ad2646035c02c807d01de502c9fb87390306061c40582150e4e1d6c1a583791bc92e1e0be80b1035a4ccc6fe9323170e38dc74880ef27ee060c5c4c18726b2379a5c3c1ad266637f4991817d0196030c02c86d104f22e1c1218b8901de502c9fb87370306061c40f82150f220e0c1a9833126b237725c4c0b1019602fc719944f1c852e1e6fe81ad26664c8c09486770cd60c5c0be80b101961b543398b8727f238cca0b825f1c62069c10a82bd0c6239149d385f124be4d7c2e78b98970f06b406b827901960164368807d01de502c9fb87390e6e060c405881f042a1c9c3c88383057a02e41a98631066205a49d88b870c3a2e226fed333025202c40e7817d035a01647168e6701de502ca0793f70e6e376c0c18185103e37f43c892ab04b6397413a945986620d4a999c1290162073c0be93331c5a399ca2c81851bfa0b7c732546ba5a21df2a2cc0b11c5a035c0d680cb018601649d6833128e5503e0588e2d00fa05f406b81ad0196030c02c818703ae4eb43a983311016397438d8243049200dc04953ad81de01f4a1c816ea66702c406b81ad0196031c02c86d50da20bac71b93c500fa03bca078183034a069c99981d700960e0c3a8875304b2207c4058e7b0dea1c3439b872704e604b405c84a7275a01c400a83d9070e0fb475d53ad817e030c01d8eb904be4eb2a07c2eb28b105f61b4817d05c60d7ca0782eb266651669e29387016238dc077807d0252073c06b81ad01860164a3580710e1220bc3768733002a04b41c384a70842154475e855b28b151ae05f80c3006a00dc01d8de728aa3ae2a2cc0b11c6e01f406b81ad00b201c4384870d105e207c3768751002a07641c594591d714f1606580c303be07849e25387825202c40e793871d720fe41fe8ebb1d7e519e25d94418ada15429c3c0b11c6e03bc03e8129039e035c0d680bf00b251040968733105e1c543a6945903b2156c231842308824e1c6f35459817e030c0c281871c0a379c02594558882028aa20c0c7094e15442b68ebf095a515475d533381620b8c1af82eb1c6e03bc09481cf01ae06b40638059030651040ec8751103e1c3439b9333025a129c2a8856d1d7e12b41fe8ebb1d7251561c983eca8831b5405881a705c60d7c1758e3701de04a40e781ad017e01642ad8551094e04b4399882f0e124ccca2a8ebf09763aec1fc9440a8ab156c05f83fd2883118c2208eb8a6671b5405881a705c60d7c09480d700b201d41149333279150e63a18741103e20c439b874f025a509e0ec84a70ab61542a07c36902fa0b8c1af80d7016206b402c86d51c5a399c03e80ef06923994a078183034a05bc08e81510e861d045f18e6f103e20c439b874f025a137c0ec540f816238b405f80c3136606140c38dfd1bb6012c0a880a31cde110473483fd178105f61b480d7025202c40d6805902fa0854716807d28161ccc39c882f10161c543848727281e02e406b80bf01860164a13806f006a00dc6ed93590142397c12d9308a84f02c4716807d06d2035c05f80cb0536397c9ac82c31bb60924a0fc037283d503e06586770ce619ac9be937b1cea39c431a81cd062e399c5c5836f2786104472f8e6d284e497c2e54215816206b405f80cb2646085471982cb0caa390a10ac1ad2646035c02c807d28161ce440587270eb608541a5532381ae08a413692d4842b01640d6940b0e72202c399882f0e2a0854991940ea843168431a540f81ae02fc065805905860b2c1249421281e09ec9d88645282e3a1aa10c07d0196030c0ef8005048e3774a0fc1870125503e393807d035a02e43ad80cb0432168431a93b10c4a35d4607816914514ec6a0b8e88a64701640d6940b0e72202c3b5875b0e4e01f406b80bf0196078413980b9043216841618635049208ec11c943d0c4a0cc40e68ec4842b035c0d680cb00b24c8c03e940b0e661ce4417880b0e121c9c3ad821504524fc41a5c1ad019650cc0f082730172086499485a10c6a3a8a0bec36901621b540d3817d264601f436a80b1034e01640d6932328161ccc41787090e72202c3ad821504521cdc40f874301de060c065834b02e205bc289933328663a7c11881cd28394cce06593f0842b035c0d680cb00b24b54037826d04e609ec0029433042a09642d086351d114c8e06b80b1035a032c99192d504da09cc71982591c614c8e05880cb04524cca1a5c18301ae02c40d680590696202c39c8753281604c40ec8e3d094e156c92f85511c7612cc720434b8daa02c40d3818301ae04a40d680cb00b21c3c991806f04524ccc1a580ef28714cce9f88e32a6471d6c36a80b1034e4b0c00280cb266608a4991533381ae06b4065805925aa085413c827b0b423af431a92c88697) (ReplayFast.packedGroup 6 0x115c99981ad00b201f405c8725103e1eac035836d0e4e202c3f2872310621eec37981c90ce619ac35e83d50b9e4e3c6d28e671cda144c1c6841b17ee15342a48d6f0afa1794197832d096212bc2ae9226a71f169ca0b8e810a2635ba1b6c0cb01860164202842100620e1c1ca82471cfa3974906938c80d7115c99981ad00b201f405c872710161e4c392881f0eb21eac390882f0e2a1bcc0e480c306da497c20f842108460e1c1ca92c3271e503c0358ded030e4e22a07c07d1cd2376c01d8187012901ae03e80590b4e4cf41f1806b07f24d4c6f4538f80b2391c7298e51241b169ca24436d835a4afc1b6920d1d790db635e833106aa2fdc1ac8c0f06da144c288850b0bde179c7368dab26e30bb41729226a57f4afc727533f8be22fca999c6f303920d2c05880cb01ae03640688e2b1c9e395c72d8e4b1bb209649618e49257f395419885f10a262fca379c0010196030c37992e91c291bde95f82128de700041a58e25287e384c37b80b11c1e01f40d680cb00b209cc3798e290c6a18c42d0933304261d743f38729017203643248e16a66708a470b870d1c4d1bce0008e1304e60d2c712943f0162383c3798e21241b144c38ec5f11ae91bce0588e0f00fa06b4061805924be108470f8387072a169c70e83f907c61eac40f87250172035c708434b800202c433b866b039a072c18b8e1b1c1e384c1a582291c2e505c70a83310de6082c59d46f38002072c709834b0452385c713870d0162383c0e68e1b282e385419886f700fa09e470880d7035a016438e86f318111c7671486730cd608fc60387670b9e20c492f87231c42114405c470d81965092379c6730cd638a42e785f124be38821a5c0010396384c0e68e1b1c2219dc335831701960d2c1b793c3042a385ca2386f70162383c03e827901ae06b402c86f30eba1f9c39487110172104422a938f1c411bce13c82110692293a1a5c0010396384c37b80b11c1e01f40e68e1b04f2384406b86770cd60c5c0d680cb00b20d2c10985a10e1a18d470b8e290b4e387c92f8e2108a202e43908723105e20c438a87670de6385419885f1047d1c3637b80b11c1e01f470880d71c3606b402c86d1052a0e0c9e0877d1c5218945c346f78196030c0ef81e1048e38521a5c0590002072c0e68e1b0162383c7098e1101ae0d2c03e82790cee19ac18b81ad01961b443ae87550fce20bc39487790dee4f241c182b5278218dc90686311c511bde0e580010162383c70981cd1c3609e40d6875d0fce1d6440f87910e3a1bcc70a833106a91bce05881cb1c1e01f470880d70196030c12182590492507c6ea434b80fa09e40d680cb01864cfc3ae87550eb21f9c417881f0e521de43c880b906a60cc470a8247048600c41248421055e388470b8451288d00060d680cb00b219dc335812900020d2c37b870d068e09e4175831726664dc4a0780d10de651846ec875904b2207c724879128b1503e0d682eb04f24ccc96a53bf88a21154a2b46f385d64ccc9b883470da20e0c379537184f202c40d680cb01864efc3ac881f0f220d5a999c0b11c5608a41758e4b28a6495e1988b3a8e1b00043868e4e9bfb17c473d4b8784f6016406c80b90e421c94417881f0ef21d6415a82130c3631c23bec26d019618d431885a10c6e084c92b82b48e1b032c0008de51cae1bdc1a580b11c562e1c386877d04da09cc13d8e4b1c92396c93282bd0c611df60588e2b00fa06b406580c300b239341bc8e4b01b237f472d86350c62168431b82b50efa207c3ac8213267a517a998c2471c9137f6725845727164be47244b87816238ac03e81ad017e032c02c82291c9a392ca2993d506f237f237bc00101621bdc6f28b871c5537960e68e4e970f01f437b8369069600040d680bf0196016472b8b87045237941af8e4b28a637f617182cb28a209cca2d8457263d3796a268e90970f000437b83690e1a393a40ec12509451dfe41b881d0cd11c361a5800101960d7c171870d04da09eca328e4a8e1b01640d694610eba1f9c39d940a8def0da41a58001016238ac379c07d05d609e40d680bf01960164a05873910161d6c3b594610452392ca2982c303c20cc412482388c43207c1edc73728150d2e0008e46842b2e2c1a48bf682fb032c06192e8800305f45c38001042a0d2c17193d51cc90d2e10a817d170e00040e68e7126f64dc499880b11c5a035c0d680cb00b2502c9fb8739030e202c6ed872704b202e472e827727b639d210acb8702fa00040948e5f266e1bdc9d58e728003073406b80b1035a030c02c821506961bcc3a88753103e202c37a870d0e6e1d64393877f000201bc1148209040e38cc74f807d01de02e400a844f070e50aa000c0d7035a01640008003006e04b41ed822904123a7c05c84b3089e4dbc74b43db894e032c063805907b650cc74f8273267a12cc2d083f31d290f6e01b8005000200d406b81ad019601641369333056a02e410981830c6e188431883da8de70d2c10a80d7035a01640eb81830de61ccc39c882f10161c243bc87270eb6379403780350002001401b803b1bfa4cce0d680bf0196030c13682af056a02e410982490c6e188405086311be937f605f80c31bc651547494de581ae02c40d68059045208247198ea100fa02e499493ab1d451bce0d680d703ae0774368821505c60d7c1a58385039a)))) (q (q (ReplayFast.packedGroup 6 0x144c5084e5184ea51a26f4d29d0de602c4000941b261a06b406580c70186016420f842108664b0c2118de91d1239f413e938f017137a694e80b10002506c98681ad0196031c02c827501724e3c71c8de9006e4d4c728538f8e4a207c3d58387006201641fc944507c54d1671c803b07f201c298fc2e3043d4a7637983d50002506c05881ad00b2115422993111c8a3a249648eeb25863b140e58df50662396c714818727591bce379806a9d6f129c750c0ef0259227e97d8eb28e1b4bec70c406b800201ac3868e91113e4bfa386c00100d61c349948ea3113f227c7504e59830e268a526c5f1181d1df613a83310022004c0ba8413047d1c36058800128364c340358e7704ea06b402c80b90e4e202c3c98725103e1cdc058806b1c6600040d680cb018e030c02c870d1d3e072c70b80ef288604aa386d41b1cee09d41988bf706b2144c1718e97084200c410f42ef80b24d12035c2ef0002227c0358e5887b70cc45d942ef80d6396c058800100d64bfca0d834b1c9e39249df8e2b066202c4000941b261a06b402c80b90e4e202c3c9944306b10b9e17782e7244d0d5e92f8ede8567144c6ba406b8002506c065806b0c624bfc1a582b306de3b147528ec303ce00040588e3728364c340d680cb018e0164110821f0b720b8c17f8ebb1c36115498f42b380d60004065863125fe1b441c183db28360d2c159835703ce0004a0d80b1285a39140d680cb018e016410f8eb705c60bfc1a98e290c421e421abc001253a02c4000941b261a06b402c870d01721c9c405879305c60d5a159c0b10002506c98681ad00b238dc76282b30e1b187463843db8da20004065806b0c624bfc1c183db18ea506c1b7829f149a39ea1edc0012836032c035863125fe0d2c368838301621b543698c7506de0f6c71b808b030e069c133898687b70dbc76283db08a211549dc43db86de02c471b800128364c340d68059056702e4392870d103e4a7470d873705c6502a035c0b10002506c98681ad0196031c02c86d10da618dc035927725fe19641a5877d0492099c0f392c30442087c2dc82e3262202e4159872506de207c71b83db26614c469888edb089a3b8a998cec10396386a3bec00101621df40e580010196031c33b866b03ce51f410f477d8196031c3be81cea55f1c8405c52778002227c75a831b25392e1e9618ebc8b830dbc1988a9a80d7000406585c10a7e18dc058800128364c340d680cb018e016436886d300d64bfc32c81cf06961c341b782b304921df633b81e70442087c2e882ff24ed1c3675282ff25390d2ea3f826f1cf501ae29f8001113e00040588eb5253a0bfc17d81ce8003032c03586310002190c7394001819601ac1a580c300b200045c38e5701ae1c343798e9f06de1df40ef81e1048e3a125c3cb87019601ac31a85a1016206b406180590e1a4abc71580d7260a4c84123803103be108437b80811c794c869868e3103c21bda982c44f08a64c82957c70d170e032c03586350b4218c40d6805900fa4abc98293310dee113c2299456a66303643248e4aa60b032c06181df03c24cc2957c0d700fa1c340008b87019601ac3188637035a0164379938f260a02e41b792af05694e3e06586350186113c229933306de1df40ef81e1048e4e32999cea10b663a52386c0cb00d618c4114870ca60b032c03586310e1b1bcc3218ea08de7032c9ed4001970e032c03586350b421bcc0e4834b000206b402c93cf1c9e4f14760807d01ae4aa437b82291d221c3476152a9889e114c75e925f1d752e1e065806b0c621bcc0e48b8704f209b43248e90970f032c03586310de60724733826f28dd01ae37981c900d60db61b6827b04fa399a1b6ce7504f23b12035d3330de607241a580cb018601ac73a8e5b1d8a3bac1b688f5a5d23a221b6c0b11c8a01f40d68059255202e439188310ece1d0405f80c30662078411c82491c1a05bc0b980030a263b8c20f842326a605f69618df480d74ccc37981c9069602c40358e711d8239040be8e8506620db42288455095f4c1476f436d82fa3a140f080b11c8201f40d680c300b202e439187251062207c3b387ab047e17c476f925f08423b5c1c383950b4e5124766406ba6661bcc0e481ad00b21b4422b84af070601ac47a807d01721c9440f87ab06da2e1c7238e671cda4e3c72f541986de316a5c3c0cb28322e1c1149432a8331b440e483830196030c0ef93c5048e50cc7248e81271f0dbc2898c5a970f115c0d6805900fa02e4393880b0fca1c9440f87590da207241c186f70422169c1719419271e2e1c72a8513042950662d08457035a032c06380c31d7a3aec73d8513048e00c41fa84a70a994e3e5c3836f271e08525c3c07d08ae316c5c3938f8a263a5a47ac6d10de607241c18457016206b406580c31c5a38dc7158e331c6208a41b7824711ea077c5c3406b8da21bcc0e484af0706115c05881ad00fe01ac7168e371c5638cc0f0822906de2e1a257c457266602c40d680c300b212bc9fc9417261a38c49d380b90be2497c210872526be38ec1c38395103e38e43d59448895f01aca298457266606b402c807d01721c9440f87ab00d60db4393880b0fca1c8441787150196030c257938f0a263a0412182590492507c6f7538f835a02fc06386730cd615342a484a70ab6505c73f8da587e611a432a85c6895f) (q (ReplayFast.packedGroup 6 0x4cc498793c5253a497ca3b93b70662504c9d692fca82738a42288e20a75b01649d6529d839607341a980b10002506c98681ad00b2394c70f929d01de50e29e2d41b1cfe51dc6f25331a66209d413b8ebb28ee3b12998d41b1cf639fca3b8e50a61f0b9c70181cb039a0d4c058800128364c340d680cb00b202e439188310e821d9c94e925f28ee4c94998816f001e03bc11f930f1c514cc670182e7264a1c9440f87370e4220bc3a681cd0a7e06b40b6833126614c96392881f0e6e1c84417874d039a0004a0d8e7b278a392294ece1f1cfe3aec077941285cf0b9c379929d25fb4efc72d529d86a6060c03580bf030e4a74228936f26494a760c38e0d04be37d26f2d38d08a23a22173ce03039a0004a0d929d05ce36be728944c85cf380c0e6929d02d2060c1a9806b01620004a0d930d035a02fc061805901721c843918725105e20c440f87090e9a1d043b387bb0e6e4bdc705925f05ce396c6f28e550efa17c420b823d0846024412480a71bb10b9e0b3852502d2060c0e581cd06a601ac0d680590d7a06240c392fd0836502c253847305c615442ad81dd1b5e507c2f385ef0be23af46d582e6a83f02c4000941b261a016411f93c3000a4e1c0384daf85c61af46d78ec5254e4f0c2f985eb05cd4bf69ac8dd49c17060c70552f781620004a0d930d035a016405c8725103e1cdc390882f0e9a0d4c0358e7b271a4d64a0f529d83060d4c0358001019651dc705ce531bdb061c9ac8dec9c070d4c03580b10002506c98681ad00b22e2470e8e03039e4a74964827701721c84392882f103e1d3439b8e0b25fa389497b8e56a5fb382c000941b06a62e240588e03039e4a74964827700d6387498681ad0a264bf492f8e5525ae388297ec35301620004a0d930d035a394c96b8e1e9c1702c4000941b261a01ac1a98e1d035a01645c48e03039e4a74964827701721c8c4188767030605a497e8e0b1dad4bf60c1806b06a6144c97e925f1caa061c992d3591bdd4bf62898e531da64aae0c3936ea53b01ac00080b1039e4bec1a980cb28ee3aaa701c00100d60d4c70e941b171202c498681ad00b207246d3833104ea02e4701872310621d043b3816f001e08e412480b10002506c98681ad00b202e4393880b0f2601ac05f80cb287e0d5270ec0cb27b6517476b947906ad380e0c1800128360d4c5c481c91b4e09d419880b1261a06b402c80b90e461c9c418880b0ece1e4c3798e031dae3bac705ce5724be06140c38edf1c1637c42f892ab049208f2701cda704ea0cc428992a706aa380c729925f257d380e36a86d1030a07545ff8575029605147014da79d763b0492f85131d792e269c685131d090d4e058800128364c340d680590de64a741a98e451c62369c13b80b88e1b17c475e43538e1a2fdc386932506a606b402c8b891c3a07346f293ad1c353876992929d0de602c4000941b261a06b402c81cf2592387405c8277289203bc70a4e1d9c3a2e26992929d0de6059c5c481cd28924bf2386d447264a0d4c94e86f301620004a0d930d035a0164a13870d017251441ea866b0cea136c0e7944525911c36992835300d602c4000941b261a06b439188310e8205c4077870d1c35509ea23932506a64a7437980b10002506c98681ad00b205b4a1380b9289251460e6944d9cf609dc76254498002506c05881ad018601640e792c904ee385474284b30a26106c74087390842202c1c383950f5a0f841fc8e7ca84f0d4c0d687210e4a20bc40f874d0e6e387429f81cd26633794998942708353876392881f0e6e1c84417874d264a01ac00080b1035a01640e792fb1c9a387497bc1d725ee502a70ed325253a000406580c7018638942898e2108424e3c1ca8e1ca64b0d4c94e86f301620004a0d930d035a016409481c9266239ec762827701721c8c41887bb28924c9475e544981620004a0d930d253a06b402c83530de63b1473d82770172032c06380c308424e3c1ca8eb8a88f05a40b28b89039a1bcc5c492c903920f54000941b0cd619d426d92fd288b09dca21ce151d0a12cc6a452fd97120724035800125f64a74058941b261a06b402c80b90e4a207c39b8e19083612cc7594b8983060d4c0358b891c9d37a69ec82df0621369e94e86f3000202c406580c7018650f4210938f072a38e22aec423083d12c672481851bfd106e02c812c86a702c4000941b261a4a740d680590de6394405c872710161f94392881f0e6e1c8c41887bb0e821c84417874d0d7a37a4a1e83531d12369c740838d1c92507c97e93c51d0a144c20d854917ee05c42a685ed0bca1574197832d01e612c491352fd80d6060c9ac43538de637a4a1e80b10002506c986929d035a016472880b90e4620c43b3833106a608e4124944286a71bcc6f4943d066202c4000941b261a4a740d680591ca202e4393880b0f260f5403580bf0196031c0ef941b1ca219cc3358221043e1714171865525fa0d4aa21c6f31bd250f419880b10002506c986929d035a016472880b90e4e202c3c983d500d602fc06580c70ce619ac16394430caa1712a21c22505860b8c1b48352a87f0da4161543d8002506c0589433a7f250ae9d38e44a84b17c420d53c581620004a0d8e31035a01649e2541f8002506c72480b11c6206b402c86d51bba069c0c393b91d0a4f160e58e1528164eb41a481d6a773) (ReplayFast.packedGroup 6 0x144ca2e81bb00fa0164144827f1d7a3a5c06c80b90e4e202c3c9816d041f0d541b78e5482db08dca2e807d03761e4413480590a2609fc74b80d901721c8c41886f10e4220bc38480c5278e39b41148ee305123af40648dab0a16144435e816d065e0cb477085a126ce48dc764803b07e60fbc03984a7070e0ff400a8edd041e13049bc92fc9dc302e439487e7101a1c9440f87590dee085c31581e505da18e49134791846e144c771850b0a2251740dd807d00020164a188e8104ee234c75e836705c64ba405c87230e4a1c9c418881f10161d9c39b87590f263b843c852e981ae3952469ce810662235446980cd01ce4ba2774cee30ce619ac77454499cda3a5ca23c22925f13ba62e7936718111e4613b80011cda3ba475e836706c60b8c3c84ee99cda078413b8dab037601f435e8331047208fc1aa83590bfe0d042f793708f23016495b82291d5a0de474b423780fa000402c82370f223ba4044925f253a108476b8e85072a3b3401d83f9258637c4068871704d20a141478e9f1ce209340f08229047201cc96887688e2f022421080250e2e18c2774c791046e01f476f944704d20a14147829105163a7c7388ec11d0a03640f0822903723ba42088c0e9dd3016437b85a11dd218b2a23c7910c623ba63218ee8a81706bc72b53df86f23aca770c30528164bf23c8c07d0376144c9ef80c504d20a14147829105161e4473d8da71d7a3a4420f8433084203641c394451d863b3e2d086430c591e469ef828b051e0a1413480c50a2606ec11b807d1dc2497c20f92c3086610841c3806b28861e443218bc11db20fe4767479180b218b42d094451cd63a541148790a88b01642299349287d510e06c80d11bc550fe02c87ab0eb20f8c1fc8e691d260784114821280d7144c0dd807d00b20d4c73b938d1cba39f4068803708a608a40354ee185160a3c142826900b23a0474b8e6d04523b843c8c1e10c5a16841098759103e30443b4879104720a941aa406b87f201ac05c543d87f20bbaa08c2290ded4f7e28980010c624e1c9d5c6311dc3190c77052e99d2e3a041a386d10da6038472a8383257f37bc1338e4d849a170238bc089257e107a11bc16902da08dc72692e905221c5c76052e99c4a000438b8ec106ce0d8c171836927ee395a726c16902d601f402c8e4d25d209a4142829105161bcc73d92a91d22034401b824d26a2024a974c0010c624ba49c3c089083e108422e9325804a0332974ce4d0a2608dc0b6816900024bf475e836706c60b8c1b493f71ca908de11b87171d820a449d28eb28e2f0cc49558e84846f00042898e4d046e369c98c93ab24be3b8211bce4d0a2605b40b4816b00fa000402c83d508a64ba498c86f31d7a034401b8089083e10842118387012a1c6438b881f10621bd43918015046e02e298cc6730cd60a449d583670c6a0c142e552e980c6000470e8e811cf6022420f82910c624afe22e80cc9c9b0cc47268b892557021c14592e8a53b021c1459277848e00c42104e4d8662114c1ea851300fa016470e8e811c920d4c044841f01ae00dc211935304d209bc98c4e1d8ce619ac04393c7051602c631886350c86172a035c72525a201ca000c0cb016201ac06c80d1000238cc6eb92c327b650f270cc4a70259383631894770c923a526fdceeb096638a2386c6750cd60f5426d8ec11c363b146f384b325861c346a24de98cea19ac1ea84db28852e1e9618df08de73b046f38513170d0d4e7428ddd0a2637ea173c6491ced000603580d901ae000472582e725f63932173c06b01ae03446ec92c30002506c72492771cb6036472580b1018e1b5433b866b257e395c0e594111bd20692035c0010162032c1a9806b1c76497ca3b943c80d70b9c1a980b10002506c98681ad0196016470c81cd03964cc4379806b253a497c70e92ab0e8220c43918e0d01714aae0b8817301de0cc470d4e1d819600041a981cd266202c4a0d930d035a01646f29325017101ae3798e19039a0b9c1a981831c3a01ac705925f1c1b4f149db4e0b9ca64aac988406b8306387437980cb00020d4c70c81cd2662072c173806b0162506c98681ad017e016405c87210e4620bc41887090e821d9c3dd8e0d1c16497c9ef80ef02ea0cc47278ebd270e5094a1cc00700e14f7e70d8e2125ef1df4a124e1d8de6032c00083531c320734998941b1bca4bda70cc0012836386437980cb06a64cc4964827700d64bec73c4e198de6000403583531c3a0b9c058941b261a06b402c80b927be4bec0e492c901620004a0d930d035a016405c872310621eec1739439287e497c70c801101de50947104e19a87e50e492f80b10002506c98681ad00b202e4392881f0e6e1c8c41887bb05ce386420d84a7288a50947565445818e0e1c1f6543f86a63aaaa1cc001283639e29efc72710161f9439188310f761d9c3a0930d035a02fc0e793df02e605c4008942706623aec762925f284a3af2a13c72710161f9439188310f764e34742841508461524a0fc55b08c54f7e0d680bf0186060c9d68e0d278a3aec727925f030a061c75e8e051bce17c402584190846028a9e2c33117ed383672d8ec51c1a0cc41248175001e08e29d6ce4909623a142a481d527be316a395c72b01714c3e1988a4ca5fb38942898e209c073bac28992a685cf0d4c00081ad0196380c0e681cb05ce))) (q (ReplayFast.packedGroup 6 0x168e2ac84a7037201f499592ab1cba026470a450b80b239ac73f8e95010e0a2c123822903be084a205c0010ab2129c2aa8059065e0e341f483e10b420fec31a828b06b315b4741432f87aa0bbe70e8e80846f0a149ed409981de0bac9bc406b846e01ac04c925f1dae0bbc285840b1d82502c775835904ee115403e805903c20cbc2d385a30ded102e285807d0372102a285c0d1170d102e775827724be3b5c22a808900b202e4390882f0e2a102c74f92c30aba37c2205d25f0a163bac76b845504ee016405c8721105e1c24392881f0f5639cc7758ed708aa016473885a728720f8a177c23700d63bac04c925f1dae1154044807d1d0a4f1c738827b0b4e102c9758ec103720bba205c06b1d0a026406c88f504fe3a7a177c089278e39c4285925f1dae102c17785a384523a7a285d25f1dae0fe49198ecc8817000413f8d9e813301ac04c80d71cad0d562d38c0684b309fc12c4099846e01ac7758edf01323b049758e850be20d541acce71113e4bfa1aac06b065e3a7c1148a7e865f000414193df06c5026611b806b1dd60264a0d930f1d09026611b806b1dd6114403e81b900b209f405c872310621d9c73880991d0a17c419881e1047d02660358e71046e3bac228807d0372016413e80b90e4e202c3c9850d0a2a36b435e80991d3e08a42058639065e0d641aa8c0f05da0b941b585ed244d0cbe31c807d037209f4197832d1dc216942d192268817021c13e92b102db09240f482448133021c39188310de21c84417871500d601f402c827f04b2090c1238df10492077c01b87910126102c0b3801480d708dc000816d00d602642858ec501a21bcc1468d9f25fd3b16035823702da0264285820f04ee0224a2e81bb00fa016405c8721105e1c5476292ff1d2215743794ec582da0264739c00118230a046cf450b837601f41988c110502142c0448c1108420e541c38031050209d4118925f28ba016436980b91ce61c943938729103e202c3f387ab0f2620341ac83552586099c558920d0c563b141528e94a41b0b8c03285a104453b1602c862b07c60a941fc8e929823019404480011822033c0664c1184ea08c492f945d0002016436980b90e4e202c3c992e906aa4b0c919938704ce304455882a51d262f041fc8e949ce7517413a805901721c8441787151d4602240be855d849a15743c8409980d605b411b8ec5013239cc06886f30506142a739c23702da01ac7628099041e02242108395070e09a492f945d037601f402c80b90e4a207c3d58e7305064c94a2285a7269139ce11b820f00b2369c733920d1d710266134866b24be19cc2e7823128ba06ec03e8059068e0cc41498099017203449b7817d1812169c9b1409984d219ac33985cf03761c9c405879301320d646048c0f0c363044527820b0caa39ca04cc72710161e4c33586730b9e026473a4ec582da00047628d9f0a153b1603582371d8a083c13b816d24be0224a2e81bb00fa016405c87210e4a20bc40f8715260e4c949619233083e10842118387287e169ca078e46a69336a473253259d7639aca238e94a60f05b4974c0011b3f02246cf4ec5846e19ac0b6925f0ce6173c03581bb00fa00041988ec51812303c30d938718213b1676280d102f93b1673a82750cd6497c33985cf28ba016405c872710161e4c04c4d9f81ce17be9928420813330241ac820b149d01ae0b6925f000219ac33a809900d6506c5c48e7b051a0d9c1b182e3060a0da470a84db1c9203bc25993f702d22fb2035c2370132083c0b6808928ba06ec03e806b0bde09a4144827f0842369c7338e91072a169c06c8229287a3ae22f7c06b02da022493b420fa5923b12035c09902da497c11b945d037601f402c8e891cba39ec13d806b11ea4d24107406b846e3a2472e827b013239ec0b68089050610841ca806a841f1cdc000836705c64c1c70a93a51cf102660b68089046e51740dd807d00b21b4c1078269083e10842118031003e0e1c1ca809928360a045c48e7d1cee00ec1fc80d906a602e4045872104ce20bc3d183b90a231624101409982da02241078421006209a42f7827f048a0264285d2c32885026612482370cd605b492f86730b9e02242108395083e142c288945d037601f40b080590daa19d405c8721105e1c2476492c30132303c604861b182211645ff854117da136c2688145034e374c4d9409980fa016405c8721105e1c54044841f08461af40b4832f065a02649c48ddb1b3e378c2d382291dc13b2602c8e751db63a8c768822900760fe403945ef846e3a242f780d106a5083e0b68089046e51740dd807d00b223d4107806528362e2472880b9246639f49c7842091eb022400080cf01a20d4c12380230199083e11b816d0112083c93b85ee8f2300dc04b45ef846e517403e81bb068e0db402c80b90e4220bc38a866b02da497c33985cf01122e2472e85a7181205a41a980370aba0252107c08911e905b6289823728ba06ec03e879102da3a041078ebd051a0a0c9749448841f144c0b68e810f2209a411b945d037601f402c83310bde0a0474b80d901721c9c4058793041d17be11b85131dc605b4740879104d251740dd807d00b217bc97480b88bdf144c73681e10662303c2f785e71b56142c28881bb00fa1af439187271062202c3b3879304720d641aa834126e105b63c88269046e) (q (ReplayFast.packedGroup 6 0x10e40be83f91cb6069c72c416780d6000414985550ab2129c0448421072a0e1c20f842324be05b413a81b900fa016405c87210e4a20bc40f87150f561cdc2038ec70076059c6d08c111d2a4dbc126809682cf0a4c044806b08420e5492f80010aaa0e1c2ac84a702da09d403e81b900b202e4390882f0e4a207c3d584071d8e00ec39188310de21c540f0801502ce4e22203c05907c20fec1fc856d1d950a4e0b68331037201ac03e800100b20a4c2ac8555094e156c15784071da6019c9958e2101de04b43998737105e207c3a6874302de2e1c72a81dd030e0dbc6f78e9701060a047394c0b851e51da5c3ce21068e19dc3358e6d062e232e1758b3a880f01ac0b68293055e00042aa855b066209d40dc807d08a2101c2088bcf119623346d68b870efa1ccc39c845908b620bc4058e5b181603343a6876b0502077411e82a51d452e1e1478b869b5b23344658001068e19dc3358dad06d64c442868e7526560bac18b8b389b5b0d1c00086770cd61b446d6932b062e4f0c1c18bac9b5b0d1c3688e951ca60e0c6d5c36f17592e1e22c863086d70a1473942af800215542ad81b900b20f5422693110a164eac72a8285051e3a5c736822906de01d49c281dc852705b413a81b900d601f4000805901721c9440f873705260abc9878ed326560dac71042af852605b413a807d0372016405c8725103e1cdc03580010ab2129c3be8b871b420abc04c8ed3265638825c3c28f28ee18d42da8ed88efb00042ac84a700b23a8428642af80d600042aa8559094e05b413a807d0372016405c8725103e1cdc39188310ece0cc46d081e1047e103c04c850d055e1dec316845917a91dee02c85a10dee08a499942af850a0aba286cedb265638a204cc1b900fa0262157c347000219dc33593db1db6019c9958e73062e38a4175889c852705b413a807d0372016405c8725103e1eac3918831066201ac29f80010d7a0a4c9878dab0ab21554253850b055e0f82285c3fb0ada3b72157c7670e8201f40088013071e05bc11f82390a4a0d142f3922885270a4c1578ee3051e4eaa157c16d04ea01f40dc805901721c9440f87ab0e4620c43b3874100d600043be877b051e15642858554852714340b68331052639b474b8229149d0a4e0b6827500fa06e402c80b90e4a207c3d5872310621d9c3a08231068e01ac000877d055e15642aa8293094e0f841f483fb0b4218b42b686431dc9143628682810ef64eac771477b82da09d403e81b900b202e4392881f0f561c8c41887670e8201ac3be82ae8a1b0f54339866b0a1a3b8c28ac2850c6218d432285ca8a1b05b413a807d0372016405c8725103e1eac39188310ece1d0403580010efa0abc2ac8555050a142e25383e10ada102e1fd8ee6855f000402c85590aaa129c1f083e907f6168431a856d1dcd05b60dc806b00fa0abc202808924be107c210842300620e540b68359278e4a74123824504fe092420592a71cd63a54763822900764dbc3bd8ec48817497c22a8ed102fa3b2401d940d012d0d660448421072a0004202834702c21b54368938d1cfa11541fc8e8925861c5c6ee81a7050a39241c181871cee0dbc4da416d80021564253808908420e541c3803124be0d1c02c8359278e4a74123836d04fe02e43908725105e207c38487ab1d92102c0b68e6a881701641f083e907f2169c7344359800202242108387080a01649c683590f56207c39280b904d21c5c72842af837201ac00082e70a160abc22a931108a23794033932b010e4f1ca09937d05d639549918e9704fe39ca157c50b04fa06e4035807d0002016405c8725103e1eac39b82af28363a042058e7f26560dac70a440ba8360e341acc00100b215642aa84a707c20fec1ac42af8a1609f403e81b900b202e4392881f0e6e01ac0008dad282e102c6d082af1da64cac5c38e20855f01ac0dc827d00fa016405c8725103e1cdc6d085150a1a0aba6d0c00100b239ac9958e1306d73adc2ac42af810e09f402c80b90e4a207c3ac87370e4220bc3bc8347000219dc33586bd0ab2129c0b6932b062e3b3411481e9048a092415782b106d64f0c30d86f7042e078c1758da11dc13b3602c93c90262385a0b6c0870e4220bc3bc8e95045205b4762c27d055e0dbc729440b84fa01f40dc805901721c9440f87590e4220bc38483d5081639b49b38e970452084c002806e881701f402c80b90e4a207c3d58001071a102c2ac8555094e0f841fd8e6f8ada39ba205c38d00b202e4392881f0f5600042054e7381ce03326d6c27d00fa06e402c80b90e4a207c3d580011d0239746d68e7f26562e1c70a4dad800201641c6840b8b4e102c1f4450b80d60b9c1a380010cee19ac7448ee3010e4f1c73a850b2622104499583171c524f0c07782eb1cb62ce40b493f68a173a2404393c71cea0d1c1b681b900fa000402c80b90e4a207c3d5850b1db64cac7148b878ab203bc17588f5894e4de2285c001071a142c1fd8ee70ada1552285c00100b20f84205c4a70ab10b9e0dc807d00b2142ca0d828f28ee18c473f863908161eac40f8725017209bc173450b800206e411b85a50a1618e499592ab1cba39dc70a889f84521bce17592d48c730bbc70e8e7e85df0f5422682ee8b4b09bc13c8e5e8a17000411b81b900fa016405c8725103e1eac3ac840b0b4639fc285828b2841) (ReplayFast.packedGroup 6 0x1c0008237041e102c75d806724be3af437780cd04fe1c72377c0871bfa24ea205c20f06d6399a1abc007000219dc33581b908160d5c2aa82370ab61bbc608925f26560c5ca0982150efa4df41758b8a8efb1df43998e5b105e4a9a608c0010aaa001c0b086d526224b0c919856d034e3b1c7058ed507fa2742377c0010aaa001c0b083d508aa4c446cf92330ada09fc5c3942d17710d5e11b945d1dd6115422883571821102e0dc807d00b2369411b836d01721c9440f87ab0e6e102c7378da11b4a06e403e80590002001c11b836d01721c9440f87ab0e6e102c7378721105e1d342aa855b0ab2129c33b866b01321bbc99583171c2208540ee46ef9ca607640c18dec881700042ac84a70aaa01643be856d08161bba6d2c007000236940738bf71282250c0668331285136960dc807d00b208dc1b680b90e4e202c3f280071da24f1403380011b4a3a140738eb69b4b019c0dc8237000e19cc335854d0a92129c2ad80e71b4948360c393b89da3001c00086730cd6173c7688c109db315346b783dd195d3b460b38007278a4ec21b5c6730cd60f541b54ec590621eea75bc08704fe0332706c089083d3046339866b1db6173c6b78bf71aea250430d83311aee39fc13f8c109b53016405c8721105e1c2403980050ded30460438243057f0afc066471d8e3a39ea524ce6702ce083a377c3d507c20f9c1c3838d1d964d9c771436b8b9e059e2d38d6e80d706e4003807d00220e340ba8331065d001e0008167000e033c06b80d901a2393c7258dd905060d8c04183791d6d001e00086d106d601ac003828d06c60d9c17d8384800f01ac1b5941b000e059c75d8e9124be302c1a593b7149101ae1b5806b0002155403482810dde4bec1b383050ada0572377c295000e0dac1408e0d000230440b393b71da10dae003806b000215542ad8559094e058476c86191d8a48341b5856d0dde497c995936b266e36a491493bf2652504c077932308360b8c399835f105e0da4953c74d03b948a603e805901721c84392882f103e1c2439b922905124a9c11492f900de3854001812ca54f385c077841aa45300049ca46ef8cd619d47358e531d2a135c0d786ef1d554836762806b0002156433b866b05060d8c1b3837925253b1676c8619000e059c75d8ec524be4eda76cc167041e08dc76c8ee7841e3b96148800106c61b449ca83849db301ac0b380010ab2155411b80070ab6129c03e8e671d763a44727925f26564aac98481af1d7a386c73d8a49082203bc0f0841b0e661ce4417880b0e9a1dac0ec8169047d3b469988a489d8b0db4524c00700d600042ac84a702ce01f402c8ebb2656386c07781b702c702e498a812c800f01ac0008559094e15540b3807d00b2058c5248ec5041e4bfc22a8e911da2393c13883fb035e02e43908725105e207c38487ab00e2001c1f04ec587aa01ac00085550ab2059c3358675051e18d42da856d09ae4c647614a4982c60f540b3806b00fa0164339866b1d8a083c2e784551cde0dac3d5881f0e4a02e40d7816b1c96391c2d3822914913b161ea806b000215540b380b11d8a113476c83fb0a163b4414887169db30f540b180b11d8a11340b381610daa1b4c149829105163a4475e8e7b2586379c13381a71c9e061c126897685270f5414940b18ce619ac13480b09d8b0f5403580010aaa059c339866b1d8a0fec768829101613b462b68ebe9d8b058c1ea806b00021564253807d00b23b1405c87210e4a20bc40f87090f560f841c38007071a3b2c0398e97045239b2762c167035e0a4c1488e4e852719cc33580b082c70f5403580010aaa15640b3807d00b219ac33a816318220a04149820f26223b4413b8ee501723b647628ebc9dcb05840d7936b1c9e3b8618283669db30e341408065094e000402c8725103e1eac1f485a1044200a407385149da3506c2aa85590cd619d473d8ec58ada0d9c18284d685270a049ed416387aa059c035807d000201640b6820f08aa3b1473787ab103e1c9405c81af02c63954727817d8506367a0b1c16707aa05b4107845500fa0004762805900d639bc3d5881f0e4a02e40b1816b035e1e9c417871502c21b54202829302fa022c01b8095081e069c4d74e6f88aa0f540008559094e155402c8e6f070e0e3476593670a160f9a765c08908413b16134827704f60db41b18e5d06f2021c0738eb7a54a0332737c45500021564253855500b20f841f483fb0b4e39ba6f2c22914f10dae138827b1cbd059e03580010cee19ac1a38167019e035c06c80d11c9605f41988dd90106379428a936f1caa394c723806726560dac18b8e111cb639a61758e598be22ce26f2c16701ae03446ec808301b2392c0be8331019e000428a92c305251456032828101990a4e1ea86730cd605b42e78e551cb6391c2f8835482fb392412c8dd882db19cc335851482cf05b4198829302ce05f4044842124be0004012823102c21b543698de506d63a549b7808b049a099c72981a7030e25ca6f2d25f02c21b549b7808b1c16069c4d9417d82ce01ac149816d06621154203817c9b5b0a3c38b4407811210841ca80250002155420f833104620d1c36886d306d64b0c2b6845904ce0e0c2038b87177a2a741528ba0970f0fec1fc8eca880f1b540b081a71d26378c72583f91cb105f60448421072a107c0b086d51da2))))) (q (q (q (ReplayFast.packedGroup 6 0x83c339866b0b9e3aec2d38d6c802701941408dec800f001c5398013000e01b46574013800e0d5c009806b06b24b2497f817314924df21acc06b06ae3b92157ce97089e3a7a035c00700d64f1415742ef86de2e9a157c013055e51749db820f1d82497c22a8c10855f01ac0098001055e0194605828f0e2e0bbc75d844d1d790bbe31880010e2e001c19893ab17e6231420480cd08ba2f1a157d22900d6004c05a80b70002016415782ef2552399c7608ebb0452156426584a71c3603bc20d87330e7220bc40587090eb601bc99e803b0b4239ba177c2af245201ac1ab8007000219dc33586d106620bbc1c182e7174e0c5c1b7932b1ca50bbe177800700d60cc49148e710452291a177c01324524dec114806b0662001c52342afa45201ac009800702c2000436a844d08a60abc7608ebd0aaa393c96192330ada069c6f38b87030e2742157c01308a611341ab800706620bbc20382ae85df08c43698edf2586099c6f8824d15490b9e10a8c5a80d7004c1ab80070da201aca2e817302ea115422884af18220e0c9df925f28323af20bac6d1041e3a2404393c71cea0e0c72d822906de294a0b9d3291d4501ae00992ab1cf601ac9c68405089e0b9c742406b86b20bba009c357000e3aac009806b25fe4a9453940b185220d9c171836306d2016411492b70eaa20bc3bc82b50c6e18c2035c3571dca004e7558357000e01f402c80b100d6506c1a580b90e4620c43a087670f7605cc0ba854d278a083c75d925f1d7a1bbc2f8942508320044009842302e208ec0c18249049a379c07080a68a9b05d40b980b100fa0164755835700d6506c1a580b90e4620c43dd8721105e1c54003854d041e369475e8089258615746f3454d8e3a05d60b980b100fa0164755835700d6506c1a580b90e4e202c3f28725103e1cdc73d8e7902ea39fc2a68e8700ca16e41f9454d800e129c705854d1bf905d6035941b1cf602c475583570696001c00086d102ea23d610a838318b505d6a0d807d05c60bfc6f48e150ab203bc47a4173816201f402c8eab06ae01aca0d834b01721c8c41887670e820a3c0b981750c6a16d47614175851e0194003807d00020cc44628175001e08e41268635019a16d40708df282e70a3ca0d86350b6a3a1a035c0b11d56001c03e805900d60db405c87210e461c944178831103e1c243a087670f761d640b98da11c3a3aec733820f24be08a475e933d284a16841c58e6fa46e3ae270ec00706da02c403e833117e605d40078239049a4dbc70e937f1ce93876058807d000e0cc40ba800300b208a40374da182e602c403e805900d60db405c87290fce2034393880b0fca1c9440f8737000e387473a8e6b1cba36840338e71286215342a480c1094e156c76b4e1d9d56001c524c22914e505ce058807d00b201ac1b680b90e4a207c3ac8eab02e629241988e67041e08a42d3933c9493001c5fb41738cd601ac33983d50b9e001c0b98a48865f091412492b082e7001c035866b0ce60f542e780b100fa01641b680b90e4e202c3f28725103e1eac0b98e751cde3b647384173800e01ac335867307aa173c058807d00b20db405c8725103e1d64390882f0ef23aac1148173010e50c4060832f0c6e4ac415a8249042a091417181df04210cbe335867307aa173c0038167000e0d5c1ea807d00b202e439188310f761c8441787091d9248cc771838d1da105ce0b38e8880d702c41ab807d00d605cca3f871d1cce07843bd862d0c863b0a0b9c173255639ea0b9c0b100d63aac03e805904de02e4390882f0ef24aac9c68e5d045205cc31b94631c9105ce03e805901721c8c41887bb06ae001c318862d01821dec2328013258d02c60dc81af1c9d01ae035835728fe3aac003807d00b202e439188310e821d9c0588e67066223140ba8173001e060c11c8249049a4d6c6ed40b18e4a207c3ac8721105e1de402c8229256e4cf417185a10c5a18dc32182b5042a3b0a035c3d51d56001c03e80591c3a02c473d81b901723b5439183f910623a1c73e87410f76190c919806b0c620cbc0608ed1882a3b3621184649d570d5c75592cf1d193aae1ab800700fa016474881b924523a8c13e80b90e461c9439387291062207c40587e70e821d9c3dd87370fca20347688e95264e3aaca0d92f71ced3aae0338e911d4609f40dc80071cbe3b3474f8eab0a9a39dc25385492862156c0608ed788d218dc31585a107e53b461ab9229000e3b5ca0d8ed0a4530d5c0039228a54b08a49a44ecd8002156426584a71d9948a69558ed09daf0f5433586730b9e397c0b38ea29dab01f402c80b90e4a207c3ac872310621d04390882f0ef21c240038e5d1cf608a46d480730b42000c002862d02ea084431b834905693b46a0e8bf69d8f3a7c2598e169d574f147484ea1a61209cc72f435786ae0a040328007000237b60738dec9c17129c02c8e7f09963a8470a4dfd9dae3a14775925f06624cfc76f4ded928603326d2c38d284924de259812c8efb06e40dd8ec08e3b001c9e2435786ae0a0c000836306f24a94003871d01ce367c11b80cd1cda4b24043893b0be2397238ec357000e08dc964828300020d8c1bc92a50e3a3aac92f80e71d5a0334043893b0be239e238ec357050600041b18379254a001c339866b07aa05b496485cf0b4e24dc739440ba62602e21abc35701ce) (q (ReplayFast.packedGroup 6 0x3a04703807f007202e4390882f0e1201c428585548a130214000818101d24ad4728800727f2016404082e501721c9440f87371c321562238c36f03ad0abe6cf80850002060407492b507aa4c4400393f900b20abc04080b90e4a207c39b82e508e217c46fd812c88e3016449b8e8485cb1c5c71442af80b23a047108edf00fe12cc0b142939d2e39dc2f88ea2849701d4097824b256a304409780750496000433592b507aa19d42da807506da04bc1258085256a2e74000818101d20f54988805908e202e4392881f0e6e294c03a812f06da092c95a8471010a00040c080e90cee19ac18b8b9d07aa4c4414982af2766092417244718cea19ac1ea84db0ce6173c0408ee31c423b7c9b384b312510b9611483d50cd619cc2e780591bd24acc2d38c090692102a157ce972792385c763808126f10a4e12592b5173a0f549888059149215342388e9700fe07849b3941084970f5433586730b9e001c7228e2d0b4e001c6f28e3280eb001c0008075049601941478c0b1c76021496e8181019a03dc284424b80ea04bc12592b5182204bc03a824b010a4ad400092dd173a060401080f70be60a2c07485a500b20a4c2ac84a7055e39747098e6d00fe04b439c880b0e4e227c05c42af800204bc03a824b010a4ad45ce8181004200bc2d282af05ca08a41f786bc85cb0fbc74a42af80020a4c2ac84a7025e01d41258085256a4b745ce8181004203dc2f9828b01d2169402c85a1055e08a4172933d00fe07843ae877b0fce1cec44f8e2111eb0bac099489f8cee19ac18b812f000e4fe4368841111e90abe0979332852704bc03a824b010a00040c08021005e0a4c735947107dd0a4e09780750496021495a800125ba2e740c0802101ee17cc14580e9005e1694149822905ca1af41f782af0de6388235ec6f31c3d0abe0f0807f00b216843bd933d089e1d7471287e705d64c72149c12f1d2e3a549e48e17055e02049bc8293094e0fd22f9c0010bd71424066450f913e387a284c6d51bad0b963798e14852739dc15781e10ef5092e2d28007000238cc71e8e3b1c5a0364114824b0ab2132c70781bd0de5092e00392ab1c6207849fc85eb0be60204719822901b2368c02c86bd06ae390498286f701721dec392862d103e18dc3ac92b1256e092c11a869105ca2fdc2878509244d01d600086d500ea021496e8181004203dc149828f019a375e07081aa852701d495a8c11025e2e742d282930516292474b8da19cda227c7104c11837a06cc7084b9d81ae03647254a49871a113404085a5010a00040c080e9256a016405c87210e461c944178831103e1c2437887370eb21e9c5248a539c264ddc0964a49810a00040c080f701d24ad402c81e1002a00e47008df704520bac95b47a7810a00040c080f71cee37fc9b48e5c8b6b15646d0855480eb001c71e8075051e18d42da8e4280eb0e34226812f000e38cc06c80011c5a08a4524855500ea15b471f407580021564253805907f60f843d3882f0e1201d2524c0071c5a08a4149828b1c620784226808104de036402c83570dee0d2e7678e4285db51fc1a58e76825f001c9fc8001046e04bc71b820f010a060401782ed0be20d662108ebc85db04bc1ac827f1cf504be11b8001025e506c1408419182104be003800105da04bc044925f0eb7108471d802f030104be176823706da001c9fc800100b219dc3358a49010a4ad40c08419062e008401780e904fe294c2ac84a716762e742f88e6d1da638840f082eb0eb604ba5ced2b51d0238540de87a2967701647148e891cea3b6c0de82eb03c2291c3adc73910161d6c10c85a107dd294e13f80850002060407492b5000e4fe402c835708e21e8c9c68e6d1c4207841758b3b025608d439c8a9910160ae43ad8b9d0c3608623d1c0850002060407492b5000e4fe402c808108a217c472e8e1505d604ac39c880b0e4e02e406b8e4888e3001c1ab80850002060407492b500b23a247758a4700fe517439c880b0e4e379c05c441f8c362a0a176c23706da001c000805914a615642538dd7080a022420f8421084600c40178387072a0d8471c8e451c5a4d7c01d83f908aa0fa43d387a90f5e20bc41887e70f461bc43ae83b9076e4fec00393f90bf615ec6d180590d7a4c3471881e11c12005417682e508e24b126ebc00114a615642aa83d5046e19ac33a8a49256a368627e84d694a719ac11b867307aa173c1b68007000201641ab8a53080a0224210802f070e0e541b08e391c8a4d7c1fc845507c625743d5881f0e4a02e406892c31bad294e33582370ce60f542e7836d000e4fe400086770cea4c446d092b508320c5c26d827f0a9a01fc6f485f126ce3b7c5298e209bd30214000818101d24ad400383571c5237ec73a82eb26f2379e06b8e5a9b4319ac33983d50b9e001c0008e451c5a367c07385a7010e09fc4ad80cc88331b5420c4d9f800e50ca6b6ce1527ee3922608c00727f200047228d9f274d294e2598d588a9b19ac33983d50b9e15742a64a49800e4fe47229417274d291e02c8e290dde39d238ec1bd1c52388438bc5f11c291bbe175812a8abb3a242d38e5c8a9b397470a82eb173112be13c8e5c8833021496e8181004203dc06680df035510261f08407a5ce1c221acc007000238dc73d8085265e06021abc1bd0382389495a8e4080db505c740406b9cce) (ReplayFast.packedGroup 6 0x2e2a097c6730cd639fc2e7855d173101d603a823703be04bc071806302e902b61988a4d015a3baa0efd42b27dd05f60a38eac82eb011c03b412f800219cc3358dbb1b8637246e883310be22fcc91d932b0b9e0d546e340b1828e3aca056c3310a262fda03ace81046e3a242288e5d00ba00046de8e3100e64c3472480750172034c6ee804301c6018c03b40759d12114472e805d0e4a207c3d580752656156473f84a7071a15741f440758e4e202c3f2872310621d047448451000236f40718e5d1d0a144c9d6817106d60044a13407380e609d41398e6680e712bc73d40078a263aca000c073000e0004146836705f64ea4039824b000f00040ba8089042a05d40448073000e01d4718828924ed01d603a80071c6638b4114817524be101403993f90ce619ac05692c90b9e4d7c9808a3525864bb2056c12f015a02cc0398001016105d6039800102ea02140c0802d265a05d495a807302fa4b24097800727f24e6c2f8939c82fb01cc03a8ee482eb01d409780ad016601cc003800100b238b4719822902ea021c9328289048e09241b1836703be4bca0bac007025e02b405980730002367c0588e30825f01cc000812f02fa05d41088dad25fd0846097817d02ea0cbc000812f00e605f4108817482fb01cc000817d173905d6097808900020854097807524be01cc00380590ce619ac7168e3b1c6608a413681752592173c22a85a7264221e49c5412f80e604bc000828d06ce0bec1b186d1055e0e14197c00100e60a3420c42af80e604bc125c00104230a341b382fb000e38d2097c0730cee19ac0978211256a2e7410bd403276a0de4189421181ae001c715412f80e6000433b866b025e09a41b1836706d20b8c1088085256a4b740c08313030600b40748379048e3a846b6421180e600041348363000e38b413693bd1c6504be0398001025e02140c0802d265a084403a8073000e4fe402c8069042e4b24149845508a24df4312861d271a08a4527823524b1085e09780850002060401092dd00e64e8c14885ea842304bc03982110512085c03f80811d01085e00393f900ea01cc097821105120a4414992c900b202e4390882f0e121e9c2f894471cd908460428001030203a401692dd03064ad4039805906c60d9c123836905c635b403f80b90e421c94417881f0e9a1cdc0eb812b1c2104be03a8073068e001c7198e3d1c5a04bc2288ee6825f08a40038e3d010201cc000805901724e2c3928d9f1c62207c148875926c20d9a03ac073000e000433b866b05060d8c1b38379279a0c4a039c007000201cc71b8085030200bc1ac800700e64f3c71b8085000206040748021005a04bc5ce93f9010201d4733941b1cf60bb42f8820f051e092c1088059042e02e2125c44d18163aea10bc0590e4a207c39b931f025501d60038073279e01d4108c1b11c9d01d609780731d22001c9e78e37010a00040c080f71c0a2e749b48709105e1ccc390826d010203a402c80b9025a113c25385591d8101ce0978007000201d4039941b05da36b410881b318224ad47154211a4be022400380010eb602240008211042a001c00080591c66383c9868e4501b2115405c8725103e1eac7658387072a38e41fc83e1094e12cc2ac8e408423001c02c92b51c664c3472280d908aa02e4390882f0e123b2c1ca934480e701d492f812f000e000402c8211015a02d41ab85591d9630442538387072a4ad425e8e391c6638ec7168b87007608a42048072842304bc2d2807524be10140038211264e38ec73580d9256a143a108c12f00ea02240008211042b06040178420842316940ba8405000e01647228e331c5a4d7c22a80d904523b2c1ca8e3907f236a437e800b042505d692f80070002016494e8ecb005e0e541b08e391c6638ec7168e3100760fe406c822900e61c24417875506964cf203ac00727f201d40ba941b1b3e4ad438e807502ea506c6cf80850002060407b80e9005e04bc5ce92b51ca2092c02c806904223b4c7108e8100fe085405c945d042e3b7a10ac06500b21c9440f87370429084603a81752836367c0428001030203dc074802f025e2e7495a8e51049601640348081042202e4988844f08a23bac10bc5590976055a108c00727f2506c172806500b21c9440f8737042217c473f8215825a129c1f642118e4a207c39b806500b23b6c09684a71dda16e41f84175849601d4097836d04224ad4608812f00ea092c1b68211173a4ad40ba8da1264d05d603a836d025e092c10892b50cee19ac18b800727f20abc118821502e611442088174842b4ecc1248081010a00040c080e925ba060c5ce92b500b202e43908725105e207c38a8737148e0cbc10a946d0126096c6ed42158102016405c8725103e1d64390882f0ef21c54124800727f208a415892b30c36085437b8217081e0014175809704b63752197c0591c2e1bbc72f42af810a00040c080e9005e008495a87a31675084600380011c8a367c7198e3d1c7638b40408451042206f41ab932b1c1d084611480d9010e001c9fc805901721c84392882f103e1c243ac82af1c1e0bac20582110c36077c19742af8452036400382af01ea4da46fc42af80ce021c003805900de00d401d81e900660e4c71c424b80ea04bc00393f90496506c6cf92b5173a1c746cf80850002060407b8e5107aa4c4402c82af0a12))) (q (ReplayFast.packedGroup 6 0x61c4288166815b06e403e805d02ce061c6fa8451013202e46ea872526ba207c1c685a70f560fa2035c6d1006a0e0c03580ad03a703741a540ad800236e491d941880d71b441c186d5034e02b40e986d5034e02b472b8513277201ac0a68dd283a70dbc0e9817d1be102b60008db9015a37320b9c6d1070616940008dbf1cbe392c0b98ea300c2074c74f939100ba06e403e8de301a602e4392881f0f56156425380991c2e4cac99d41d38cee19ac177417d830e2722046c0011ba236f46dc85f1066236aa036d2ab006a074c03680011b9202fc06386d10706395410a82ae80db074c05f80c7006a19dc33586d1070601b40e58317011a05f41988215000236ec6df8db91b6a0dbc1758b2682fb032c31886431d0d02363688035070619dc33581d3019618d4318806d03960c5c17385a10b4a06e403e86d50da6099c0d386431d0e0cc4046817d1c8e39346ed417d80ba07840be821905d6389a0bec1e100ba1d743ac87e7103e1ca43b4823f0472104412693a10171023633b866b062e397c72593c90496378a036c6d1006a0e0c036808d1ce2144c0be41d3806a074c74083311d2e1b441c18e5506de2eca157ce811d2e1b4c95f41d3806a16940dc807d0da20e0c0e98e5d1cbe391c198836f01b622f45d68ba70822144c05c8e7104231c842aa882f0ab64a9a0e9c6d1006a0e0c2d2805d011a15542ac855b094e084407082af0662074c197834b808648fa197c56d000236e46e5936d06de2eb45d3840f08222e8c04c84411b6a37145d0932b07ee371a0e9c03500ba02342d286d1070615642aa855b04220abc19880e1094e15b40008dbf1c963a74197835306960d540e98e8d2876051c70b4355975a103c5d1844108b23a4c3168ba107ee4cca1a9c6770cd611342088e95175a4cac18b93c2869700046df81e1066201740dc807d017202643918e1710621d9c11c8249269d0abe2aa856d0ab6156436883830b4a39dc7248e8306de036c19782af175a103c2088ba30b46110473f8e7d07ee2e82197c6770cd60b9c09d8316855f06e403e86770cd605a40ed875310161c9c05c84110c724eec99583168423129c02e81b900fa1b543698267034e0abc19881e1065e08441a58dd9049a0354555823908224e5a1a5c34b0662084436a81a706de036c2e08bad134209342088dd3013205046ea434b800236e47268db0865f0cc47258de3030e26ca157c1b900fa39dc6ee8e49030e03541b7816783b627144de875308224f8a058c7270171023602e86d1006a0e0c2d281b900fa01b40b382af06620bec0be85131cae0dbc06d8bad082202e4393880b0f265164058808c82fb1b441c186770cd605f217dc6770cd63a7c177c51302fb01ac0be82e6855f022c36883831cee39241a9941882fb051c18b41678daa1b4c13381a702ce0cc40be82110a26395c7268df084232e9c552836f049a37620bece4b1bc63a7c0c385131351059e73b8ddd1c923a140c3836f0a2626f2036c0011b7a36fc6dc923b06620bba035c6770cd61b44187837f05cd00d601a8237282e077a01ac06b006a02fc063800102ea370a035c6770cd601ac7368167062e3884175925700d9059e035800102fa3722035d417006a19dc335806b062e08dc05f80c702ce085410842598be250d2108c6770cd60c5c0b386d5034e084419882590be24f0c4d78bad27c2374a12cce751cb637d471482eb0497061c4c642119cba377470a8e4905d6061c4cf406b846e01ac1ea80350196030c0e5816d269a092c00e8043048e0842125c0bf018e01da108c21106624f142898e031cae37c42f88187135d08466ee8e49241a3a120b6c0010daa48ec6e68db9278a36f412c81a7015b48346d8406b82da02b475e820f00d617c4a0b8e7a80d719ac733816d041e3aec2d380011b8619cc2e786d500d6301c0b48a231d4a05340d240ad815a05b477193670cd619cc2e786d51dd235bc19881691d02289412c81a6815b00d40b6866b017e031c33b80ad062e505c0ba8166815b19ac01a816d0cee1b440e580ad028e0c3c1c0800705cd05ae1988e5882cf00046de8331042100d6a0b8034825f007403b40ad8cd619cc2e780011b7637446e3923b02cd01d69a88096806b19cc335803500ea077c0dc81b70efa3af47338e7b041e386c99585f10b9e3aec03585a702d6301a03ac0ad1c6e06f41ab80751c1d02b60dc81b70efa386c03ad32b02d900d6986800100ea08dc0ef812f015a019c01a8dc301c605d2039c0011b860f540338da700ee0114021934b1ba6283201ac6770cd60c5c19880351cda232c71040358cee19ac18b807306620844071803504960bac9878e28811b144c97e82eb1ce100d6198889b113a2cc459c84110a260b942f8841301de39d477581e10ab2129c04c81330e721cdc405881f0df21dac3a18015047205bc01a808d0492060c0508df4815b04bc11b81df0cd601d40008675015a370c75e820f0be201ac2898ec11d4a054c26b8558815b19ac11b86730b9e04bc0ef867700ea0c5c19880ad1cda3884771936705d62cda056c12f046e077c03a80ad0cd619d42da424ba61e39d2108c0011b7636d47348dd0825f08dc0ef86770cd601d418b8073000236f473d8e811cba3854744806101c60bac228812f07aa08442ac84a7013239240698ddd042b010c03b42119712) (q (ReplayFast.packedGroup 6 0xaf45fb8235160901ce009828306ce07349ea8006806b01cc3358677006a0c4c33b807782820b82039c0ad006b01b401a801305060de41b181cd000248ec9f880011b724fbc36a81a71b62061c5064035a82e00d2035c82f0e7d00d6009828306f20d8c01a81cd00d617c411b92c880d71b543688e311c923a142898153029a15d474181a50962157c504403580020262009c035015a004c039806100ee004c0398061010a1b5496e818101ee04ba01ac03500260584000806b28360bb405c93cf1b863af47278e9100b606c40a6808101b6381407581531d7e038c0e38ec102e605b2071c0130002038c6e140b98da200d41c18013256a000436a866b0cea02e46e48e971caa38840a680db06de054c76e816b038e3b7c2ba84d50956157c625416b9dba4ad47108e0701d6016c72a939d25ba060c0eb8751103e1cdc09684a70956156476f40b9806a01aca0d82ed00ca1b441c18013017201cc0a6816b00ef02fc03b4173889e51e20b5c013006a1b441c1941b05da02e4071c07300ca1b5409792dc8173020495a80011b7e4db46da8db900b606f41b780e31b6603ac0b581c71b9a113c05c87210e4a20bc40f874d0e6e0774095812d05c61504173416b80024ad46da805b01024b740c181d70ea21d4c40f880b0e6e1c9c09680b9094e113c2ac8dcc81c700046de8dbf0da64ebc6d88267049a2b1a035c03500264ad40b0800100d6038c9e78dc31d7a399c7278e91036201cc0a6808101b609b470280eb02a63afc0b592dd038e3b04954816d8956058a0b5c6d50002370c030812f8f1206aa071c0130002038c6e480732469038e00992b50cee19ac18b86d1006a0e0c17385a502c21e2c03580810822038c0a9812f037a05b405f80cf02d602e20b6c013006a4ad433b866b062e1b441c180e300e648fa0b5d2b500d6021496e8181030603a40de87210e4a20bc40f874d0e6e04ac1758e5f1c8e4e04238412fa56a384470b81b301b60dbc05c8721105e1d340ee81d71c46157c0c18e25038e4b72071c2e702c21e2c20880810b4a4ad403580011b7636fc9b68db505d606f405c8725103e1cdc9cf80ab81d604aa01ac03500ca004c95a86770cd602ac18893d8815700d4032801302c20c6c3c593eb003a00b41b080bf00ee00d4a0d80aa815b00046e040ab8002372404ccdbd0be208dc6e8403580264ad433b866b062e00d49208073808a021436a93e480d7016c02e8e12806b05843c580011b9208dc6e885f1282e36f2009c0352836004c71e81df181638ec226838d00d6506c9868e371c5606cc6058e3b00be38c413a8e3301b602e4392881f0e6e1eac390882f0e9a0dbc14780011b6e019433b866b03ce01cc10f8221062216840ee814907c60fa42728e3e80e7302c71d805f051e00046db806503ce087c0a6814705c64e62035c013006a506c11b81de802700d40328001002601cc6e140138da2004c1c18035283601ac74b8e551d020dbc1ed408d83ce080a035c03500261b441c1806b00ca01ce072817480d7506c0008dbf011a0a3c31886431b9d004e01a8065000219cc3358281002608dc03580731b8501ae11b8013006a0a0403280010ce619ac03580731b9101ae11b8013006a0a0403286730cd601ac039c0e300e6026432a85c5025e088204cc0e305021b4404c82ca80e7038c36a86d300ee006400f8043009239cc1f6844b0a9e118a035d41b000237449878dbc802700d4a0d930d000219ac33a877d0026370c75e8e7b1c9e3b04071844f0a2608dc1078daf0be224e40398ebb1b4a1eec41887230172034c38681491d7e13442548d48802700d4140941b0002004c6e488d3015a3ab2009c77d006a0a04a0d930d046e39440b680e302d60b0c124817d039e05cc05580131dd63a142f8833100d608f417182ff0ed218847124013a836004c0e7ceb30a264f1473c417d889e11447754173a83639443be930d00263bac74285f1066223249cb823c8027144c17382ff039e004a0b5c6d101330e04032831f27b100d601a800100da36da01ac0350131059e1458634815b051c0e740998002370c036c0e5263501ae1988258806b01b401a85a50cee19ac3688383013201ac7368e971caa01741b780db02ce3b7c0e5831702fa3882035c099019600d4036806b039650c433b866b062e1b441c185a5015a05cc7238e491cb63844175816a82e70b9c0dc807d06de036c9e0841105ca016c05c872710161e4c0b985f11cba05f61758b4882e706e473a8e8905d65162056c293283a50d2035c6d1006a0e0c000806b05f636fa04cc6d1006a0e0c03685a5037201f400080991b9239b474b8ee31caa01741b780db02ce3b7c0b9808b0aaa02b43a9880b0e4e4e4c05c41739caa1b546f781a702f9059e72a81b900fa517405c8c5b17661c840b4882f0e9a075a04cc6d1006a0e0c036800102e601ac04c816703a636e20b3c5a5037201f41b780db02ce39d49be8555015a1d4c40587270172016c9a0932b1c25059e06d836f037201f402e816708a2084405c416780ba036c1b781b900fa15542ac84a7015a1d443a9881f10161cdc39380b9089a143407788f4815b156c0ee40998a7e16940dc807d0daa069c2aa85590ab6129c0568e471cb64efc6ec805d01aa02e404c87251c22207c99587ab2672394a056c1b900fa0dbc06d80ad1bb6) (ReplayFast.packedGroup 6 0x36ce19493ca9b6314cc36e4daf8a6624da6d6c6990bae36ae36f86b49b5303dc0bc4da78ce24a0a377c6ef0fd936961cd832e9b4715d41c287c107010f4e36f86dc87930f2400f83d29b430fbc38086409b3f03840524d6d872a0f2a608c5c107e9302e34b8326980f147c2b246658f961fe42c6866509152fce1e084a2974f04ec34f84da973b1a7c1884b8988ea12821cbc6790b3e01541cb83ca970f11d424f4b3b8d3e04ec1884b398dca1b7259bc6e907012cc63f685628f9b1f342464a5385120d8a526c6e70db91fbe3f687ef0f962094246865f0d450afe276848d020e06aa15cc2b9057d24a6290892894934fb41ba4a4782a2069251ad3e70d45288e28787de93530d543eec7dd104a1a8a49cc45f019924de37486dc925311bc28d48f580ba1ebc9a192c100174d1c005821291a7020422886ce91970e4c9254725809e028a099c05b09661c94929813291934c2c38a48bd8326024a44fc0d5084a00fc04b489b81aa109401f807490f314dc0d5485180760fe41f1840700e12106420918307fa45da420c3f907f645ea41fc043014520f6324862e9077070c07e81789073185c2254837818218c23dac0930f6a0762024c049247d05d61b781b302e920d60de82eb025520ce10182d305c11e861c987a0906315cc36e482f839a155a2ddc5bb0b7e19fa413c0830351207e29d86dc903714f40524819873e0e7433f480f8a76069a3adc2630eb520361bd86dc90170de4141880290130b1c403c6e70701200e073944a8ffb061c0eb47fb80c6072406647f580e21fcea0680948fd3108ca0f46538ca61b723f3d30b25c51f9614282c28fc3195423247d78cae193c36e47d5a83e07623e8c16f25761d0a3e3c6570db91f0614187c0830307340c047c587120f823e0c1cd1ce51eee07a813e8f73072403181808f6f076404a87b5a6ca1d3a3d5c399079d1e9e37687188f4b039423147758eea04223a0d2d10dda4c5c3a080708f4700dc03747a18996492a3cfc2db0cfd1e56328864b0db91e4e06080bf06c51e46384812e8f1f099436e478981c2068422180a28f0f0104084477da6ea0fc23bdc31906cd1de61c983ca8eef00c41e64775a6161cb23b8c6cf25c51dae244810a8ecf0a443194765825a50dc0b8475d898e1ca23adc44501491d662cd83ce8eaf1cb4084475581de06bc38c871b262e104409581d705c60da41ae475387260f323a5c0e1088202923a4c393079d1d0608584e102591cfe204866906e90e661cc83970cfd1cee02682650892029239cc6df0d751cde23783ad09150c5635885e0861b0c3433883148e6706ec96b407580f601d237bc05d0ded1cc606993528e53019c92744d9823e1362393c07f28111c962279334815706c4055441b8362106a391c07b0f211c8613987568e3b000491d406f80b201ba038c05900e117d635f85f48a2f1b0428b45918d0616420b7c07d02dd025e03d8096847701fc11d417180fa05c21f2c05f07c90f8e02f83e2812701ec04944178102105a1f0c05f07c10fa602f83e887cf017c1f3421980ba0862109c05d042504ce02d8132825b016c096413180b604c2095c05b025510560408414812b01ec04a448f8d0a123a246c68509191a9634086a486671b0c199451b8d82146a28cc6c10a310ce63618338866f1b0c19b43358d860cd2354c6810d51122e342848a8e2f0d0490245938d06164a2c6c6830b19163e341858e8e1b209c3ea46fd904e1e1a37cc8270ff50fce41b83f28deb20dc3e046f1906e1dc2377c8370e91005640f80148ddb207c39846cf905e4aba1b5c82f06d51af641787b88cd31e843cf46398f421e3a312c7a10eed18863d087648be71fd43f945eb8fea1f822e0c7f50fa116d63fa87c68b4b1fd43db45a38fea1d2a2aec8191011153640c88068a1f20643e2450d90321ed2285c8190ff90f6e42083da8a13210440144b18f2a203a257c7950fd110863f3880c8833202c3f2441390161f5a208c80b0ea50db6418836c881720c43d24409907e1b3a1fac83d0d9d0fce41a86ce87e320cc36743ef90761b3a1f6c8390d9d0f6e40d8668802b1bd400a436d8de200521b5c6ed002905d606b805902e90d66077805b25e905ce0d7817286af01949f543558d82501a1a9c08724c50d2e07284688153020c05440a58106029210fc065043d089e032822684470194111422180ca0882112c0650449091e04382468483021c1204243810e090a122c08704890cbe03383ee827f018c09f40a38106028a050c0830141029e04180a682f702140bd4179810a05e20bfc08502fd0c5e03383f2800f101400342ff80024e0a17dc69524e50bbe1cd924a85cf011c92042e580023742157c0011b990a4e0008dca84eb00046e442598002371a125c0011b8908fe0008dbe847b00046de4239800236ea11bc0011b71085e0008db4842b00046d94211800236c2107c0011b6d077e0008dc2839f00046e74181852203320bec6130db905d6a0a806e82e701f4076818502dd05b637586dc82d700e406c872f26d1053640c8774825f03649b440e38dd2486205cc6970d6502662cd83cc80e7019c1fa40358db20dfa003c0130cee19ac00392b5042d001ea0b807327de004c141803527aa35d40098367039a001a039c013006a4f5471a8035002601cc9ea828306be39e42f892c90c62)))) (q (q (ReplayFast.packedGroup 6 0x1b5c19280c501760e1432782c6867322641928e1f10de0d4448f82350bfe0b3c19e8083010e14bc19c8fc5030e438a1a8c079128a1ba4192834f818a030c1b3838083ef1704245408f8c1a1b7203cc0791c3e21ba03cc899067a1a043618087010a14ac42680790b46229c1f887d9115a05a41aa88ab011e13e485882351169023e27888a480f3009c1928899109a1a04295833d0d8601e430483f10fb2102431c82cf0306023c0fb893b0efa0d5419a892b09f2252c278890483ef0cf430482cf046a258419c408f867a182448d8235067205a448a40798d1a14ac19e86810d8602240418079010e02142f383f507e617cc41186a309e2139c48282cf0a5608d40fb90ab20de3f148a98351069e023c0c38e03089e159a2f3c089010617dc30585ff0bce254c48d85390782112a426c52b11320cf434086c3064a13b44268c0b0d1a1a8c41183f30c12254a605c4ed0a561a042d1887187e6208c354484d810e13b42958183067a1a043618083010a21c44268c0b0d4e208c1f985ff0efa42ac1288fa29817021c45a823522b1213645d80c50052087c19e86810d860214353882307e617fc42685d112aa1df410590a490e314ac276833d0d021b0c60583f310461a9c4384c0b8bfe21f247bd0051ff2061c7c748938d1a4892434c083010e0af437e480f8106021440744f78a6613dc5c3462b8c56218621093d08f3715ec2c74785818a030c044836700251df644988688bcf17fc4874467881e145a143c46f0919009e23385e7050e387c46a8027018604fc062835d0f0a1df4194886c8f0b25ac06280c309fe387437086df0aaa18c47088089010e021485690c5218e432484e90cd0abe17c44a2477d828623da2f3c8d50bce119e1438027018604fc3be846709fe25aa3bec6e312d5119e0618027027e0a1c23343398d86021c04283391c5e1df237ec61104cd119e605896a850f119c46a8e1f050e1bf443783470f361e144b0889910c208d44b248618106021c0428fa12132064c7fb479b91aa179c37e44678dfa0a1c46a84670f36179e43088ba88cf020c14386db010e099c46a8e1f10de0cfc28e86810d86031404480850c62384c4a189651c42385485785e707ea17ac494891f0a6614e42334e21810a388480181432181388604280831f56064c8514e158d8617942f884090c720ce416788ba9c27235470f8e1190de25860b48942912b099c06280bb05951bf670f86fd10dd1e6e36d8083010e0af413341f78d860cf40fb46fd8dfa0a1c06180c506ce1e6a449c1691275213642689610c0a224a426c5f90bfe22523cdc8f70f0b1b649ee46fd9c3e0314061835d0dfa384442746fd850e147436d86811c3e235436181290106021c167868d1c26214c19d82f50f0a1bf43c683f30f3648241b98295049e099c4264e13818603141ae8e11810623dc0a18e11010a42da47bc083010a239e47b8e14850f387c43788d5050e05140a588e712850a1e143894283e71a340f948f79c26401c0c68fb290c30d2447b42878186009c09f8287170e387c46a886f02d22184710891e9c2b385484e4e2189de24224a5c3471c412186041808510c23ffa473c1690106021484d8fa303263fe20f9c2f50d4607cc41648a185ce0e12430d0a103263ea2143c0c3018a0d9c14348598b8220ac35346ff82d21df419a45a38bfe22d2143c8e70112004c0a186dd070217dc09188610286041c3408e1f11aa1b0c143884f114e228419f852502d211bc1fa85a30bd6066428c81d50a7e15d445742878d021b0c09482cf0d1a0a1c42c88530a420cec1a486ff07d90a1e14388f690c3050c70f88ad1c4e2182473c8e71295389e14388ec9297050c70f88bb10de0a1c47b86e91295239e0a18e1f11aa021409188e7109e229c456816909da42840ea8e291141239e4a1855b1c4e21bc0b48e2911ce3882714c0c50112021c04286e7123e18c427690d921aa42c42f889649c4f0a1c42c84ed1c41389601b8071281a1c8a477c6db034d239e47384ed11dd388e04180850a6e069a710c087010a42ec8aa83312331387e04180850236068a70ec6970d6d1f363e683ec9c3730442454e198ff20fcc330858e9c2f20b43524e159ff6064c7d24e13830a061c7c84e0f831a3eda143c0831c1e0a1c708cfd1030e43ba707c085216e0a1e1a488d483df0a1c0f782209c170a047034e09827611d424e923709ad07de2ff823507e24dd419941f583ea07dc33f4e0783ce0882233c0e708cd3816228838d0b4e0fa2701c0ef02c53806040844f0d9d37fe06a80db1de937f60e281789bf718046dc4df98af648926fbc5931bdf488c352490d80c637ba480c57b0b1923e648088f907622432480c3b3075a24026fac6810d4e0d049f34df386820a949174df18e0220a26f7c06709a537b61368271203537a628984149bcb09346f24de7849a226a6f2c09327e64ffa6f1c7450e3602526eec2830585376e14183649bb350340494dd78be60fd23b5c0410ed537562f886289ba7021c14480cc9ba30a3410f4dcf8c161cfa0b1c05b02c5373602a80329b9716146e4c69d0cfd371e0e180fd027d371625d83169b87149c3f78562859b037c05242c5859a03041624dc18a7a027c0d54dbf85060d9a6dec7c1070936ee282925c9b4714cc6d14db98af2163a6dbc46d09be12326dac5370ae9) (q (ReplayFast.packedGroup 6 0x2f403082df08d23dbc3ca84030a3a49b2201c7df10e6384416f8061017a11a47b786551eba036c0328f4b06a23dc42d38455126a018c79181b11eda031c02b86270d521ffc42485a508060e249a3934312be0fa2313c7df10e6384405e806500c6018402b8f4b1e4611a40d886370d523dbc42483510caa24d47b88f5d08aa169c06d93d1123210842e8862712a2384e2bd85fb0b1d38460308f3902a23d0a701c5390f29370e2d2882a8c2b032405e864d0bc618541634c0b8f2a02f4234487398160b7c439495989e213ac091891c923325646e186a9123220ac08e85f310ce14ac2b14c0b981623d48294daf80ae06c495645cd80ce411a2e4c5cd0cda1722605c94d0fbe02f4605846908c636bc26e84f109d6139448e892f1bf714e45c34de588723e526d7c06500ce405432a902304522204354882b0be6158c28e8794981725341fc800f817a118c23486550ca20d440328c0b202640fc81080d90452003c6d79036801f019480985a704f611540318fed017a118c21184690c6e233c06480c700ae00840118081071a003c2f8901d0482092495886dd036e14f40bc8ffc9b5f10d43ca4873929a02f40338873205611a423183f9205240bc605c43d0f2921ce031806102ba21cc3ef80670a0e12646058d6da34e0fe48d84c0b817a11a40328655181625ac1fc8d6c981701840338351113a02f423486550c6e118c0638bf30aae46925f9c42300ce0194031805707f200ec88f907b21e645b413d80d7036201bc384870b0e22234c9b2878123560ad421c81d5012a3f4a439c4dd09f22fcc1fc894d017a0194234846310e6302c32a87591adb4474114916a8eb3009400b87589817019489391a7045210f43eb917290e71f7c4408dc310e51d1e3a3800d07d12fce03388f5235d25ae0338065223e1db432a91b092d301ec01b80950e321c5496893170d9e01bc104812a8f4f064c3d3496592ca427c0c68fb492cb064c0c28fa692c311d429c8bf28f7b174434d87bc92bf129c2ab495b8b4217824abc025002e183c30683cc903b14ec40e4955871a10524a9c1b71c0514660638021245605e2084c46f09161f243ec8519030a04224a6c0c700c21554157494b92963bd40c68f2c9297064c0c28ef28f4f02543d3810a926b09ec1368f710c8a3d72499c5571e8924ae306859e924f00ec03883b908161c2a48fc6090b25246e15e8384922b031c2ab48a9925a175445443218d320c8431c490588da122a481c2ab06ed21461c4885091ff23a4155892c91fb23fc26f84eb11f923fe47f84e112451f7e194806111ea3db43ef88f500c6019c26991b9235e41fc1fd84ad11f922a649388a9041621d247ac0c70aa9233e05e84690c1e118a430c22922e11f7e27f87df0d62031c0328557224a1f7c43080c70aae1ac40338351235e169c8df48618fbe1ac4063850309fe155c05e8025002e11a42ea85d7120624644a683cf076246923efc329119e031c27f855710c21f7a467c0c900ce019434a86b50b9a1b7c3184861920e256c1ee89308fbf019c8d747bd80ce01943b7c57f0b951db603380611ed208a48b64351817a0d423afc025086a10723a3c26d11e91c9e0db81b925091c861c483f707c11bde1468ee08963030431a42ad872a1072153c27101aa4d1a0b7c1f1043d003e20b862708421ef2002c331049a00140b78003001e0a9a002c7470e8a1db438d8727000a024a153c26b1bc90a860db80ef030a1d92109c0810be2078415086f704261c843af82a70962189a150c2a104761dbc9ab84b128460ab431342a185460a8443086268abb15743ef48bb80c601840ab48b78d3e19fa456c607115922d623b83cc91670ec448048b186364a3a456c3af0b1922ae300852709d60ec4332487f868a21fa453c6db034e069402580a4914b10ac2da87fe910f167c02a8d6c90ff182c04883ef0a1e10c2437c617013e099a426c60906820a7c12b45db910e01e4437887f116622944588dfb00f2176c437887f114a22c430088b3109a1b8c3fc8813064a0314061836706fe0a5431e48a583fe01e244ed1a91ee20fe48d9487f92be01e40ff887e91333d2c88e83f9223d21fe105832500f2176c43f807910d203143178325069e176c4378029043e009c061802b010e1a5c039836711321aac4528965113a186c88948a5a0ce44c4895912d0c3612b4495489d810a0cc4891893320ae12b48534899810e021488890a9066244ba43fc8690bba18e243ec8010c4208aa437c86912d1176e03c886910de07fc2ed487ba21e44842f8912890df0314014821f00f221a4192886f116e21fc3c2895690df01e4434832510de21ec062887d0c5e186c8e0486f80f221a419280c50112021c4379159236e18bc4aa85f1238121be062807910d20c9431780c50052087c3c2884d2381205637c8814909b186c45a47858416449a3bec6950c731b8c35a434f80f207fc1a745e78dc6140c35b434f80f221a446788c7113a179c1a788d08bcf180434692250af623322d1d1591faa09348b9407991aa0d3c03c896a869f0c94371834e8acf1a5435a43518c8611a219cc67d05c1094627d8e1c80f322ec0138785064a226403c8e1f067221bc1a882511b5e24d2128c681018a020c0438029010a14940b482cf067a1b0c8558fa320b209442048639066a0bac10f90a486a3) (ReplayFast.packedGroup 6 0xe9c0be8063087612cc783800f1fe910ee030821502fa1bcc1d3843b001e23fa329c80d0ca6242a47fc43b0846114c05e806500c640647fa8433088211a40df904d1f36020401b80d111fe381482a8649204a08a41368daf201d23fe068808100ca4064064805700461ea49a19365268e1c8c13982490482407a21dc06108a6018c783843b086611040df8f131dde3c6405e846900c20194785805706a2195478d8f0d1c0a4d0c153443b80f60204777843b1e250e461c8872a86f30194033901504da09e413d9023206241241bc8645121523f60a8836491d308d490446f386ca1bcc2b8806700c209643f746f392920d940be837b00ce018c05e846302a23fbc0df84332082113c3798957087a23a427c83a709ba23f449e86a91b860ffa47ec541126123a6033806104b21abc36e46f380c2019c12c80bd08c605442208f9500f610f44ab86dd00ce018c7f78065202a018478880bd08d2015c35786570a0e408c253800286f70d9405e806700c202b41bd89570de623a42348795236123a603080ad10611bce37988e900c21d647b748e982fa114c01280170de60f2c220843306f601840568365017a0194031805711d246dc84091271faa02040df84b301a21fbc23488fd000645ca47ec065224e018c8408025002e0f2c21991b700ae19248e0827b00123812474c6f30eb11fbe4ab88308de70d9424c849580c601840aa4391895e152a1bdc365004a005c24a843d07950d9605e8025002e0d941bd83910de610f41e5853308c51bce03380610b4b16947b483fd234116961fd83f71ecd0e461bd836500ce01848168f6b235a0e441fc91a286f705f429f890d06ca0dec29a8533004a005c1e586f305be16923b6c68b0d451bce194891d122613bc49745a580ce018478a904307f240e21bdc3650daa1b6c05e84630db2146421a84430a7a14e421e84230a3a05f429f890d00c6018419483250b4a0dec37984b31e520fe484446f39246244c42d892f11d21fbc313c1d50ad1169647e891d12250dee033806500c6018402b8f7f211e44f48818fe323d6434c0df80d7089e03bc2d2436580c623fc3b6836507f60dec16f8ff086f705f41b284b30a7e389a1b2c17d0a7e2434033806500c60d9489e862720d50d963b6806700c60d9416f8fee86cb05f41bd853f121a019c1b291830c4f12ac498436584da23fc11480d902fa06fc1bd876d0c4e14fc48692d50de60b8c6058067239215d406480c70dd20d92313c627115302f44af846880070364114826d0d9e058c384800300dd189e29f890d0c4e019403188a9231a452443a9094915314fc486862700ce0b7c821462780ce0fec31389231152157c883462787f6019c03280630956139483a862720d522a60338065124622a42af90de8edb23fc033837b02fa14fc486806500c61db48d6907d224645bc43ac4b3045221d23b6c06702fa14fc486806500c60fec83d911f0eda302e255887491ff018c030815d02fa14fc486806500c223fc6058e210952382449188a90abe3cd2710c06700c601847104c0b80c23e240308293181523fe0be853f00ce018c03088ff1efe3ca42598e27921a24c247fc17d06f614fc47f86e50ae923fe29f890d00ce018c0308e271ebe3c9425588ff0ae9389e29f890d095224c247fc6e911fe21d2454c0bd08d2248c31b84f1125e0c8c4544e219e4a3cfc255855f1245382603084a91246157c7a3437b80c601840ae817d1c120dec47a8e1f819202f43eb82ca9c2b477c1fe91f29c230fe41fd91e49c1323d429f86dd0aea233a4abc0bd087e255c2324ded8d3e38224afc0010f29247627484e11239256600086dc910b08a444241e58a6a0f2a0bec17d00c601840f2815c92a33e0c1fb8f7a929b005c6cf89198c221b720f2c2df03c924560d881dc8723009400b843d09360f2a0bec39103ca01840be856d1229245e01f824d00e924560a88f6c9217032405e82ca91f31b7447ac06500c200947658877800e09d2424c8f912160ebc48b42878a420a1a0bec39103ca21240be4873817a192c21b846490930fe4033856d109105f61c8856d02f921260a891ae82fb15c42b9850102f917368e2880b22f905f600080bd02fa479c8d286b10f2a1b74201c4650c26178a0bec001004a005c1e7817d07950e46201894883cb018403381e5208a018c1c7840303ca173403080671e22019480a80bd08d21954313902283cb07941fd839120a2414c2b688f4872307941fc839100c208540074627845221da1c8c1e507f20fec1c88061042a01940318057209e405c7f9903b0ae64034424843f0c4e14648004849804a005c28083ca8c4f03bc0d880d7084610cc220904b1f3211342d2c18712d10e460308063071f15b40ab41e580c23c642d281e500c6018427e815683cb129c030800d1e11078e0f281e307b50bc62d3827b268e4d0c1f4801107220e3c9bc82f105d21a8c1ed88208b4b018478b806302ae15b403089151e2d100e06380610ab621cc2018f171e12154c030855b094e3c64006c06300c23c1c0d880bd08d2019478580671e22015c32a83511e1a3c6c6f680db08aa169c00483e9001a00440b140098f5a4d0c9289347001204b2201c5a50ab621cc033806108063da40a88f7e8b4b156c3ef80c700ce018c26e84f109ca24bc2aa84d288071f7c4ac8873129a))) (q (ReplayFast.packedGroup 6 0x19c03082590f2a1f5c01c8fe5230e0deca06812e8d5f02f423488cf08c610e4221806700c2096436e87950fae191c8fc827b01ae019c02b91ef230e234c3c8463f817a11a4231800d00ce018412c800300ca447c31f8fc108861e548a0463f80c6019c032906b01d602f42318423119e035c01c806104b2064c1bd87a70e321c6c24093170e82104420d913d03b2129c28387df0d5e150436e853d10bd14360c992bd06f509e6001863f04f2019c0308259020e018c0ab84378ae210da13cc00d000600e43a79365020e019c032806300c2015c43c82791086055c26e850109fa141442b885b10d61a14236868b0d4620a4410850d0fa60ffc25b83ad075203ac1bd836d1f8237ac0f1463f8ab6003406b81d904f3031c0c1802100ce000c13c840182f2259213cc18300ce018412c80bd002e028c29a810700c6018421b8156801b019c03082590006018c79280eb001a09e47bf8f3f036204b498b8751080215c438e80d30c7d1c762b8855b00c2019c0318f25036209640ec81930c7f10dc77f440180c2019c0318f250006003479f81b101d604b439a806100ce3cfc05e8463080218fc01e80411dfe11047bb463f88464d94030806700c63c9407580651e9e015c1bd8eff08823ddc21c863f1efa3d5c1c5853e86f7064c1bd463f817a005c12d80a08803108c965936500c2019c0318f251e7e03ac0c184011dfe11043c38f768a7f01fc0f0836c880300f41bdc0d3012909e6030806309ba041c0ab41e58dda1d0a0bec025002e14cc0f2407583261eda006c17d000601840338063001a3cfc083827900ea055a1bcc03d06cb034c3d34075800601840338f690192137435884010a1a20a4354896700ea0c7c440880311e60aac7af407580c2019c2b68f810d6215cc05e84650a6a018c79281b100ca3d3c12c88b905d63dcc4058f5f01b610dc36e8eff007a01d213cc00300c2019c0068259020e1fbc45d400d894e018403380631e4a3da412c80bd001a3dfc231846902fa1ac4701850682fb01840338f82801b12ac27284e90fbe251a001c06700c205f41b2800304f20de400681511e210036006806110e90036031806102a23c1c78484b300190de613c80bd08d2000c1bd817d00ce0194031806100ae005c0568f0f1ed23d2c7918f6708a63dbc0df84b307120d4432a889d1eba169c1f487b10e3a3bec3c4879484f3000c1b2817d00ce018413c863f1e7e01847a386b10ae614fc2b883788e3b01ec13680d50e5518fe13c800300c23ce213cc63f00060dec1b2817d00ce01840da871d015a3da47b384531ede0e242b888fd04f210dc77d42798e3e02f40308057004201ec069803f0e5624d413c84651eca108c04a8183030e37f479748fd80c2019c7b480631e4612cc22980c90f620fa42d085a7108a3dc238ec63f00060dec1b2817d00ce01842b8871d1f06019c0308f7711fa3bfc01f80d304b206d42b9879500ea1b7247ec06100ce096421bc57311fa1b7203ac0c9017a019c0308057004611942118617086e09047be8f57089e09cc03a824d058e3d7a47ec6d7017a11144a684648e3b0d9400185710e3a018447e8f190a0a100a47fc06100ae211c3958dff01a63be2423c26d108d1d1e22980c900c21ec41f485a10b4e1d1c3198f8c909302f4232860d10911c761b2817d106214fe29f80c700ce018c0308025004219d433582171d960d8426d84b30e3a248243ac1511e31211e1398f54908b190c3194747817a1b4c36d879508ca184c2ec46f380c6018410b8f2b0ae215cc35883788c7f000c1b2806500c23d2c7a985710ae61ac4178c06100ca08e41bc400386ca019c032800305e2447c0a8901486f3100c36e42f186ca18fc17885730ae22562178c00306ca0bc41bc806702a240221bcc00300ce43ca178c0bd08d218dc23182f10076000c1bd836502fa019c02b80d7036a0de46b6896b06a2195403791b317e61c2422b827b108e1b3a1bcc1b501ae02f4234846300ce015c0a8904706f20d4432a90492046115c114806f0e123804367904100f6379231fc00306ca18fc47e8067208e1ac4201463f85e200ec001837b02fa032405e806700c6015c0118d6d20f6192c43981bf08ca46ac87984230c2e111422780d704823f4c8a8827300ea0934163916c880702f4325840285e3000c1bd836500ce46840a89034842b15fc2cf400f84da1cc2001c6f307f205f4229837b06ca02f4033806500c2015c47f81bf0966003c6b6911d042a11a41a88655113a45ac2d380d904521d1c001421580ca44747548ea7096606fc22984dd00ae116487884fd0a0a035c496884510ea24bc17886a91be218fa007c17d06ca0dec1fc86f311fe01940a89013207a003c358853509fa085443a9020801f0004007903c895f151c257873c91ff018c83c81511fd91bce0be836506f60fe437988ff02a2243247fc0631fda12cc47f490d921a1bcc1fc837b02fa02f4032806320f2447423288750caa45aa486c365017a242e27e846291ff114c00080bd00ca018c02b8fed2026003c2328651037e15c432a894d20423e4c03d80028fdf15c43ca46f387f20dec1b280671ada054481e443b88760f2a1bdc365004a005c1bd83cb017a10ee280846286f70dec1b2815106ca1bcc21d421580c2085430a86528de714d403082150fdd10ee03082150de6) (q (ReplayFast.packedGroup 6 0x1842e682f11ea517361c6844d00c2015c00a88ff1e0612cc3a3443b80ca018402b8f4d1e7a005477e43d9817a018423288490f2a3dea1d4c44d01d60f6421b80bd00c2118c4678469088617340d886150876036c1d48f628c2b1e5403280611ec609b47a945cd80c20ea47a3443b817a118c23488cf089a031c0308163094e12cc2a983a91f150f6621b80bd08c611a422180c700ca01843ca8f631e8e3ccc7a9855501b609b40c287331f150d4e06480c7272a004a104c061004a02041048ecb04e908261048081017a01841a984430872111436e843708d219447c34353817a1aba104c08100f602f403082111e021d7c782879510e620c4234412f8e6a04bca11420781d6058c36784a70e5a081a097c3d9025904360058377071e003400188f5017a019c03280610156042432786490cae17247c6810d0ae2118c28c853d0886252c43385a71ea5043608488f50fad042605e846508d204242b885730c2e23e2084c0c9017a0b1a055c8f5019202f4086400b86ee0e3c0068003017a005c00083f9001602ac0be90ff021243a43ad86550ca615c4234410980ca00040be90dd01d602f40978709261609e487e856d08c611a422187948157002c00683f9000603ac03280ab21c2437438f8fac8157002c00683f900020ddc1c780c9017a02ac08490ff021b1ac432a88030c2a11a42b8880c821300044ab82b1087a203470f40ab80160ddc00680030156042406880d91f5d0426158842301d602f4104812f0e124c2c13c8109021a3ee431b856d08d10ac605e8025002e10ea084c12f0e164d9401c8109012d08260758faf0e3e43b2086c03901d604bc114826d0e161c449658781056204240868fba82130924075812f0e124c2c41a870b259600e4011824d021a43e41a990e68157002c00683f9110a43a2005c00d07f2000c01c837701d602f402b80d7036202ac2b8846308d2108c21e8443086a1cac005872f1f9245e40c9844d12d102ae00683f9000600041bb838f017a015c084800b0412233c23480ab0f8e02f40be84690f2a45fa055c0bd08c6108c234805700160fe42e6872f01563f22397c1b101ae03ac32a86491fbe47a40c9845512d1173605e8463084611a402b800b0072000407585cd0e6a4d94965837b0fae04347e745cd817a118c211846900ae002c07580c704f2106c25383d707b200542ab8feb0caa3f32104c1b101ae00e407580c9004a005c2ad856d0ae614042e682090796108c22c80750e5e09e441a8feb1fb2202c7e6472f81ae032405e93170ea207741b482cb0eb23f3a104c1b101d6082498b875103b207740c983691fbe200c7e445cd8ab606c406b8001017a005c0be872f041309e441a85cd23cd04260d880d7001a0fe4001803900020ddc0758065021215b42b9850104121d0413c817d22691d062ad80d7000202f400b872fa62e1d440ec81830f1e0282104c3770ada156c0d8800301d6003403282091f7e44d40c987e704f108261bb856d000600340328025002e0f2c211875901d63f0c8a5837b119209e2084c1b101ae00e426e80eb017a0194231842304121cac21988a91f86451c0c9837b0f4e11341c687190e2a1c6c37693170d7a104413c841503b2147c084472b817a118c211846900ca015c89b8fbf06a2195403d837b2272445c38a845504e21b3a104c0bd08d2118c000806508821e5489b42078e5e042a005c1b101ae03ac097822904da1c24968930b25e2106c1ee83d9001502ae0c9807b01ae00e407580570e5601bc3ba81b101ae00e407580ab0836082410383d707b24b92397c4810a0d1cae0c9803901d61cba38fc0d10072009400b80230b3604341e682030dda108c12487190e451c763e5848a86ef000c08388ba841b064c0c28fa882570ddc2b485f30f39005601e807b01d606c41bd80d30e321c5498b80150d9e0834095464da62e04b20bec957017a110423184650dca05f436e463f92ae032405e865510061194234843d126d12568df91b50be2455a200c5730ae21b7213cc1bf096604b2086c75909020432131c1bf025505ae152834106ed0036006800300ce09e4879816b21d6100424a82630c7e193488346af886e118a326c0bd002e028c033806104b2194c29b84628c7f1254131806700c2096488384430ca51256033806104b2032405e80170142029429e91070ca61934163440180ce00e47da80d1080218fc38c80930492032405e84948c7f019c031906101d6019486f9317106a43dc40591068803019c0638021030610020b5c00300ce09e400680c7004205ac0c184010006003413c806721e605ac0c1810700ca437c09787090e221e04978826d0452036405e80170142092415891070c6e019403390df00c2018c12d90e502ae4d54358895a82d7019c031906101d601940b590de892b0c94161438f8006041c24a427984f206c40318067036a42440d7905d00060184083838f00c6019c0308259017a118c467846921260ea6328851884f3003400180d70072031c05e8067004209e42318469084618fc357871d0a7214f421e817912ca210c42b871f07521cac38c837b1fca19547e5822910951cae06b803900ce018c02b92d100de04bc39590930caa41d2395d31701d602ac10380148e3f0324063806700c63f7484290cf06f603ac3aa871923864c5c41a471d8846) (ReplayFast.packedGroup 6 0x2c443058cf8910317fc2fe8ada90ff02441fa85b5085d21d643a887f13be14a44fa487f8a5614c466648758a5a149c29789e490e70134051486b93fa14c466b486783aa1cfa431c5fb185d217e2fe85fb13cd216e608848e90af1afc2bd85fb109749342c748498d163572423c16913a9210e27884e91a9920fe0018906906b1f6c59848318c0221c215fc4ed057e1aa20d3c161034d206e23d8032857f14f441187cb057d203634d84d090171afc2be86890efe1f723f7c5c10ffd1fae33c866d09a11f862718a348fbf17cc2b447dd90461a923dec5d30afe1ef210ac5d304291f1e07382ca8f7b1a542e247bb89ce13c464547b588fa19fa3d3c7d90fd51e76276848e8f230db40ae47898bf637e23c3c56924d61aa22d4c3dd0b511e061d892688ebf13ac26f8c9e8eb7292435344098c0210223acc8230d451d562728d148ddf0a2c32c419983aa15a437781988e8f13ac27684df19451d062fc85fb143d1cce2fc85fb1af91cc66cb86011b15001613780048e5f14c443f409980aa0262396c0d30f6900560698014854f01ec153472b81ae0762391c4f91bd904ce0df813285d717ec175420d8d16083238fce111c291c762fd88b28e23039c3f046f781ce513a379c03d11791ac60e385548d5f071c0bc437b807a0dea329c6e71235179e2fd890086570cac2f3465183921bda325c5271b6d18fe070875a8c2b034439144b780fa020471e925f1c7601fc718941b1c5a4a7472286730cd612da2e6c17f005e4b7476581c5002503260e380c884a31b84128453f823622c228cc1c702f5143600f841c896f169c2e7895c890b12ec465443b83ce087a21bc68b0fba481a20dc6091b71100e140822487b3079c11143d78c0216321d4c6411be21aa21c7c67d06250dde075803908364b4c0384175807205d21b6c7bb02bd0d9607080a686a707342aa42098a4208221a8d1b7238217c48ac42eb87662402158c2b105d6180c3008cf885d70ac46c486071a090ac62fc85fd0bf633ea12ecaef0c0a34da106c4e308da12da104c52f0a5a278a0bec20d1c1e4282097c533093d0436347868b1b29042634f869d00e5040e65f861b1985008e01b80228193040c1b040bd81ba20fa055c1e9040501d633f839900c7161c01940618b660cba02bc59b00aa080c2f1825d0d5a100436e843d08c1008e0688dd900dd005e36f83290d69003e29b86e512310036303858c801702f400b881b0141000e1bb806300c2002c006807500063c7c05e846307f2003c031843d20bd003e0318061042e02f4234879520c5000e03a800b071e00340018107004600e41fc80c9021204bc007806300c2085c05e806700ca233c23486dd0f2a191c7cf906d212e17240c985a710cd003e211806300c2085c03280570db61b6428c843d086a41a48468f9d20b6421c055807b089a003c83941098192110c1fc806300c2085c05e846902fa1e5484640c9817a118a011c075017a118c001800b00c601840868ef1007a01ec0328f2100ea085c1c7800d019202f402b80230846233c23481090db210d428c8f271e3a113479587310156091c423410980c2018c10b8108825f14f40d5410d801601d40308063042e02f42348463088604263ca8f2a80eb002c006800302120fe401c85710ada15cc2ad806300c2085c05e86dd086e255c82f908b211a3e7406b81b50c963b3403a410980161bcc1c740c78a72128a05bc52108de122a010c8230a4211bc38e4015807a01d2005c37700060e3c006800b021a02dc1a98021004a005c1e7850109f2005408480eb018e01840be8f011dea020422682091df209b417884b30aa63c0a084c06500c205f477b4015802e00941e68423079e1204075806500c200f400a83651e6900560458017004a0f3421180c7017a018402b80151e8211a4226810905623cdc6ff812f037e24ca158c0610c7e3d1a084c26d04f63cdc3248f4880430db41a982b1084610f41e08109004106f66eb8568804300f4075806500c200842868f34804300f4045806100ae005479b8f411bfe09b4226812f037e06dc0de8f451e5a3cec2b687df0a0e129c01087a91c0a3d241a88f46804300849b28095030637f2097c057002a00f4045807b01d6018401086fb025e0bac9b28f3b012a060c6fe894a802b00f403d80eb0362034c00a837a86db0d4c07580c700ca01840be8f011dea3bdc040844d04123be413682f1094e12cc1038f0284130ac421e81098fae042205bc10d04120dda00ac71926ca4c5c097812d016e0f5c00a420988660ac2086c10d004a3b2a103c56d0aad0436006837700160824086800301d60324032806100ae008c1038f411ea23de47b081b10712010406d826d025e4d9429f8f590482092412d88bd1e010bc60d880db02c5081e006838d089a0e3c1a98377001608240868003017a01841d482f108c6233c2348423089610ec36c853d0a72010428c894b10ae217c24283b10d82218c103836d09fe1f7c259885a86db06c442b868500160ddc26e800301d6019403080570a0e21ac25387bd0d5204b443388210e6a1a249b2836d06f6078c77b420780c2252c03280571e6a3cdc7a38f2d1bfe09b435881b7040d0bc61a9820900c215c42b685730a02141417881b1037e3d12178c6dd0192018401183d9084620e422c824105e2100c7a342f180ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b3602681ff1b3d3b2e26e84d30e8d3b263408870916f0b4445b4e8383fe183475485810b3e074c741853d0f2a4b0c0568ec7a59e004a489cac718e2311c63b8bb318d60cf42ff868512253b0629e87949d07007c6cf40219d0600825a9cb4d16a613b45ac4ebd8ce20b44751816f0726172a75dc33d06822eca759d22d1d463aca75cc69d1d2e19fa759c11505c13ab61a48c0e9c6b182c12b4a4f87263a8a51fca3f149e0d2452c48f99c6a23e2755cd9b046a304a754c1ff0e953a9e34f87b49d470b4c16a80329d2f0b5c74b474b809e1d2a750c1cb02b93a7e74f815502720d8274fc13502a9202e340880a9d3b2c3c582854115f93a5e16c80328eaf29d45378a850eae29ca74ac28f04413a4e8b391d50662435a109c27b04253a4629485689d1317f46164e8799ee103c6b14e038bfa380a3adc34906761d6a742cf6f22e63a0611491269cff46448eb836f22192ce629b8b389aa33a0473f8d509d07309461c83ad188d2e9e34f929297232e9c2834b7797222dda740ccc91a8213ac6c34e7f89de13b465a402198ee31ac6238c5b00424a4273ec4ef176d39ee07c80fb0cfd20e629e88389cf31b640d249358d161a246ac491b923624d273bc04d014939d64ae84a49ce739cc27784e3193d39ce64984e91a2939c660b84e9187539be1d888a29cdb371c0ab4e6b8af622b2734cdc7034901ce1c980729ccf103c6704e5f9bca1a8a72ec5210a5a33a272dc6bf1a7539561d98e548b53186c2d44e5981ae11344284e5782360692691cd750a4234ea676cced0a42148c66b4ced9a4614b46764e558762321a22dc45b0199394e29d849e9ca317fc58b4e4f89ce344a726c6e724e20e12725c52319e535c635f85231ae1392634d867f00c716140314e478b0e00ca1ddc3bb0945391602a83cd1c8700c410140758d3601d2720c5fb24492b9e27384ed15cd26a62fd8e38912717ec2bd88928eaf139c4d4436b86d61d5a4abc47b0b0a255a71fc47b1b9538f635e87148f371e6c3544e3b8c1217ec5774e398d461e6e911879a9c6f1fe43cd4a23944610aa47cc8f91a5d17be04485ee9c6b149c28f8d2491671b7c34c831d11652c4e028808c95d32ba42fc85ff0bf62c4a58dc5271261240630783d291471afc9268900902b205432045f585562c6a2d5c57d0d22186c10585aa8abb15742fa447f806211fa17cc05d05f2228a719c40f085538c61cc83cc910b13ac3ff488191022212717c81900e5215e34188569c5b0ecc05b87ef8fde164a715c28f02dd23fe35f85ff11fd26a634589a89c5311ec9164e27854a0a8c5284e2185562aca70fc3252795386e23d867e9c2b1a9c5c943a985460ea245ec8bd12bd384618e928e90230c8c35c45098a122042707c1e70b95382636b83849c0b0eb49344ccd82c206923f0c68b0fc123f647e8ccc9c0711bc20784eb075a122c215850f0f9d37fe1d680b69bfb37f430585fd15dd37f666985ff15a937be23792149a3b007401883ca999b3334294851f1995333666685231a3922f632f88bc9b9315fc6e44cfb8d7e33ea6f6cded0bfa17fc56c4ded99e6182c585425d84ba17e42ff8af09bd70a8c6d04d519a5e13c464c4d19854609525c8cb9109d62d62688c29f06e5326e5b884ef16a51eee05d84688267169c099474799361d1c3dd8d188f3b149c3ce4c9b9a22326c6a84d119a2234b42748c8e9937138c2778c9a906b147c41a4d51996613846a84d199a32139464b4de58d1a1a245cc483586aa150441a4827810a209a6ecc1ab01ba055a6ebc68d0d162d0a6e1c6c10d7e35ca62bc6c10d7e315a6dcc40f160536de294851f16c109fe13f82409b5f042c96681d89ae30fc43ec92149917322c2fe85ff15c9322e58f860b1a112c8e64585ff0bf22c8a605c16125012c0e2a08835240d2b8660585fd0bfe17e45704b01960235c42ff8b02960317e43028b009947328c2ff85f91641365e2e986b8952f17fc2fc8a969b1317e42ff8b0c9afb492c2e54d6d9706148c5b14d0582c2146a67dc6c11ae93396360890c87470e8c2cf4ca39b2e181458e4c8b9b32181458f4c2b8a4e147c68f4c0b981634143058b1a982314ac29489ea9817180c3028ade95d32ba4302860116212fce3468b9a95d336243048b1a946b012c0504a1f8a52147c67449e38a56147c50641998a5606624dec541170126de14086588b0f1a742c3867e92cb19e4337896492d725ac616852318a525ae28f8529185525a6278895b0b1d259e4de851f137d259610d85ce92bf1a0451a495d874e24ba4add2230d452566306857f0ba2167a4abc69b0cfd25362fd85ff130125264a485290a56279a4a5c94b185a14c44df494b8a5214ac4db494999e214c45094947928e33dc2988a1a928f14a429589ee927b0a7c91749359a4a148c66c49338bfa17ec667493195d2147c575492f8bf637bc480492d8c120fca3ffc3b1120207de0fb87fe923b14bc48e49238a42149c6b049218c0e0ecc45e491d8a42149c504491b8a4214b467749138d1228d2486c46f1179241e1d9866491ff0d041fa48fd8a4214b42938ce491f314842938d6291eb116470648f389da2e32467c5271335232634e8312817313fc05c48bd8d0a386a45cc69f02761352459c5d50d6922a627184ed1a9522062fd8880913b039c1614885910a18243038ade910b) (q (ReplayFast.packedGroup 6 0x1a9c93a920890a7214c47888ed11c222fc11a80890106021c04280911f8e3e842078169119936c63728db082fb05f47bf4ef98a720f0477c4dfb89f2048c6fd455d881e17f42ae85169fdb185c9154feb8ce219ec2e24df38c0a37ca37ec083010e1bf2061c0c501860d8a6d5c6991b553f960ff802486bb0314061807906b93f8e0c381d89fbf030c2ac4fd989320f3a725c6130b3d358635f85fd0a620fca4d5c68b143126966b089ab0a4e26926b0c52b0a5e2f6a4dccc3d0a5626e250cc95b0bcd27f64fe85271431314e295852713ed259e4b3852b0a4a314a50fca1f1c9635824f1c9e3142e14946b04fcf8d7e17e44af4fcd868a14ac1f94fcba81a18527e4c86900f13f1607581bf0259101e2038f289f8710e407084649f7f4d941bd4fbb81c2110439248a38bf6228a524c68d14913ee60e981569e873d0c20186589b5b0c746d64fb781ee1aba7dac3491f671b0c19d922e9f6312ec1774ee3867a3b8a3bbc6650eb10c0633f85cf03e20c0200ec01d0eed0c061468301043d3ebe361895e9f5b0d041b94fab83fe0b127d4c53907821272753cea70065205640a85929f4f0ffc3d980b69f4b016406c826b01613e8e23a869f250d3e7e345854124dd3e7628084a49b5f03ac0d88dae81bb010c06e4f9b809a367a7cbc71d09de256a7bdc47308cd3de67cb8f791ef53e6629d84a29f2f064c7bd4f958516091a348c69104163c52383d20906921c1a7c9c53909493e46342852f07e53e3e8a391ef0b4e47f27c2d24b003e48fa7bfcf971ffe061c8054f7b9f6206147d14f79831a426a6f8cdf10c813dce16f83849ee30a443184f6780560f327b1c03701253d86077812c821f1bb40874f598d42178a7abc5010ae93d562e6820e9ea712b42794f51871a11341f14f4f806e01c27a6c6050c022b2a7a4c68d0d162d3a7a3c0bf08c9285600d8a149e8b0b3c19a4a15805e0f324b7c99b12de082c50a431985a20c6402882e08ac7115c2b142f780b6017417b4f43851e08927a0c13b02b9301e2a08c068e071c0c3b644fb8dc213ea773cea3006604441704dab863a36aa3f1c31b05a23b9c32b45478a8e05c497787e29e7b0d1c102830e9e770c649474f39867e0fca79bc57b0a16163a79ac2bd0dce0e0a438c6810a620d0c4384f3380aa290a32bc31b0cad3cbe28990a49e5b169c8d84f2b807203b40c280d702e23bbc038472188a61c82794c44d071a0f82793c0ed035e05c23fac3fd084a1fd2792c55f036a1caa791c0fd0d5d3c86072856d08c51ece3e587b284334b0410c4f1fa33e169c8ca4f1d8a52158a078c0f101d6123278dc46d09693c669c280709be337c43524f178966449278ac2cf06920bca789c6110dce0af432c44fb8d2e13ea41cc09f10711bce06986f29e1f1a6490946fb80b61bea393c1af0e4d368e3748da28013016c0044f0d836204524a9c07d12a524b6341892c9c331a0c70c4f0b8a460fb2784c585249513ee27d86b29e0f0aac9174e058a5a3812782c1231df93c0e02983ca9dfb14040974a4994921a922b2c1d50a56159277dc0cb0c613be6041808908953bde38f8f889deb04f41894ea79d2e3a9a779c34906e522e609d88b90cfa2e7206ec0dd01493bc62c083bf0b3d001606a800499cb14846724eefa5de1c2a776c1cd06c52dde34e85ca96a72d4c5bb400b83fe002a775c41d00253b3e7678c769dd338340094e1b8d3e386a759c2011d653b9e0f38ba69dcb0b446e54ee3846a0952738ce7109c613bc60c4ed5a47e055a766c23f1daa084275ec3dd1abd3aa628f8b029ccf0efc23b84a2948b29145f7852317912f3e30585ff179d291628f8529178d1ed630585ff1865008634d87b4801700840058736948702247664737823606aa161ca430a5a291203ac5270ad1009605d80c50585008629b853b1aa214f429b853b0a3a3aa4100853d0a6e14ec36a800b0c1a00844ac85d10afe499c1e5839708c600ac01280c1017e3af41b080750346141c16f91ba8043399c35488230f961a0467d853d0a7614740108c8b0e6e0cec4384ee1817e118a76fc0550b3d3b7606592d89db70d0419d8ab09bbb1e4c6ee4ed981ce118a76bc4b10fc93b569329297049a08f2122c1e90489399e373800b1ccd3b4e06084629ccf387c08d832505aa068c95c83809a8f351c7338d5a9da345147c2822923153b361ca80329d5335047548d86822b03ac096400b822a07fc02686e70c1a002c36e877b8cee387a005c6e7010614f400580a5018202fc06f8e4d0ef60e0a763c20b14bd3aa66cd8cc91a1a380c6bc4e9d8512091a39bcbe317ee2f0439b8bd4822b020c75481151d0714ec09284a308ee39fe23c8c9b907e48b25a9cc9b09e22d4a714c8b71d4e38a2688c3411a211d5e7b5916f0452448a08ac1ff022a08043ab4e578396055a489c0bf0ab11d5e22c8d9e8caf04ec5d38b9d02ef0a341104175852218d2099c22902e904560ff8ecd0a7a013467d8e831d522564041860d107e354447c8913245a3a8c763859f0cf219cc33686dd0cae191c1978439022a0b840748d5102ee0d7c1a9930305fa0b8c5c8914923fe47cc90091fb026642520bbcd511cae058407e81770aaa136c73f85070eae3a7414f918c9d8f020c0268e83107e3a8c916811505c23b3429e84391d8e1e52755ceab16493b3e6098349173d) (ReplayFast.packedGroup 6 0xd244cf49b9937214bc29389be97872f0c2768bc89fc718042fc8d8c83eb19c433b867d03e903fe07f9002820304040bf4b818d1a2e027d2c693173d288e2a08a22824313e49254113822604840194fa3835e3f8a483c607120d062629d81889e5706bc7954f4f836204c2771c5ff1dc53c9e03f8fa4800b06e40024955889a2552383c0e70e0d0c9e37183269b6b1ba46da47e581ce1f921ddc53907753b369768ecc9c5b03447a74e0389f23e8a390c4a90e4107a60c28f2680af07a402b47e18d0a1f823ffc5fb0ffd0be602d82f8910b149c4424199868606626d1c5011b450ea63038e2c842718141d4405d80ba084a58dc55b1635161e2908e0285af0b5c2c3505587260e7425144af895e04523cbc0510f2d3f8e0698fe29ec306dc7b040df84be037a7b1c24d1ec5414e0e28dd285170a2c121438f8cde0e3a315c1c10c55413e336867b0ce638ba3bbc529076613b43bb504d824640823c3c3710f0d04ae0ea812a903f184440f504b8a064a2a824c69307ba15e410585aca08f0fc49ba8f448edf1a543de876f208b0a3c21d50438d1613b4293926ea083180c31d47cd8d0a1f3280ccf0f027d36f63748dbd166d4056280927c920f14b44834dff89de37fa193c695064d1bfe16786fe9e0f0d0c7834fd989fa134a79cc3a712b13a1e10591409cdf1b9c80a4d198c0a3462723cd951b3a186c6cd4e3986363b9c714c11f251d38561a280910a62487c12b4de98d061a146484db980a63f620f8c31106260a340f84d858dbe206a6b8d10f0662446a6aec6ad0db933de0b48f4499c703740aa4b0385a238a2572cb13174d293e1a38f449343046c0af49698d860b3c3bf48a596264a3a42dc323103713fc70e47f189ce38e23e1d0190b8d1cde6648cb509ce32921a9c3530e6d1efe0d881d886a714dc1a947a78bf639ba2f5c5eb12ea0cec4b945eb86820cf44d0451b868a0d0c55d406780ce293a287c68510b5125e02987aa886f1b0c79c442d86923092215c44f1bd109b602c822904da4ab21f7c0fb103506f61688ee51c8d065630385fd1b19064602580a2831306240c8850309f2357a0c8c1890a7206442818d0c832306440c485330a3a13740ca85031b7235e20cac5031b0d06460c485031b3506260c48d750a66361428e84dd09f23e7c6ae41899606062429985391d0e33ec0c8851d19de137427c8f9f19c5064628e84dd0bfa103c27c8d490d16257c19f8bf6831314cc5818189196a2c0c0c484dd195e13e421b8ca4831333ec29c8189032217ec64581ff19fd0646299853919ee125c28e84dd032233fc2bd896909ba1a345b58ec906863cec61c41918a7233bc340851d03220fd44af85eb0cbe146c0b48bd4832314e41a281ff15c906263408cfb092e147426e85fd032206240ca8d6b037a0fb441284f90eda35220dec34503fe2c120c8c5fd032106562fe88a4832314cc28e8191085610b41d780911afe07fc58741918d021f0c287882507de0d0c6318f3b1c29062667d851d09ba17f43408189085a064432f86a312be20ac0ca87de832317f40c881bd030e35c20c8c195032215a43d39214831317f434087c30f7e143c41287d90fe20fbc35185690312197c90a4b03945214cc29c89ef1422103c50d851d09ba2c0c27c8a06914b0ebc2bd88a511592a0e1a08257054a0a7c5414de389da257a0b8c03f01a6061c6f18170914f1844453503f805a006c101503d8d860cfc4af503b8c1e1b9490c50398766003259dc3c3018d2506330922484370b4418d8b3a82b7358c023c9430d1235bc3468b8b0d1635244a08687027613f45d3821b008e11ec1f584d6808f0c6c81b8051008e056a81bc033022222c25d3c2d106362e9a81ad19d22b20cc485f502f85a215fc714502d8a5e27422a9c1c70aa540ae337867d0621405615e837e9ef7184430b84649447148c2fe840f14463dea032c065202940a60738468a04b11d47d4502189f22e1a43fc3450c1621fa80ec4e32039407e1d385929cf339e41c2501d88da0ecc296848a9a5b0d0449649fd93fa14bc2958d2ca0371b6436b844b0143038405050198cf619b418740df81be013405293590a7a4fc452682c6a01f036c8075017838a068a80ac1e71b99403627384ed18750b6e16d8dcc926f119480684690c2e24da809c59b0791107e20f8a7e83e307c4110500f84e24d1a206c28f081901861c98060a01b119429a84689bab11446ea500b836a3802804c4a72495170e2de85c30cfd259616b89650b0d0f8e22a85a707c5401e06b80708e0f1924234424786761c1a0fac1f5048d1cf6219926087cf1cf43d883e6a00b07341035003839204fa20bc38b082d084e2288212a00306cc13786ce9fff20649254dcd873237327bcc25f0e95229e30788a698d731742768c3e981313b458348f79ef223da5cccc6b18120d245cc4ffd972e319c1a48c049ff712fc25c867e9ff32b1c7fbca9906922ac27facc4718c613b463b4ff3899e19fa7f8c1b1095a04c237dc0eb0df538960688e249bab09dc6ea412b868614ac0954fef80220f827e3c10102f13e865bc8be30692311a5f6cbed17020d2462849a3984a0d0c19d89a29eff1a6494d497786820d0c4bb4ef98a0a13fc2a84cd18a5e14c4668485390a6223a4a7c4ed0c4d23b630385fd129d238623684e3091923363098ef8917f))) (q (ReplayFast.packedGroup 6 0x416263ec5250a6231f2834c52313954166091928e820b041459d8032a0ab26442928b5093a7274c298852b18fd274e4e985291395128e251905388f211dc0fe81f90065321617081fd03f219f41dd8ee6976f2edc6428c80a06f14ec0d5502f8a76127c2528477079a013c0d548b5824a4274097805511693e7e28f8f9e9e933d243514247846a091a5dcc5bb065d2a765dc8ba106822a72816ccbb183a29245aa4feb8cf219f48344f998a76405408e85010aea03240d249cf93b6138c4e7483f907e425a753c83f1d4d386e41f8e1a9dcb20fc7724f37907e4202001c83f0005380e41f8e028f2f20fc3cb4113907e044a799c83f20a538e641f8e389b7b20fc6de4f19907e40ba789c83f206d0fbe41f83ee80c720fc0314e49907e39220dec83f0379373641f8dcc85b720fc16d4f0b907e3cca75cc83f1d713b9e41f8ee6948720fc5214eb3907e3aca581c83f16053a8e41f8ea288b720fc22d4e97907e3a5a726c83f1c993ade41f8eb69ba720fc6e942b9907e0ae249cc83f1271060641f81808f8320fc3e04ee3907e49c226cc83f09b139be41f9230819b20fc0664033907e00ca72ac83f241d353e41f8d4e990b181c3008c84936b25dc4da834515652b3e3048601159d38de290852d18f938ae14f8ee29b47181c2fd8c829a0b09dc367458b846a34621ebc68b08da257c35188230f9625a42c5890483ef1b341d987590cba197c0fb83d699c7046c6e04c0385a23ffa006c52d07661ddc32e865f03ee00323acc9070eb12fc604f8839035210146824beb8c1217ec5664be78a4240b25e3cb37194e30745658b550a420d246f946258c4a384a5e2c9690b1602da437c6011e6d1c5e11a8716866b148441843338d1a41ea118c33b104620b43c68669066a0ccc1b9816904620a5443789d48c4b1894400447f805a11fa5dcc33d06762aca5dbc6030c0e32e259bc6bf19852cbe64b8e55197516a62be85a8949b0c9459b40e38c26038a511c6e90709256e23689688c1f183c52648c18122095a45dc6e5011d21663608f0a8fbf20ac0ea87de8f3b13b442c879c8eef181c3bb470389c61c0c090c52f024120ce19d9058869f0d241ba43399e320762195c12506723e6215bd077231212b48c741898bf638da0b7c5f92135048627189048007000c090927b05aa19f48508123064a05bc25180550066399c419416f83120a22001c121051213e493d867106560b548508123064a07f40ff803302de415415b8e6f0bc6000a15bc6d9064a4a3c07f8385006b0b9c0aa4003864a048c93d82d5024242840fe803302de415429d817f00060d3c01a416f864a49ec33e86710656048409181ff02de0adc78982d5214207f401983bb1dfa118215bc32502420adc45d80bf1c9a18c245dc123064a4a3c93d867106560a240ff816f09f24c6c45d80ff02a922ee4348e6f0c590ade19282b705220df2434c67b0ce219dc33e85cb1c563faa0b7c6530bc50486144927b0ce20cac33d86770cfa048c192928f0056031403c812102de176c0ff88690a23178c2e54289824649ec33e849f064a0a22250c05510650a2636c8288869f505c81a4289870a0b9c0af41f5851207d2001c123064a4a3c1a780031b46140445d4003a4f619f4091800309461b6436d80c7064a19ec250859f08c219541c244a1a4f619f409180030946147425084f909ba031c5ff867106560c94947851118062efc5e98beb17ea0ebc5118c0c8a2314444608bf11f3e2f9a460c8c1165e2f14346895a91831a2c7cf895b178d14465db8f9f1771000e192812321424a3c93d867d05aa0d3c02a851100060eec32984608a23048c02a8325251e0d3c93d82d52142144467180038066000c4604ce382460e9c93d8671065619f41dd83bf1796338c5548c03135a1a0439790a38d822fc2460c8c10065144685080550a21338e0918325251e14ec93f81a50356371c671495b875e181c4ad8592a1430b4c93d504b8af2111a31ec699209516ae2d585090c79187630e863aa13b14ec252509b8c3618ea84cd1d923a617c48ae50979cf6124c3cb4ae795ce2bd42718aea800b061c00250938e8e46ea312c6251dc5423e97f8012a11b42348c48277229d4236135827122c931d614f8c74a1170a7c1558b20a1131a0c3428d3297031a2c5c050878a661292753d20f0945386e70d8ea6a10b1a7483f50818226128283fc2d128f941f60a088b08fe31a2c3f84ee581120e8471c4a81a836099a536c53703490e861d08ee494af277c4f689e104121f8251cc4e309da29b21f3c32506f904c622a83e7026116465408a39054a295a223c50b0b2109ce223872484770784139823a9ddf07a4777906aa0f71a049f44fc7838a3f1a83cc0bf08d12f265e489b2a0e71504652506fa3d2457c2f891e29e5b4704796912690d721ac297852d13d9202606580bf0392202476e41a3a56a068a836d28f06bd41ae01c80d700dd2c5603f826b268d1ece3d98cfd0c162c523d9c6090c0e2b8a1ffc4e124d21ecc1ff48ad8af222b2834cfff0b9d40863418601086d228e34188a29c0711d481084f91c06044c1c9849c9ecf00647b3506793fe13bc4ee505fa0be1d42831d02b051a0e3a82fd3171ec12f265e489c88f4703443d148678a56219a82ecd9d150a0aac63b505b81a6025a82cc3491e89415e2958d2e9793) (q (ReplayFast.packedGroup 6 0x349a5b3c1d527f92c6630585fd16312b766808b6715ba30c463e8bcc98d331a42ff8abe990714cc8264beb8a7604947338e7f093d2b265f58ac90bfa2b325f5c5ff0c16320a565cbeb159617fc65b4cbb81c221ca5b0c5310a4a2d8265cca0b0a46279a655c52519cd2b6e56d8529160d329e5fc852917952ebe5d7833b06822ab25d7cac3067a2eba648cefb06cd22f66c18c61171e2c3463e8bfc8cc722f4331848a919f14bc4674c8d89d213bc6894c8186760d045544b1798ce363458b8c0518fb08d445f4c1d987e13bc60e4b1b82a20e0257fc6c30d7e2aaa498cb1b1262148457f4c79877a392a45bc4750afe22da09dc13b1fb1302e72a849c97e31afc6cc4bc79caa2f1a5f7c52d19d52f9e1408a3981ce0b1a483ca39120d2f1e0898efc978b117c3fd49b789da138c66e422184423a544db4bbd97ae139c5ed4bbba01a312c2718c3c976f37b42768dfc96ef21cc1334b598006141a5abc5411b012d560fd8e3896530c4c40b8310962713e4812445d88ba033239bcecd0e6e21da567cee10aa92af61a08343130127a629689e88f872af419e8baa8bd717ac3e18a9b867e0d1454d4a8b8062007c1014a658a62333a531c6c32145293e018824093e705640ae80452469276629189f293a302fc2ab49cd90ee3b32496ce4f1a4d241e53184e714c923ee1a08aa690df2c4c17048478a7211dc72a811307861292332c6651b4632da024c04902ad20e62e48f090b8d20c664e84e319211f0e1a185ea8eff14842938bee8e6f4bec05646ff9ac221644f946659b4617f464044498db61b6432c43b58cf2131c5bb43ab839a03321bbc60b1c290dae34e8283050a1f0a19ccc530a5e284a19ac3431f210cb623d8e4885f331f483489d085e732f46638c8d105221bc66141e38766164a078ccc916b603c417c8fc903c62f0400189dd197a1a343408c990a5e0bcc6a886a3207a208c3e58caf08de2f12179cc9913ba32f422c83c919120ecc1798a4d064a39340e290b885f3078c078842d16b6268c3408b37197a2774612832d196a0be4433432d93ba1a3459b84591912181c298907a85f317ec66142f382d232ba0f1c2f3000603c417981e316b61a3459b8bc1197a32646a88cb50a4e1a8c41182f915a63cd415e86e7001a32247f6809f25d90be619e892c83c70bcc07881e30dce3e620f1c2f316b61a345e08cbd19320b3c0f18681166e330c2bd86a310461dfc2378cae85e710b40788b5b05f22f0461282f3065a49fc39b432d867614ec35388230f1a302c7a242f996b62f0465e8c99184a0cec59b8cc30bf60ccc2908cae85e71b947cc40f1999203c40018b5b05f22f04179842d066a137419c832d1046323219cc42d06be03c44ea902d0246178c7a44335885a2d6c34682f917820bcc35188230f1a3d1419c832d8f1a3d1466389dd184a40840c58a4885f303c40018b5b01e20bcc5e081250a7610b417c84dd093e427481790370cea112485386eb24550be6346853b0d46208c3c68ccd1e890bce0788bc10676000c61241e389ba078a118c6a310461fe47098cc281e3332417980f104620be45e089911bd22cdc65e8b5b198e32bc6a889dd0c0205a41f89375149e293217ccb5b0d1a37a41968cbc85e703c45e0833f13b903c666480f104620be419282f2865b2cdc6638c99195e1a8c300852127cd0be617c868d0d460cb464c8de9166e331c19a8cae865b208c3ed87cb166e3244653852108de0a1c05b8ec9176e041c1d38377159d0be66f48b3716ae2d5463c883085e7137408d815f02b20b9c95a8e7883ef388c6de8db481e333241188c8d104632f407881f70fb61b343658bc1067a0cb464c8caf15a624a43328907080a0e9c41c8c8881e308c407881f789ba35440f1c325023638da078cc8d197a208c0fb8bc1195e32646f48c8d104620843468783059e0bcc0f982f9067a1f2c36686cb03062cdc332890701e211bc14383a7076a0eac0f181070dfe23ec1b546ff90461f6c56983778a7a2fc20fbc7db0f961b343658b4d16522d440fb8665067a11bc143853d074e2a2c0838bf08673211c6534231867210b44d183771322268c2168de9166e32344118bb70f1a0fcc11886010dfe2ef46558cf713b126465f390a913991bfe5ab8b29132241548104231885a37a46488cb9183a2eec5aa8ca7178e0b3c11843779bd22cdc64b8cbb198a2d645df8cad13b62f9c30086fe86730ce426e811b214e354219cc42d06be178c19c84a723aa46740a5815302a243e48418f752066035c1bb4e378a6e069495a8158991b1a943468b5a98f32d342908b50976f20944118de9166e2edc1f98e37191a216463c41f7969a2d5c0fb8b4a867310b41af85e306723b0c4e78cc9233a13744d1842d06be39c45c086a5105a19a41ba82df1e9340cc0c981851fb6432c0e9883b02ad3b0e2f18339134610b41af8ec31bd227748ea90a90a0e3d245db8acf0ae714d42b99244867310b41af833923aa1d1c7a6c11b214d0ce608d8338959f2b3c7a68cb8939f273c4e650a98a5e14946464f49966e0fcc4118f49199110b684d842d1679429e29b8879034a074c850d2b502ad0ce60c1835f0a0e156c29b8879034a074c95a8b5b085a3dd4819908321f2035c01c81b1067110b684d842d1741426e5e0834916b5425e40c8728a103285475350778636) (ReplayFast.packedGroup 6 0x2fa22a2c6bf07e6358443142bf857e1afc34686a10ad20bdc2a2811b001618746e08ac320f6148462d43bd877a3a8a30fcc791935187634682bf05ee1a8400585690a8a1afc7078c390a5a41ea024c5370a0242746ec80488b0f27e461f456985ee07fc6624545988e150e29b811d0a02069484e8dc7078e376476a42f78d1a1a94411818918cd0afe63188d90d1a15a45dd86bf0d420afc17b85271a9e3f3c2a185450016313a2a2c6a108da25ac0058ac28a871a3435f8d4f0d421baa17bcbbb0d1a1a8c41487010d42002c62285f90c82389c0ff8ab6857f2364346856917761a8c41585f310421e0c414870103061a8436585450a86002c2b1809f057e199c23682f711d6313c30e88e28ac71b2c351882b0be620a438081830d7e22f430e863b0c8228bc03a861f01b60a8c445888d1481150e346856917761a8c4148701105617cc46c85450d9a1b2c2a18c191852161c62445438d4620ac2f988290e02208c3e581830d42410c2a1800b0ac6381446f88dd186a238e31d86410c3e01d406d8a408a8b1b3436581830d4230ec47288e3182e002c2a28c449843333c55d49f9984e39ac60b496b813e0afa46cc5691776235a2b4cc1b0ad2235c38286bf0d1a1a84375896b12bd1bae0058e0e8ad3318c29d86a111ae002c37585690782184c4fc881c91af344463347058782360a2b4c68d0d4620ac2f988290e02208c37a86cd0d96060c2b188d711be30a446e8c350a8b1874382863b0c8215a42a28e3691af14ec08e81ab011610c41d38d828ac7235c46c8c21182a3a448208f1d0c8206d42b18e378c3e4b82688c68d13512fbe4518b9694f723347d483c117de3e4a42ec85d193529962fe8332946f299457745f5946e3ab468885f506e528de51b8a7b14960a947794a659a220d245ef4a5594ca34c2250c32b09412906293807524de06d496f4a2f94aa29445178a41067a353a45ecc45175e22f2195c32b101e0efc7594e318afa082c1ee85ac9c47184436e835f1ffa3a925eec6bf12662f7419d83329c2b08a48b444a1824a128419547f58fea20ca561c5ff0bf22b0a55ac5ff0bfa2ad258ccb19161d22f635f8ac3117a17fc6a74e0f8bf217f461a4ba5974a08d455b4de98f8641ea6f1c33b06822a7a5d1cab5067a2e8a6dec3f91edd198e305852d075a198a669ccd310b2347a174c46d0d1a0ba25e6c6bf179a0fcc546c5ff0bfa2a32551cdf51d920cec5514d138a520cca5bfc343068225ea405cd1316fd0ba62be880b07ba16b4174820c931b0d0c19d898c98970d0c1a0897093772ae44dd8c4b17d317fc7e64af995f223a45f44bcf979e2aaa3fac1850eb50dae06887f4822719f4089428185020daa006c4ed001936d63458fa4928303447b1465b8cb625026d1c4e71f3d360e4078e8297d7203c5f54c798b0231e2181c681211103fe18180fe877711dc1dd42bf8a4e0afa6c0c05925591e1e366878684db0364136487f8a6221fa6a7c5271bc51fd601f87f48a8f06ec2a3476f8ba61dba4a0c6c5128134de06d90008abb148c2ae49ab89d226aa32bc2d10cad22162fd88848b531a3c2d44d2b9a560d1419e89ae9a572aac19f8984937f317455b833d1749263e4c783451511146e28d89be9a272ae41a289ba975b343c560833d1759343e1a0833b155527166878ac1068a2712687c34106862612680cbdf0676310a67bc66f1fd533461a1833b135d332e8f391f507f23e2a618c69b0cf630c47514cb99f2a17225f0c1fd1c612bc64af833316f9120e6958af087b71a042bd892f09060f6a5c7cb8f0a4e2dd2578c8bd0a4e31145ba8d3715e231f45f04bd997b232942718c9898630fac2e74c2b944214946b54c119a5214ac4fd4bd989d213bc68d4b6f93e214946874b3b967614bc290899896772dbc2928994924726742928b8485a72dcc2938b8c82270b4c0898b3b1d451dfe4988bd9124608d43bf4bd9982208d45ec851f17b530466158d2896ff30ec7c889ba93671e345f18f91136528365bf8a0d0a4627aa5bfc5250a6233a2457cc11186214c467946f9970241ea2c6c68107da41ec37c865d0d161a342c68b7e909f213c29588ae98bb0d045794bab823a14ec0d249ad997226b41a18baa93cf30bc1a189e69427284c1a18c5c99730cec19f89c0995726b42958bf8936f14b44db4be39a762f8c62388e915e52fbe08b847719350b362908bee84bf097c1664c8182ba2afc8014b7195e223a45f04a57997214c465546c784122dc436349e98a4a332a4e1c9c319a227a24ecc9d913f614b44f549d98a5e14c466946c78d8e1b3410489d914ad2e565c6852b13392afe0af80f502b929963038cd293f319d436e47c399021f0a496cb9513f122a6454892c88cf11bc23349f994ca27da4e1ccd113f1260e55f89830682270a55fc343068a2afa58cc8e917fd2b7658c8adc99d72c5c5cb4cd99f8e07146d482e0999f0cf45d44bd59f4214b45b58c3906922f5226dc8090702073426d4cc59d762b1a593cb9309da2de2543cb2706820cec5434b27964e0cf45444cb7996e27fc29689ee996f14bc5b8c53119b1233e4678b710a5626525cac52f0a5a279a315c4570c552a565ca8a930bf62a525cac5ff0c122e52629ce0f1a9d30c66088a1695db38ec57685ff1a612f365e68b5d0a6226525e6c52f0a5a264a19ccc530672)))) (q (q (ReplayFast.packedGroup 6 0x17fc5f1825515620b3457e43c19bfa2dfc83d42e99f2e0bca166c7f511c108b60ff82a902fa1a3411682cd0a5e26a451042cd8d1a26a469a422d855208b416683c105d20f7e2fd85f91b210ba634686a510461afc17443c18a6a1b9481d88931ffa0d7c7118ebf02a6077a166c2a9059a0482174d07b031226b2166c68d0d4a208c3c686bf112626b419985fd10be0ba4673816910650b0e2fd8cfe855308b40be81210a6e046c43c81a502c2371c1548dc108b20b0c30981d302ae0f04166840506be004c20043c1845a046c154887908b23704045868d02421a9441186f10d920f042908a8316090f0636482a9045a046c22c8dc110f2022c0be868d02421a9441186f115062bca166c68d0d4a208c3ed86bf059a24a45808df516090b36346825d18ba41ea161c11b055237046888b168553048434686a510461e34116811b0a6e06940b0883302fa20b433486bf0d420aa400581ff15c20f0436682c3059a0aac5ea837287831a3435288230f962a8c83d89bf1bc6381454e42e98bf617f45e542a9845a046c29b81a502c205f434686a510461f6c4d48cff1ad637bc69a42558bfe25cc4be846d0bd108b6090817d04aa08b448e848303fe1a3435288230d022bcc4ff85691a5d08b6090817d0782095424181ff0d1a1afc2f5907b1f9e17fc57982a9045a261c3ef8d8885531a34352882b0be625f43138af4845b1a3435f907b0bfe162421186a510421f4c414854d0ec6208c3e58905074e25644c587df14662c242be820b05d2480c2d6822d05520f7c49347df8d1a1f7c3524853831625ea2f4c68d0d0217a2241c68d090626a419c477f868627fa241c68d135235fc34686a5105617cc3138a2084ab0f040be868d02421a9441186f10d42338c42988650016120c36486cd12621dfc152825490cb214c090817d0782338c34686a510461e3435f86a10d023b6c83d8fcf0bfe002c12e8aad10ca2be2429c3c119c6344467543c182fa048435f83c110a622d445fc8fd066522d634686a510461a042ff85fd1bfa2b5c54f886588da17a645f85e912d1214e1e08edb02410f060ff83c0857f220435f868d1a220afc6f443c1929205f434681210d4a208c3c686bf0d02046c1e08d1110a620cc45f8161034a14741998bdd0bfa17a44ad8cde90a71afc6538a6517950f06090833b0d1a26a4602435d8d961e1a0bec1210d1a048c0be85010a6612941d3892f06ba214c091835d0a66140425283c10d1a0e9c4978efd0cea1afc81d8ae900922af4615907a809314cc0918e690091214e09185330a0212941e183c11dfa11dc90e925b03f22f1c0428087118e030c749435d8d1a048c2998501094a0e9c4978efd08f211dc35f874103fe14cc2528c9b0b360214043835d1d2623523a0c1231dfa19f433a866f0a661404252873314ae2f844408abd20f51cce28088b4885f0374736417d824605f421788cd0dd51bf61a493d6885f048434686a502fa10bc33381ff105617cc35f894720f617fc2fe863b9bda189c4bc442f824607fc34686a510521c0441186f50f1a1afc350832b1b062fac29d8a47074e0f04005816103562b84419808b148a214c2178df5081e2a92248c4910bfe25345838aa903aa1d6a0bec12111be259c688817d1ca2048446f89670c7634440be84918d7e0ccc65586bf0d0231f41a48b0710ce26020bec1230a720eec68884911f26127c1e1847903f200cc042808302fa2192248c63b1a221a34352882b0be61afc4ba85f909221d043998d570aca15046b4449182460eec29c882d0cd2208c3c68ffd06e60a5437e84a302263214248814b03f204144c1c161106630124bacc2b0665259e46f8949824218ec475c68d0d7e34444a4907b0bfa33fa31dc3430c76288246fc68d1352237c67588e38246370246fc68d024226a447188df0d7e220415f833291bf237c09048e583fa395246fc68d0d4a208c3c688df106605845d548e38d1a048435288230ff21a8419d80f111be1f0c7358de291bf14ec40781230d1a128c1d3892f180923765da84e917ad236635089f109d2273a45ec6bf196e0cca447c68d0d4a209441186bf0d0217f46b08859066614a4504488d911a13c42748cdc911b31ec2738c7e9117345c2748c9490c717f443842cd859a33542918d2090a72f449058a9e90633234418480b85e613a450185251a851e1e3c38df08e0714040978a570cea40ea17bc2f71a9613c464e42f789d232f215fcca718fa2b6a090c68d057e1c0c17b812110161afc352882303fe2b0c4e48c4715363e42405c5010a66048c0ff812f1cce129423c83c110a6326a090c68d10c60bdc73886a310460afc4058959074e311c62887cb02422722405c68d1ce21a8c41186bf139207fc4458ab90bfe202a445c68d0d4620843e988290a9a1afc445852f111a257c4da82e9130522362ff8c6905d22aca431c2f70c1a1c0c2808545824604bc33a8db0831f1f6c2978c2f0a8a063c6f7470398360afc35f868d0d021a8c4118829104215343e982f710c626e444689bb0bd641ec2ff8ac312ea2adc559870305d20e9c4ac8c68911b07fc17b488b982e31047188a5090c7048c4b388630d7e199c578486383fe17fc55a888f0dd70f041dd8e7f018d199e0ff85ea8c3b259c60d86670d7e18745784667935a18ee365879a8c3b17ec63345698d7e) (q (ReplayFast.packedGroup 6 0x1e3429e809f0f12046c4c181a884af04bc0908dfb054a095c1618ac30bd61afc346907b188e14bc4e442c38d1a04840978dfb054a095c22c89b90bd61afc83d85ff158d095e090811b04ae0afe27e90a684af0a94350812f04ae002c56181211bf61afc3468a2f0d4a208c37882bf0586353c55d8ba90b163182161c121025e37ec15286a104ae002c35f868d158628bc35288230de20afc150856304a50afe55b8c45137e2e9468c42a583fe095e090812f04ae1164633868d1bf60ba46234257824204bc633868d0d4237ec7fa89a882fb11bc4b540dd89fa14dc08d8879034a0374850412f825e0484641817d04ae17ac48d86bf19160cca12bc11b1f3621e20bec1ff02f908b62fe86fe831f384c69a417d82fa048409784fd0d7e3d340c78209045a0ccc12b82c2845b082434686a510461fe41a1833b045a279c38e89ca845b1f6c3e587f905d6275450584ef05e5063e090812f09fa3d34641817d0d7e24cc0c7891b0665063e1a1889313ed05f60ff822d031e1a343ee87f90b0e05f47cb82eb182905f63fc85870d02270460e817d18a908b6090812f03e713f47a6418f825e320c090412f82421afc0f9812f031e08b41528bb710ea0cca152c2a509e237b4199851d20990a96826851d15920cca116c22d06860d044bf84f112ed08b628d84f11369063e09781f302421a3493f82a1031e1a94411878d045a0afc12b82a515b10afe57588e917b508b634686a510461e34276822d15aa0a964748bc2831f04bc0f9812124fe0a84346818e854326fc276825398420cec47d412f83e6048435f812f04a60a8443a83330bf617f415281ff19e10a9627681ff12650a8626e812303fe41345c4851d111e0e9c4518cfe84a704bc0f981210d1a094c1a186a510461fe415082a513ea279417581ff14250a961a184ed112607fc4fb42a189ba048c0ff8b89074e24bc4d642538d1a094c26e812317120e9c0ff892f18cd04be09081f324fe0a840ff868d0d4a208c3fc82a5057e04bc12b8cf0857f384c69342a589da0f02150c1ff05420cec34686a510461fe409082a5057e0bdc7098cf085ef0bac5fc42bfa4fe1e2469342a583e613b4346812124fe1e2469a42a183e6048493f825383fe224c635422d8d7e17f4689418f8d7e1a940c7882309da3a2411641f382421afc3468253054a07cc2f582a110ea322c4af42a18d4e20ac2f986bf0d1a413428e888f12be17fc31d41f3854a094c09086bf24fe0afc15088bf04a60a94090927f057e0a8417b86a710421e0c25385ff1bda37f45708a9f14620b3c34881f315ba3ce43ce42f78d7e17f412b83330a522bac63e8bda85431a34350833b06822a9c1ae800b175d07ce35388230f1a17fc6fe8a9f069220cc3ad85e903e611bc15042a583fe0a9447582a504a60d0c6888a20854b07fc090927f054a0bdc34689a919fd0f0635f8933117d0bde35f868d0bfa095c19985291352349a152c12104a61a344d4833b0d9a0a9467f81830d4e208c3ed87cb1ad60bce2378287016e37bc2078517008203b40dd87d0854b49fc69a42578d7e17f4296833284a71afc3468257156a094c4a585eb12bd094e12b8ab502421afc346927f0d46208c129895f045a309c2948c3c84a71a3412b812124fe2ad446b86a310461bd435086cd137e2e8c0058baf153a158c1d68abb0862094c6f8425783fe235a116c68107e6353c2968c2c831f1afc61e8c270bfa14a483d417d8f96063c143412182fa1374116812114f62f6212ac11b10f206946e38fb8825f1afc2fd892f090e41ea090c12102fa08b45ec825509ba1afc3468123025e3e4c33a83a7125e095c0248abd054a0ccc81d8ae8854b1c0c405425789ba04bc23c867d0cea19bc7c9903b05e607e46e684e91249095626e868d0d4a20b433488230f1a1afc12a81ff14f62b9c1a085ff11d2241c19993fd0ac22f6c2718be484ab1a3412a87891151095626e868d02463e4c4ae82f6845b05f426e8121045a095412b82a9054a0f042ff85fd1bfa138c56b43c1824205f411684dd04ae0aa412a82a5117a0d0c1a08b7f09c625f2152c4dd024604bc23b847907820a942ff85fd159213a456b43c186860d044bb84e912f90a9634686a510461afc340833305f213a442e8d610a4a336a12bc22d02fa1a3409086a510461e3435f825715ce2edc1a088e9066626dc5de425784aa05f426e8beb0cce223c4464255845a05f426e868d02421a9441186bf1102095412b82a9054a0f04449892c854b1fe435f833505490aa629b811b10f210bc0d242578d7e048c3a085331ce909564408254845b07fc0be868d02421a9441187f904ae0ac411682a9090622f41a1877f054b138c15289e089071afc6fc8740855308b4399817d0d1a1a9441187f91c2620c212bc17d09ba04843508611045a3d342a282570d921b1a12bc68d0d4a208c3c686bf04ae0cec41983330bf617f442f816919cd095e34686a510461afc340825709c6269c1a18d61066a17ec66f42a585d6280a12bc68d0d7e24cc83d83431bf227da12ac68d1bf20bda116c17d0d1a1e2417b419793fe2bcc69f86c90d9a05ac152819704ad05f612a86c90d9a08b4154817d0d1a048435288230d7e0b34297898b18fa26ca166c68d0d4a208c3c68be284ab08b4154817d0d1a048435288230f961e3435f85eb0666) (ReplayFast.packedGroup 6 0x1a843468ac118ae41ec302800b18d9044e082809f0d1a1a0407986a5104620b43c68669032a27140898a1d162204746008349241210dc0c5c24f06e504762928d668227041404f819502261a3407986a510461fe40c5811d0a3a065c0f1852f031d047604f8105032a04720cbc1230a02407c252419582261a3407986a510461e3404f8537023606940b08833180203cc34686a510461e3408d81130a6e06940b0883310f2022c3788105013e065a089c68d01e61a944168669020a027c0898195143a2c446bd81d527fa29da08ec9c50d1a04720cac9c50d1a1a94411818b13c638620c5c609163d044e34680f30d4a20b433488230f1a041404f811b1a1e044c6008a6316220d24419920906e60584127907b0a3a0692089c105013e03cc08d868d0d4a208c3c6818b0a7a044c0ca81e30a4e2fec666883283c71a34352882d0cd228dc5334195813e04140798d0f0d1a047436281948227046c0c5853d104e1a3435288230f1a1bc43fc83bb02264f2c32d81950d92164c1d381ab094a022c52381611066065e555884d1495065634686a5104634b458f418b9102343c50f812199f60cca08ec65b20f504160ff8121023a027c346810501e61a94411882d0f1a19a40978cd1031e0654297818b17bd065604f811d01e6334467d83331fc6366409084590209063e04f8a28825f185c280812f0a8a05960438083112904be09185011dfa07e4423410582420474124809f01e63344082818f025e1a34352882d0cd220843c188230f961e340ca8d2917f60b3c1a4883324123c5417a83750e4e059411d81850ed22384326419583aa3ab4524418f99a21a3435288210f06208c3c68681143a27ec50b89af09da149c36182cf069220cc9048f1507ae0bd439380ef04764f4c09641058d1a1a94410878310461e3435081231bf603c44218a29031e0eec29c894517f6128c08982cf069220cc1e182f502c207e40948e550209063e0ea875b181d04be297852b1a5104860ff8121013e3422090c195013e3424090809f023a1a343528823025e063c1a189d9066619843fc8d8d207234ea0c7c7f913d628744fd860703c504be34686a5104a1a040ff812f0686065c0c7890f127623b442c419783fe065c0ca8d08832f0d0c34686a51046065c6798cf90a5638620cbc3430d1a1a9441188250d0214c442c8e191acd04be34686a510461fe44f581ff143a181c2c983af13ad04860ff809f18663194303812f0242320c62183b30d1a37da090c12f013e30cc63288f10d1a3134090818f8a66048c2518efd08ee07f41e6412f813e30cc63286070d1a317c3bb8c43025e313427c812317120e9c6fb412f813e1a3462f860709ce1a8c41187f90b260ebc60f411d8236370404f8d090d1a1a94411811d013e046c53681610f161f2c350812f0c06063c0058d98831f181c2fb82b11b6229543328dff1acd04be0ff868d0d4a047404f87331a76208c3fc81e31b1904760ff809f1a12047493f809f0d1a1a9441187f9031e35ec6948607076604ba0c7c09f031e181c6c6418f8a52047493f809f0d1a063c2768e5b1a0241ea0c7c529023a027c346818f24fe1a345ef8d011f5d04760ff809f1a121a3435288230f96047404f81971a9a40746bd41978d1a063e3bb8d8c823b07fc04f811d1a5234546d18d1e825f164c6bd411d901e14ec08e809f1a12065425183a70d1a1a9441187f90b263632090cc4309c61d62079cc71013f1a3435f8121025e095c352882310521c0404f82a5031e2c4c079819704a617e419a920b1315094e0908257013e0a940c7812f162603cc0cb868d0d4a208c35f8a2b16460cd20cbc68d0d4a20b433488230de21afc5bf825d032e0cca079c12103e604bc090818f16260a9404f868d04ae1a94411878d094e1afc16680f30bf20bcc2fc868d05421e1c12940f383061a3435288210f06208c17485ff1b122ab427680f2831f095c152809f15d20afc34686a50586063a15fc12102360afc09082570d1a1a94411809f054a49fc574878d0d7e0b3476d82f39a9e2c62174c68d0d4a208c3c686bf175e2dc46a78bfd11d22c32152c1ff05490b0e41182e905e5062e419818b05850a96152809f0d1a095c3528823031e0ba41ef82f38d7e0cd4510418f825e048434686a510461fe46fd818e854b338c097409f8d1a095c352882d0cd204bc09084a7013e2c4c15282f30bd6116417b834f1fee2924587868d0d4a20843c188230d7e13b46a781d501e625ca1a7c97b15d62a8419cc1d5069d0bde34686a510461e3435f85ff11d2269419942f3813e1a8400540f38f1a0d24419875b035e1e3434682cf106617a417a80f308de1d92161cfa106e90a960ff809e8353074c7a5409f84ae04bc09086bf0d1a027c0d484590bd637ec152907b0bf617fc5768c0909210a9634686a510461e3441086bf067226941678349106623a41ed8853149106a604f81a9025e116412b809f0d1a1a94411878d0d7e0a9417987c31a9e0b0a179c68d0d423e5c07842c397f223a458342a5824249fc04f82cc835317ec728409f825e1164090812f04ae027c34686a5105617cc0d482a50d9217ec510894f1afd0a960d4868d0d4a208c35f8335054a353c50d42a5912626b20d4cdfb035217ec69a41a99bf61afc0d4834320ae0cca0d4cdfb13fd027e34686a51046))) (q (ReplayFast.packedGroup 6 0x4763718325023a492431c867105c22c6c1c282831b32330c09081ff147104863718325023a492431c867105c20e1414a81070a0a048208ed279064a047419385dd0b36330c8d1806d062e05de7b583f923590476661811d0a0a1b8c192817d02ee3cea0bec11d0a0a49e4192817d05c20b5483c806d031304fc0aa417d8a0a1b8c1928177820e0e1414a8d990243065493c81211a9a34a46bd8601025f0ec43f78780824349e409086011a6235543258d670f96150459841218c82204c3e581210c9634ea090cd151156355208ec6ab0dc6174c08e83251e760b440fd8145163605dc189411d8ba6141493c86e3064a047417085db0cfa19dc33d82d50b36166464d86dd08c20c5c21a83a4823b1b8c58d8325070a0a0c0ff86f68227336c29289e0820b1b3411689e913bd03ce4ff85251a4903766e5809f80c63ae2006c00d013e2e6a006c09f01e603740068b3a81bb027c08980f301ba1afc00681ff02422a5c08e400d801a07cc082411d9d922de42778b5a82271a8400680dd001603cc04f8681022611640908bcd10461afc34086a51bca011c54c8b6b133e256420783a710fd044e0ff80dc820b044c079809f16760412089c105013e044c2908b8a8227041428e80dd001a095426e86a910521c040ff811301e6027c5a08b7524162a3a089c10501e6037404f86a100162cea082c10501ba1afc04f81ff0242044c54b86f88227027c00680dd01e604140ff845902421afc54681130fc22d0c4cb8b5f169e13bc43841138d7e2d045b68b5d132a2d342748862820b037400686bf013e1a8429b825509ba002c0ff8a97150e3b22079c0dd001a1afc04f80f3032e08ec0ff8c83151a1be45b089930a462662079d27f0a85037604f800d01ba03cc08281f31675041604f8b9701ba15ec3648b81244903ce28e85011906048c25283a70092248c82a89ab16f614944cb40499906012206ec0dd013e03cc5cb809f0d022de43d38b5a81e7027c00680dd01e6047408940f381e604145bc40f3972e044c29b811b01e6069432f8b7902c22dac17587f70fb24854023411d99c62a1a079c57b01e64892082cbef172e0ecc5b540dd801a14042998123094a0e9c64186bf013e03740978a95009204842c640dd8a0214cc09184a5074e320c35f80f30b1a1ccc089400d820a0374006809f0d4208ec46781ff00162e3c08e8773104a2d4c354411d823a149c5a28a910e2e2cca08eca8f16821c5c5964105801a027c08e809f0d52208c00680dd020a1bc43fc8e13168e28f45498e2b16690416082811d964e37ec5be41058a3a1aa408288230246238c3fc8b95109e179c1d384a2820b1b243cd82d281bb003404f86a101ba08ec5a9809f001a03740ff8a8704761afc35086a91d9220ac2ff8a970be62a3c5448a91001601d44b840dd8312037404f86bf02fa04742fd810482fb037404f86bf02f9062606e800d013e1afc6fd8b7d02fb3b242fd8b9681bb003404f86a1150e03745a986a910461fe40be8e13171905f635488230ff2063c0be8b49068606244ce417d92d605f432f87891709063e7098b7283171a2c3c440dd801a37ec36588e301b9003604f818b04a6003404f8b26801b027c006818f0d7e3b240ff8a8c84a7063c006809f0d7e094c09181ff151a3b2426e86f917120e9c12b8b4b09e22d8a12bc6bf0d02095c4cd8a911706103c43f42578d7e1a042fe83f50b6a13c47198b5084a71afc350927f16fa3b242fc85fd00162da20c7c18f0019065e0ff8120831f027c0ff8a86801b027c006818b9b6e35b2006c6bf013e03cc0068ec9164e027c00686bf01e63b2426e81230df22e241d38bee8243312c4c7400d801a027c089c98d1691037604f80dd0686265c4cd87f1133903766eb861c801b003404f811b01e61afc7648b271d92137493f909d074e1632006c09f150e027c06e833b02262cb45998b35001a2caa08ec8f316e5044e08d880f0a76128c1d3927f013e2e044978b9681bb2cfc06e8b46820b2c9c76440f38bf617f45b240dd968a00345a0927f1686375c2738a19075e2cf204fc0dd022603cc11d809f1a4503ce06e818b0226027c34686810d4a2094506811b031e1b243668e5d19a50376082809f01e6037408e89c5163e2c8c34686a510521c04412868107da482c5f840dd81ba11640c540dd820a322c082809f01ba271409040dd8d1a03cc35288230f96062c0898105013e1a8408d80dd031e0aa426e800b15c2065c1a08df50d822cdc68f866319d1065e56f8aef15ee3814566418f89ee150a0c5c113013e063c0c588af0476065660885270a5e285a0c5c105013e063c4e281130d1a065407986a5104620b43c686690476065c199825317f62c2c1a4818b2411094e34686a5105a19a412b825309da28a40ea93fd0eb6292a12bcaab06722612129c9fb15de2d9c533423b919a08ea127c507224508ee09186ea83c707ec7534195820a027c0c789c50d1a06543528823105a1e34334819706662f3c6f6834924120dd41b981d5049e26120cbc68d0d4a20b433486c315fe26bc5fd81d527fa292a03ac1d500e906560c7809f020a2b043da89c50d1a315c83d418f813e1a8408981050d1a2eb408e818f18be149c2948c430e0a30ca08ec105013e2eb408986a10d1a04740c7c6a5105a19a400585f4823b041404f8bad0226) (q (ReplayFast.packedGroup 6 0x95e2cd85de84a70af437384db1dc50656192800306020b0417a8257057a100c15d860f0a3a041c088865508ba1c1c21a843d100e187c40482430f8233ec0788ecb04a6366c6958a7f1cbe09840ca8823152a2bb43e5878507620a1c6b2422d85ba39bc088822c86030c94814811c84c3397c41187cb04c10bd605d80791f9224da12bc0e30d360c9418086e704ae0b84028834f05ea00b40f682eb0b9619141c2425781c61a6c434867b0dce0e1432282568603038c34d832506020b8402882f503f607b40f3851086030c9433e867b2052038c34d832706020df2193c2cf06f90bd616e83ef02223922179c2dd10310a9631682a4832b06546cd42c185821182175c69b00c6173a033c05500cd0b0617582c108c50bae37383250709085e0d781b1041e4ad410b42e9868a024471a417782ee29f2169c1ed1ff504be02a812e85430a8477b42c79ff6172a161c1fb0afe063e010832d0065038e0c7832505a60c940c780e305ce288a071c0e316b2046c192818f1e760b8417382d506fa400c0ac418f81c60b0c371818e85870b0c0718b590dd2063a161c0e3064a26820c7c11b031d038e00180e2856b4d641c242b38cde0e92144c551051105362d2814c85130b348dc417586ae37441c140e381c605d419286e7114105d607181750dce063e19282c3070105d616e818f064a038c37386531ee60e0493282c1057605d40ae82f310120a248dd942f0e720bac2f7835085130c2418286490b8e19cc7ff85c882eb038c3738f7302ea0c9432983810512116432784011c1a21da144c2c100a25014705808d06b6256422c8f03005614520bac0e30dce0c941c08f730582194c932818f0a0e18e4335817519861f5c3248351086a118a0bac0e30dce3dcc19282bb05820e040ba81c5010a03320bac0e30dce3dcc192818f0efa18e4335832105760e04329926506ce0c5c373838102ea20bc3eb8ee1086a10f485f8ccb06a20acc8db425d862e0bd4925422d80a207ac33f87970b02080a0cbc59b025d063e07183250dce063c1c2406f81b208a415a946b00dd063e32a80e380da038a08ec2c706f9038e0c7811d01c506565f9895e823b0c9419c40e381c6065408e817d064a46ea0cac11d031e0c940cb85e30bc20bcc071817d05260b446e4846b1a5633ec79d8107032a36641168d3904ba0d72116c48d0f9a17043028ca310561db457b419781c60da43508196831f063c192811d045a038c0ff85e302be041c0e782890dd2486c1e482e905d739cc6cd42e98666330a144c62d0bc606540be92011c8e24d435188230f96330c19983a704c3123c69d418f823a08b40ff81f904c2063c814828884c31684192811d01c6178c0af82dd039e0da434e8ee51806125c1308e73032d09867c4910b23e647ec72c91e4845b0c94924832703fe1772097ce43079d0476192812f0d42141c5118a4d050628e4192812f0d42141c511811d04c104be19284dd01c604bc1748a271ab634e42838ca3163a11b45268345045a0b0a097c0e303fe0ba45138cc11ab634e46c587310a5e04ba174c11d064a1b8c2828f7f0c7219c49418b1b05d20e1208ec325023a1a84175850686bb33ec695884912bd0d3ea02929f06fd0476071811c86670c5c77b42c7a0f24a8423440e380da038a144c32514460f9c2838c8082430a0c7a3836681c70484163834f06ba073c19283331446038c1444333864a0cca1aec34f058e07fc19281210d420bcc1ae82eb85d6288a179cc8105e60df21aec2c703f6048435085e1064a0d3c10087470526166c0ff8ee505d60e1480d8460869f0b1c0ff832502421a8428383399446293417bc28314710a9608191c084a70a9483783f904a50b1e0908f59039e0c9417b815d02be0b740288339144629340c7828306121eac51c818f0dd23d640e7921b18062f6477b82c686730c9417b81211eb20cce350909285ef048419286a10a0e288c526828314720c94350850714463d64130c1cf04c2100217ac5b710310bce0ae88090f210bae2f181ff0dee0a0c526902885d341e46df42d38dc62282167c29119210b36657907319690b1e64c8cbd19120ea465742c385c20afe07f81548207040c66342b181ae0772154cecd06fd0a967c38f5b0be23e32150c71f12a10a5633c866f18a50a26073846484a747e48f785f122c507ce49b82c682ef29842078a70829b05dc8d1412184a60a240f98cc9051204841548d4082430c945118a4d05120a8415282951d62038c4358d41145a357c090810703fe0532152cd41054a0aa62708d5e83e7094c1448cc904a60a8426e8289054a28b426e8289149a0c9451182950d7e0484083814f015a038c4358d410d0a07fc0a68ce103e62bea0a6c46d091a1f3c0a685f91a1a2c941a288c0854b3504516852f054a1ffc6c942a588da357a150cd9d05130c945118f0f0a0a0b9c0c74253864a094c6648d871b3a17e428387471d5e27f435f8a2d051207fc5928a85068a37aa144cd411abe364c236888484af50142e742538dc60c94814838483c70b7c0f1422d820e000c69c852f1b861f320cbcc71023b04740cb8d9a83e70eb4397419789ba000c19286e324f24a24450818f02fb05f464f8c9309be32c20c7c325190229320bec17d0ebe13846a6417d8eaa34a208ec11d1b35048666c935911ed047608e85030511) (ReplayFast.packedGroup 6 0x7c91a810300ba05d40dcc511002505d6339866b003e00bc018840524be290c17f85cf04960fdc0e783150525040e00f9235005e00c4a0d83571ba2087c11e823f05da077c00980cb051e4dcc2028a4306c2383417282ff0496083c211805f08aa3f0c0dc89170421017600f92350da200c41c0805d1ba2077c0ba842c80bb1b4402e82cf1df620dc0ef80130bde10b4142838280bb08e4339866b005e00c417281030b42173c1ea83eb07360bfc00988771d3a4ae4801823f047a4dac02e438186ba007c91a838101e2073c2ea8b5b003e48d4018822304723b1c65f4511800e0d7a1c0c515195a002c4ed83810a21145633586d10bae1acc0e781530d6914460368f54886b13fc21a41218246127409045098dc2484226cc6951b2d0e1619484ff1c3a1b4470882d1070a38fc26c44db8d2a1772264c32904a1130e194905887b71a541ed44b78afe174c34a8d7d08760a3c92587bc821b32940868cbf197a330c66485791c8112be1eb85dc894b175400b449d8cfa4a0a248c6a50d1232fa247c3dd090d098e0758262890f461c7c1822922810e8e20e92330745120e02f8081089a4d1a23cc341127911ae29f835c809f14ec729909d08f2013a22ec4c9098607aa21bcf9b04ca15ba21ac6970d7110c62d9831683e702fc065865503e6200a06ac0d5162910be36f85dc8807132c6e34279a6164b9c25984531fde09e2165c0cb017e0b2a1fac6e124350f9e02c805f1ed10f7e88f8453224906560ca8962827b4a3c02881fb027a2c0a133ca532802099a1edc5d30d690dde6118c8713b62b4414f837687af0ebc947413d8cf219cc2c0869f1d2e04f401942d785ae1c8a1bad06306e905be34f816e878b14cc2808bc71caa0efc24e43c39dba15621e0c05500650ef682780730b3d0ed67048266875f1a6436f88b30d6e05141d4c2d116510e164528ba685af11d416b8e0282df0b6477a40a1870a05ba026c04d01410e9617788cb08950e1628485a8870305a45df426184c236521aac18506a90dfe74e941b061d04de09b815c86fb032c31a437586c640aa1b3c1eb00650d76003800c86b7048c18043518122103c7f3434f84fa18aa1a4c123190905c60d78170868b11cc2ae40798cb601e20f8c8dd09c639f209ec13d03e10cfe23a84f91e6d0cf619e84e709e2329219eccb509d2354a05bc0b714210ce67e587a2866b2fb421683dd17310cce18d800c865b0c6c7a0407980f241ea193c1bf095d0b261648590864b0c4c0a288b086332f4c2078bf4860313e45c442f782f620ec26a42f5866a2012164d08b18e6422c164411f8222047c01942d3986e31bc2078c5885930a8c56242bb87ba3a1a15ace551df9049e0938ae30c062c82027c1ab009e0692104c209138e0cfc5d842619d7a33220d1c1a3165d08261a1833b1361049e30586051a150416082868913850416340895f0d4627641048823104a041208bc117024e00cc1cc82b4842f222c27184ef194101e632e807881e703cc29782ba809f013c130411d823a2b1408e821685873304643840f19590b062968920857b506c65c42bb8a422842129c25f04a50ad60938c0a856714842978a0085533a843c84275878a0ef2130c1ab014a02fc1b0425f867a0d045d84253955e0cec56241db8b0a0acc2e240e381c6076c6c7422d97fe318c1a48b92842f0d0c4c441db8c02181c68541a3834634cc1d683b119f9068e1d783b119ad065644b823511a10486281849f0db21ada08ec3450682271a071c6030c0233f203cc683109500d606580bf0591001e03680350a7e001a01ac007064a038c01a84fd03ed00d6003877b064a00d43298035000e046c6e08460806b001c19280e3024201e400585d7006901e60719279064a047403c8007064a0484759801f005e065430f811b02aa097c0d1419580f2001c19281211d66007c071819505c250142cc85e11862055414280df0345065608d800682430484003832501c6046c1c286d91d3e0692090c0071c3e40a45458079000e0c9416e8ea3009a1b9c7719017070100d634b8638800f0c94071803504a204840ca8007064a048401a86e901c608b415a824504220aa411e81db24be2f9c43b41db8b9a12dc7aa86e90ab6096402f8369046e0e0410b80d3030e3dc40ed82e50e9a11546824007864a0484071803504a2001c0cac1ff0ca60652003c325024219ac33a80350dd2038c15a800724be0aa41c084db25b504860908035064a038c27e8f40824300d41928a2302420af403c82bb006a1ba419280e3070213f45e2815c824300d41928a23064a00d412986e9243604841c04253806a0c9451182f7149a00d619280ad006908b636882b5055208b4129859b039d094e33986d30caa167a116c67715ca0b820cac5e3039d001e00982751d9a5014003403581c649e419281950ca600d40ca81f901c60c643dd87e305a238fc789419581c600d43f1803501c60c6416081950c1e08b421e8958845b02345d34195806a0b4418c832501c606543dd82c2832b0b4418c80e3011a080c2f188c9076a0b5a01ac32506021b9c1c2803506020af416081950caa0cbc63c8a8a806b0c0415e8079064a3b8c404803506020c9415e8079032a038c77188090d36014416e822d04060b4c0ae4195864a0c04373838505ea0c0419280e3032a0b8433e867104a5))))) (q (q (q (ReplayFast.packedGroup 6 0x33e79590a4815712fc25c9096812f064c3f38f0c80c306c402bc14920c9008e0678e6501ce038407291151f7a436c7a5807b006e01640f59129004601c43d180fb00c23a043ab8643012e447c44c82cf00ae4d94887923304d644842269422812f07ac89480e7222a03947a580e11f7a008c3d18e810c860304055402383d644a40728f4b21b603847de80e7222a033c060870b25a24d9401180fb00c2448c179901103da025c8938643015716cc31740979e96016401b889907be126402980d5224e443c809859b084602ac124809683db3d2c0309123006e15b40f6889900a6449c32184610846025c124824d0b3602ac88741ed80c2448c25d8431224d01861fe83fb223a449c030911e81f706d40d882eb224a419489183fd07f603ec88e402381c2436c01181b5036606bc0d891252236429483283531e4503ee3d0911e80471c2c9b280e51e96436c0708fbd01ce445406080232022064c37989410485008e073911501c23ef40728f4b03d644a401180fb0846383207dce25049209341454023a242008c88f81eb225239940f6802f01f203ec5dc40238046448c38492e703d644a40728f4b00b203847de807b21b6039c88a80bf089a3ca47a88d37094e12a42d0911b224a1d9c22f855683db4484011870f08221c2c9b281eb225203947a590db01c23ef40739115017e0a740f6855b1f461cac852818302f10a7674080610c8644741538cc683db448c0f5912901ca07b489190db02ba296c265855f224907b618b8431194a16fc35c8a5b09ce2972011c1eb225203947a590db01c23ef4073911505d60bcc80881ed053a448401182f0853b039c88a80e11f7a436c0728f4b03d644a417582f3202207b405d8e6507360bbc6d29255097216ec07c87968047436c0f5912905d6033c073911501c23ef40728f4b05e6404438784110e164d943848059017e402c01181d70306061c14ccda92149008e073911504de404426e80e51e96436c0708fbd1cc2398c1b8829b05320a7419c8023113e331c213842910ce4474287845f0932323a179c70b26ca064c379894104920a2e145910e85d706d40d981b1224a446c83284bd200907b688f870f08221c2498580e51e96016486d80e11f7a039c88a80cf03da0f7c2b682eb094e12f48328f610d624292175c56d200a154c88d90a506de1ff20f6c70925ce01ec69b911b03da129c8029125055f09e40a2906483db0f843e28f29070e44748908433083907ae0728f4b01c23ef401b80cf03da0bac44c807105d6447c22a81eb224a039c88a827101ca3d2c02c80e11f7a01ec86d80cf0e120abc36781af21490bae175912303d60bc6892856d09762742153c2a3113d07ae073911504e203947a5805901c23ef401b807b21b6033c22b81b528461b3c9b2874d1b0207ac80881930de60a7c0eb41eba1b606d40708fbd00f603947a5845701ce445413882eb224607b402c82a725a2449c17b889901763994028814520ca0bfc25384b9097e0bc40f580e905e600ca17fce6524960c5c1ce82dd0b5d0bde7168f4a85d707b488e80e7222a09c40728f4b00b203847de803700f6436c06783fd200e1c24175912508ae06d436742eb819e039c07280e11f7a436c0f6911d1e9600dc1fe90070e164d9488a80c1055e42940c389410126090e887824904850abe38480e7222a09c40728f4b00b203847de807b21b6033c15786cf03624ad483242af817e030405d845508a2447c890926108b648f20f6c0e7222a09c40728f4b00b203847de803700f6436c0678e65055e447c22a82eb22460fec803870925ce34dc367911b036a06bc0d89125214a4194072815f01fa02ec0f684a7099a13141f083870f2d07b607e80e5017e02ec1b680ff061237341cc81ed03d620fc23f42eb855e447c22a80e7222a09c40728f4b00b203847de803700f6436c06782eb05ee508c9b28d81059f015401b8e810b360b3c5458249012e1bcc21190110932404a17bd0db036a44942b689d085d7436c17581b50362449425e906485d70abc88f845501ce4454138861901ca3d2c02c80e11f7a00dc03d80cf28464d946c080e51e9603847de90db01ce445405d8e810b360154167802f05d613fc2ef42cf879a36e4211837b20210abe073911504e203847de807b21b602ec73283931196495425382af090a130425c912520ca115c17880e903d60f02157c8cb07264954073911504e203847de807b21b6399415787a120ca0b3c22882eda4664482167c4a7072602ec17880e908ba0f02157c0e51e96436c89180e7222a09c402c80e11f7a01ec06780bf224a157c22b81b50ee2060c0c382f721490a4e36f8566851f21f420d424b8d2a1aca11ec737002508e62998f9c846f14ec09284a2844707fc2ef421f9d1e3eca108cee90db9083e06b8770839f1a042e8849115924f9a0dcc4a907ee1c843d6841309e905d61c58425085638f404a41038a26151a03fc1871fa9017600f8031246a017403f81b9047219cc33586d1080a497c17f92c3039e19543218ecd05ca173c0ef85a707062e6203fc6372836088c6e88357043e08f42d081df002608fc065828f00fe1014706937305ca0bfc22c805f0aaa0d3c157405d803e48d4056801f246a00bc018805d059e3e5477d883703be004c11e83610bde083c142823f1f860844002823680bb) (q (ReplayFast.packedGroup 6 0x4484226804b1f763ef4010912301ca156c0a0906521b612b40698011194a061c269854f0531027e01a8089a23e008489183fb0231014e01a911f0042448c94a8f4b07f6008494a8f4b072a10cc044804b1f763ef401a911f00a6448c71687090e1e4c2c2088413013e12041e88c9b01ea03dc83290a5095a3d8204fc0212246012c072855b1ea613cc83284a901ea449435780b5214900d601a802101ca232c12881950926027c22c8fa9059d027e02980e5004639943a988bb08c900d60258035012b3eec7de4035872603d483280f7214a06dc07480e50ab6402409693170ea202d2010c0e51cca025404f8035223a014c24c8393032a1d2478180f90a6a184c1d2832f0afe008201ac0ef01ca053c7a5809f1f7a00dc068855b0ae215b486d9125036a059c8908175214a065c1588369009639946d481c522360dbc88a87d70069065e068803702ea42940428425036a01640118e650ea21d3c3a692d126ca38043d1905b04d20a5c89380cd03e644520bac18702e9059e072809509fa0bba077c02301ca39947bd8400813f008c072804b1cca28d42b98190812b447c072814f0ada449404a911d0932051428290650966065c175409581ca436c2b69125029e3d2c06b911f07f200ec03882af0e11012e04f911d012a3ef486d819b214a06bc07285370306156c0118e6500963d2c01d80d703b21d449688071224e0ff43ca912308ca1114200404b812a3ef40cd90a50096060c07280231cca053c891814120ca03bc052800f08c903be077855b1cca10e422291210ade449428984ab089e151a04fc0951f7a436c0cd90a5035e012c0c180e5004611040b3809f02334a547a5409f8ab6035c0ec8411013d03ee31f8400813f1d2c2208e651ef2096c21b9115221e0f7c79340958232429486d80fb1e96027c88e805301ca399404a91230932100421f859d0791025604280d10306156c011809502ce447c1fd8e2d0e161c3c9b2841103b23c940d9912522363ccc3e0910f128244520b3c8cb04a21d4c0058464812b00dc0688e65084610fc04a856f0e3644942088f248233022c0728537034d00460d887bf095a00443a640fb813e0a2c88e40d5a25209c488a409f813e034c86d409f81ca027c832803f0306156c86d81b10f7e1cb43a79365012a449c211871101aa445204fc19d01f6419404f81ed01ff4294072855b07fa38b43878411016b3e8c86d409f81f641940c1809f223e0fdc05a8423084a383489040b5807e06e40f6409fa1b6021407d906501ea00fc0c180e50ab6399405a8423012a1c6c20881d9036a06cc892911b0996100c07f8309023238bc40c80c9013d02d686d8085007e060c072855b00460a9c04a87150e361af420881d9016a06d40d99125223649847998181224221ec20b40fb82ce129c256911f01ca00fc0c1855b01f602540f5871a81f7109407d416781ca13740fb803f030609343d6871b02ce025488f8423054f10949309120849b060c072855b03d710443df90da82cf0e241fb803f0ab60f941f085a1016a115489490db0e5a09243f29115049a059c88741b99c5a03443f9419d828a448a008d2e726160f84008812c833301a40ae40df8e76037a072d0db0372053c0cc80e5033a0bc40f58899054e449c2ea84ff062d0bc6072911d0046108c0c882f11f7907ae0dc814520ca066427f8ca501ca447425382f3071207aa179c1230372129c0a78f4b01ca447401d80d700e21c2c2058709033a137447c8107076e11b424687c90fa60bcc88f82ef22420bdc8528101059a447c25384dd1cca449478d8dc50a321a1c2dd85af10710bde35e930b06b210ac3498f1a85e706e40a78f4b01ca447401d80d700e21c240cc82791df244920cec1990372008c732814f1e96035c0ce82f3034211a445383d285e70674072911d0372053c7a5803b030606640118fbd11de0bc404a871925a238b48938899054e17542318da50a7a112a0cece65033a449c3ca82a685e3008c21184251dc23b4c2f79120833306e426e80e5223a048c28384a7029e051486d8f4b20ca035c01d82f100e21c249858f4f1ec20b8c083811b000e0d746118cb30332276a178c2a70372048c86d814520ca053c7a580d70a0e129c07280231cca226489384bb0c86195423180ab224a44a488a845704e2254c8528ec102010b3e2f191268373048c0dc8d51224506e60dc82cf05e106e689281b9059f387436f82a7804611a20dcc6a12246039488e90db0abe0a9c0dc82fb062e447a153c0e5223a0d2c7a583fd0599090e20a842308c5039601180530486447c15382cf22460bcc89284a901c90bce16782a705e3155c0e589f2859f048c14e843d00460a9c2838e65120211a2153c123054e053c16782eba026449a167c2a7094e090c88f812309fe065e2208fbd08664484893844d071a065c1f485a104ad065e7a5842300a61ea49b286150492065a153c4a70486447c891828b1e960a7422084331f7a0384890429d8046118a145c053049f008c91f40e5994a0fec072424380a6048c7328749032a03e491b857f004239ec34a8747049d06560ca805304861d220cac05307261d24043832f221e492c89385d3000e07fc5d3800d0329090e1c98c9a83db05047a541eba23e0e2c07dc2ef2241039691f8f4a81c30fec2038e2c81ab09241268245221d) (ReplayFast.packedGroup 6 0x18601c806900ae129c1348009223a00f4011806b223e492c01580cd00c20552035c0092022010405780710e1209a40109121089e214413c85a120ca024c88a883d2252188c893806b198d0186010912103863cbc0674057815e00248088039223a0104010912100ae41940308f4b01ca025488f889901c1025613480230982492c18b802b0ff6449c88d85b304fa44a2030c05720ca0184049c02304de09ac138911b221e44a404387b880af00248088f0d01263d2c02b80528127494438793170ea202bc1348009202200f40da802320d6449c03584690ab607741b4829b10064452035c6550c86035201cc00900724a540aa4039a52a00e495a90a480733d2c06b8009202200e402c80950042448401e844f036a02040118e650a263bbc0f4874500d61c6c058874d04d2075c1b4829b222a227406f824901263ef204ac0092022060c0c9809481df3ef404bc42506f102267df942280c30b9c88a403d807a012e004806d02bd00f601e912500424484a33911f089a017c04080092022008c2b6846308d2108c025889900c2449c32a8643222a44a406d827128464d941bd805383a63ef2025d1250ada008c2318469087a39943ca9126807b00f4892404581a6035c0d48fbc807b5104a33911f004244840049011094e12f4794805320c900d62ea8292804300f401080891f624492010c04b1f7a436c00490110326011488e8041007a008421180351e9622640dc4089a1b606d40258fbd00124044069803d00460bbc25384c1017a419439a809726ca156c0448462814b016c045c05920ca05247a5404b8872012a029d2531e19012e86d803d0046008448582ee808b029401ec03d25863ef201ed12300124044045803d21b6034c0c980ef224a01148529233223a122402590651b5e156c358404b9e4621e43584045a1b603bc89280092022064c891804b039601143768052808b1d4402240ef8012404401e912301a606d40c9855f0f6e076421192330ea244749a1872124c2447a067c0092022070c06790da81cb00240af40e1880e01c2068c43d08c614cc1e440bd8012404425384c11f8a4192052c73d0866008486d409f801240440c9803d0046419407581b100ae129c04f86ed02160294211837b002a1c5426f86bd106a255405acf85223d029683280570362002480880a5223a109400a855b0539029625390650012232c0ac911f1e423c5a04fc0092022064c06980230e321d441bd87e90f7d015e004901101d6064c01e87751e1900d62118009202210142198439011244747de87190e364d9403d80d3262e104402b90a5006a05241779065094e3c3202bc009202213740768fa302e23aa47b08056806b00248088035038e081c25384bd01333c348324035a23e017c0049011004644941ef81b50022508c08a826920ca070c2f74021a23e008c732802101323d2c790846508c6449401a8fbd0086029400780bc81330024808802301ae02643878411013e060c0c98fbd0a1a028a04fc02308c6156c2b681d9036a449204cc0d70012404401c806900e222641ca8099224d008688f8009202200847a5803901ae027c3a892d100e248cc44c409fa23e00847a580d70012404485281af030a008c3ea4021a14a00240118f2108c644942b880211f7a010c0d280a280a70024808818501da448c3b5805281130024808842308720dec7de4045804617bc00490110e8605cc02291151d6e0a0c6b84045835e008c2f780452252022492f911e811306bc03e805f08aa403a022c28505224454022911a80a748cc88e404b801213740ac404581b611c201ac55b21b601ec229805f0012404401181b501a6064c3b881d904d21d442f7931703864194259811480430024808803d00f6114c02f855b0376063486d80d31f461cb43b8874f049209a4977817304661074527910e802312a4259805722450026008804520ca002488e8021224605047a583fd006a436a008c04b224e01148328011223e492c2638e6505ba1ca2025c70b08161c24008911f008a4194004911d0042448c0258023070e0e7c1cd839d224205047a5800721b601641fe80d7224e014c0c884650e223ef43219115084a0dac8948271182a0744469405380124474022906501ca00840a08f4b0076448c1fe842308b20ee42c49243059e19c428440458252014c7a58045049d014e0108198806b00ec8034011809603940118e65002200d47de8a3508b207fc1fa82ce806b00848918009223a0fdc1ea804b01ca156c01a9065095a3294269854f1b52436c02990a48023008c02581911f7a0f54010912301ca156c01a9065095a00441ef90db00a63edc8524053a0be3e8a01ac0212246002488e83f7009605047a58e2d0e124b9c39091251e4603fa008c023009606447de80212246002488e83f7095a1f143d887131c5a01b47a540098022447c01a800905d900d6044801181ca00d429a849b07263c0a004c04b004600d41398fbd01ca0084891855b089a0e340298f4b0282419425690db07c206c406980110f5a00240c39251082242947f889151b520d340e2911a80a7012c011803504e63ef4010912301ca0384254856b224900d60109123009603942ad8035223e3eec7de80532242027c05a8f4b1c5a038438784a9095a104489290650396436c7d18298816b027c01a911f00a6))) (q (ReplayFast.packedGroup 6 0x3cfc06d801504b201fa00ac08f1e7e016c7c081b500d2166c7bb84590dca156c2ba845f0a6e21cc77f803f002a05d47888f3110760b7c0ae40939fa646ac1f390f3235e45448b691a1089e06d46f34057840223d4047860d00ae020c11e8db080af023c3068057012614cc0f140938b3601a603480930cd601fa049c097259e01a428084590c1a024c2cf9267012e3b7c1e5802b1a3a221c00982da812f1834049845900d214044438097002601fa04bc60d0126167c22c80690a023b7c1e58887072e13f4282808f03fe002c054823d0cfe491c15f409380d219cc03fc60d080101a610084590c1a1b9402d85750a660e5c29b86d50746023c03f859f1a3a025c049800703fe003403482d1063604dc33f815d25ba0c2404c40938c1a01fc2cf83a70dca016c2ba853308b214dc6e181ff0126325c4ed8c8715a21a1439740938c1a1164372805b0aea14cc047845f0a6e01fc2cf800707960e4c93380a30746027c04982df06be3b3c0bf80a681270d7c7678092813f1834372805b0aea14cc22c807f0b3e347404786d50a6e07fc034839707460b4418d81370cfe057496e8309013d029e473808b144e283c4f6840f23a101fe04786e500b615d429b84590c1a117c051866d0b02160c359857f065e165c150807f0fd632942bb83a30442029c6ca8a5d195a3304643840f1f1e1864a1783451da212a424340a7800e0cca03fcabf02ba00cc41d807f10a902962998f5680ff42fc03f90f4811f117c98d406ba2120dbc8e7405b83fe016c035856d05f501ae02d85d7000e01ac30686e5078615641be865880b7023c003806b016a0f0c02d85d1150a0c5c6af855903960df42b682b718ee0a7c592405b80d6244c22c80070786016c30686e50cb206042b58210811f15ac37284591c1a1a84005806b1226029c98d808e80d7117c22c805b014a01ac00580a71c1a183498d823d0add029622f806b0a9e0ae400584590c1a1b942b580ae80b707fc22c8e0d1fbe01ac003800b003202ec91f80b50c1a1b94012805b00720b9432c856b0f29016e041802b003217444ac805b014a0f2c45b800c816b02d405d861908b2383430686e5018e19642b580bd0f29031e0038fe4817b183432c85d7211e004c005806d039a27340578364816b001c372860d0ad6116405a81cd042102d6372860d127211642b580b5051a0842047c23d011d02d62b58559174e1834372845906be0842057c2111ba62dda052c89710da258c4888351127d027e81a91b70632303204cc8b9206a46dc8dd91bd217e07c428988c50789025e194925c812b2e645f68a3f091e10b2049d199232a0fec7b2408b9eea0fec8e640899c2a3d92035c5d709f500168ce90bf21ea45648b980051fa901a6120827f0ddd018663b8d8703aa28b202dc959252a08f202bc0ad1b61014e34c881080970f8c2d382190f5d011615586011c321d843cc822b1e7a4f5a021c3d90011010610a876f00aa1de201ec61b055616aa01cc0c50c69008e08f82e0804303b40c6810280230d746644009a1b6012c02b8039223a00f40da802122420024808805300223ef4069842506f6005438c87150a824c5c8058f0d011500460258057007200f40da8021224200248088023223e01142418041262e0042011c0430902012c02b8021224200f422781b50102008c7328061098202f4832925100b60254058404180ae00248088039223a010401e81b500424484022848326864b4403440538086120402580570042448401c911d071600248088041007a113c0da806b1f7a022488f80450906014c9a192d11d8a10541d6806980e23ca40348f4a81130084890844f001240440118e6500c2129c26080bd20ca1cd41938ec50ab6090a035c38b084a0dec71e841480c3492c00f806100d6110c02f406b80c2118c2328b39014501862228f7b1b3d017e20086dd08d21b7c283405380ae0084890803d089e06d4040805f008a508a021c009202200e488e8041007a00848908043214a03b40c2851300c2042a021c04b0072447401e81b50042448400490111cca014c2ad80151f7a01ac06b80db1e96445402180fa80d7014c025806b20ca05240444015884a0052044c55b00ae0084890803d089e06d40408f4b00b2083c0c1883a80d7014c2ad80570012404401c911d00820084890803d089e06d404080eb1b5e058c0c184a70966447c925802f02fd014e011805308d1004644c814900220262029c039223a008489080092022014c0e18ee120ca03ac04b8fbd012a002480880eb00b6108c02b8021224200e488e838b007a113c0da808102c6508c25384b31d8a447c20a924b0a820eec69740538096015c0049011007244740208021224200f422781b5010201ac04980891f7a02540298f4b00b24d1c968931700e2226489380bd062e175428340538112014a04ac0d7035102260258057007244740109121007a113c0da8081001240440698425014a0222049d11d004244840049011004605ec0bc80c7003603a405180ee80d701ac0c180570012404401c911d00820084890803d089e06d40408f4b00b2035c087934680d7058402580212242074c7de8149013d01860f281e880af008c02b84a700c23d2c05a8069802200f2030c06900ae129c01c8e6500c2226489383170b6616dc8948fff04fa09dc88d81f5221d) (q (ReplayFast.packedGroup 6 0x36e6ba885706762fda06ccd7714e60aac67783b30c02205206ac60503aa3f3406a40d7898e170a055c0ab04b903563cc816a81a71a7473d83a10065033634b805681171a0c204405b875200860a2928e803b048c27c84751712035c91c8b8908ea41dc06a84f701ae00747b3849f0042051c02d839301a60f3202dc01d101a0d7c07880d11da6039c11385df019e022c02d402197120ab423a80d501ae03645c48a1524fe05e483b84a711ee03345e490b7233243bc8cd9197204e3f442af844f0041036609c923881af13dc56740d5824649fc7dd830081a7007c02a833e819f0d7476740cda5460d7c6df87251ba60ed2063c0ad253248fa05ec5d9054902de3238460816b11f416c816f015a170a041c083010e021481a85a3111102ce6da8d5e816310fc230403f807e1f3a03ec0b117b1011e73980b5016617e435f868b09c601f402388d8816b02d468d4047800e011c738834320f502d62778ca481670cf400a82168163048c00188b1001901f619e84dd00f9011e1ae853f01e602cc19e84dd008e1a2c27480b113ae24bc1d38123210d02c62748525031632a2023c0b3067a1b24058857b140e149402392248167137405980b5016e2804501852314f6044a05bc0b50a62149466d8a7b1a8502d61598b6e81671374274899105f229ec61540b1940a14946a240af94be331c1518e20809709ec02540a9800e3eaa053d0952376050c82840a3901e08da04fcdbb09b6142204cc355180d00f62fc803c812f0a7c14740938a0623e400385d709ba29ac52c8685002e19b40ff892b14760e9c48285c111fe29fa047cf19027901f629f807c8103148c23340498a7e012203fc2e306b901f629b825480f719d467b401b8dc209442828f0f0aea0aa491a89f30036072c09f407189fe466202ec05d1dd501a6194832a808318340348959096e0efc020406f863a0f5a035c16917fd01a62ea8c79096d016e828918d22923e247f491d52216064c0994059863a216c1c2842f0869015e1948120807f0ec4825403b802a119201bc5d30495005622c8057006e00fc00a8a0d007633ec0ff80591ce6322c764405980d2174401b800703f6195c006403b800e07fc4e2401580d61afc01f806908b200dc02b85d1000e07fc2f580150d92041200ac037000e003400a83d500b604ec22c8037000e07fc35f8069007e174403585eb039e00ec3408015126a1aa402c882312be0f746b085ff15ad01ae03586e500b613742ba86d5006e01a42ca8057000e030c0068b0317b101ae372805b09ba15d428e80690caa1afc01f8459006e166c00a83d5011e0e0c00681ff0bd6073c18d814c80b300dc35f80690ba2116483d85fd1a0500fe03485d7001500ee02b80690bae002c4ff80690bae002c22c803700ae174401d85c1105628948339290807700ec4f783ad13b900ee83380b6806f01a42eb84591a1a01a42eb8d9b006e015c22c80690bae33b46e180150ba2023c2fe800b1a8235e451683ad081e001c63b8343121a088c1fd8365164a024447a8f00806f01a42eb8cc8802b005403485d11b4a175c04784590c1a117c18b832f0b2a007c23d800b014608f4200803705be055c267879e806f057c0ae82dd1fe50056034805b08b20054706864300750056034864300d2175c2e880371b2a015c047805b08b2156c47a8655007e005402c806b23024614875918901020b0c0bb807f00de07bc88c820b04f6166c8b693471082052c98b815120ea098c811406f810246248c2805919da42348a7820f0be2060c6838d731a72144c1d683ff1f4e01bc85a406b802a016404780690caa00fc47a80370ba2175c02d84590c6e01ac8809105221202040bb807f04e208a49e890df084207bc6ea90e480d7005447a803700d217442eb805b08b201ac8f68177045244fc8d7881707b20c7c8e5836f05a501ae00a8059011e01a432a803f11ea015c22c85d7006e33b42e886370ab601fc03591f104e201c489d822914d2220c52e8a61075a0ffc1c8407183de4584793841105620dbc40b91c680d736542ad8177045201c48a191b3102e0f6418f806b05a501c604080591b8609c446993d10162083c3a6842108320ac42a4854b0d1e18a42f685e5081e16b417a8cd680df351c41d84dd09a500fe01f8f3f01b63d7a01bc06900b6005447a86430caa00ec01b803f81b2035c875403b8076113c22b91f0807747b422891f6806f1b9422c808f04b223d403d80690caa005402c85d100b6156c01b803f220a44fc8c28817239606cc1b78d370e9a0ac201bc6e508b2023c12c88f500f600542ad805b00d2166c3218655006e00ec31b8071016601fc8829185036606c403791af239642441b482fd001901ee03d808100fa3f848688cbb1f36067c3c7407184da01c413d918880ff06d40dd81c1037e427c87b906101fa4ae2038c0590d9e09b4384874d21d601c4158916d10820da40a8814b001a408c83a82e30df500fe2ad845900b601a42cd801511ea190c32a8037011e17442eb803f03de0f64846800b19760c6c049403f8076016489d90df2232450c04081b504e2234c1078d810e9a060c1588cbb053e226c7e0403780b2476c8ee917721f64784040844f01b606d413888d3041e1d340c182b119760dbc7ee91c3234200dc981826d2265005647a80690caa023c7af808f1efa) (ReplayFast.packedGroup 6 0x1a64168886f061d00a6859914d066245a200cc0290032080a011c005121200140038dad015e0b14746808f000e36b41628005015e00147878551059a45c200fc005197a1a0c5658007136a297c59b801f00f20dda00fc00505f1004e18d82d105c204440289077006200140098cc70046014c52f80071d6a46ec00f81f9008e45cc15588db1846018c70d8e70808f0a043e340318026008c029831b000a001c3f1801f03fe043200fc2c5015e45ca009c00500261f8c0118053063641dc8dd80750e8d004e83b831b05a20b8434e802300a63ad403691bb002607fc24b91a7065a1d1c03e903b0345004e011831b237601b475a82d105c20444028907700a61a740028a5f05a2001c009808d199218342bf80470b3e255c00f402380ee36ac18d80070062025c03680ad03ce016c16882e120ee014408881450622030c01180651c362564283808d0c22100203bc03100ee025e18d82d1064901de18d806d015a016c10e81e700620b4400382e11dca014408881450622030c08f81bd00ca0e7431881da80bf0114612405b80620c6c02d403180620c6c16882e10d3a1a6434f831b000a297c003814f02463a14283805f058a07fc05e405f8d3a1a6434f800500e900c6002869f0d3a1a6429f831b05a2001c0368e0b03de0c2c1838e07019600c428382e11b52017c03ac0150219017e52f8cc722e640d41558ba08063048c0aa40139d0a37741874005863600c4002801300da053405688b100be0514088812300a20b4406280c120c611a406e83af0fc6141a02fc14502460144003805f01861e4c1d5836320f20ebc5c88507071e079c1f7405f861a4214703403191620014009806d029a15c4056805f0f2a00c202fcf0f00a20444002801300da05340a28075015a1004003805f210a030c03b8599005501de2f1803080eb01b40568007017602fc22f805f06ea06f202fc06d000a004c2f080308077177c00a85e08063469c6de91b0800b00c418d80050252004c168805520fa02b44588107024605143d586990d3a177c02f4031800a0c6c1688077000a0c6c094801305a2001c056803b00620e6434c82e1020e051412b805fa3623dbc1fd80a68063001c018403b85a21a741cc8030803f166c00f8c9a80630c6c0ff8b550b36007e0618025010500161688007063614fc00f866b0d3e1a6434e800501861e4c98d82e120ee095c0888fbb00560f2409780d1087e025c02f81368057187c01d8462800b0c6c186801f0d3a1a6429f82d105c2095c7038e0b019636a47dd831b061a07bc002401fa0fe0c6c168800701861e4c98d8155015a048c24b81110732326a009c075073e007c168802b00620e6c05080131c3600bc1ce809e814301d41cf839d003e00bc015803105a20c6c0638e1b013f037418b4075863601d204bc0071ef6099a03fc18f0afe080a03ac07f02120cbc925806d015a01d416885bd0ca23fec4f9407f82120cbc925806d015a01d400380c3016a0b4446484c70f2e001c836407585a22e7406b830e804719ec2c2802280af1a5c23d84d6807f07f40fc8ee6807b3914180403780ae048c6d34001995e00dc6b58001000e316c03a8d25007a41dc5c5403d800201fc6bc4037800235e403f803d1ade2e2c53980011af200dc354882d0cd220843e988290ec6208c378800703fe316c582829f1f5a08ac1a38205174e0c6c29f8d49061a28441ee812905d20834677823b1a4900f65c5803d0ba235dc53980011af200dc0ff8213160900f618d8001000e316c539803712863ad48dd81ff05a2080404781fb160a372472a829f0a0e45cc00a82c4800300f434a84a5000e00fc2828d7714e6140c692803d18b60aac0008d6b0ba6025c5c58323205245ca04bc03f0a06349453982ab0a0a1a1447c8d750bf23ed45fb403f807a1a5401f83290a1100fe539800718b600f417d8d77055600dc194902922dd00f601e803f0bba027c04b8b8a813f35ac1908c5b0002130c692403f807a35ac6b786df012e2e2c787885b0c7a23e46a48d25007e1e0204bca731ade082c17180da807b35bc539803d1aee1b7c30685d71efe02e47a18b8b1a920ef415d403d94e635bc01e8d631e1e037a01ec63714e600dc2ad81ff160a18141518641102600f493c84ff18b60b141a08e9b1d320fcc2308b1311f100f66b78d49014235d201bc0371af213bc27884e91a4a358c6418d48806f29cc26e8943000e316c06c8b8b006e35ac0008d25007a352404f8d7705f635bc824820b100a025c3fc8b05115a33bc1948348813f00dc6b5803d1a9213946b186370652027a01ec00718b600040668d24806f00dc69284eb09c2358c2648d48806f29cc26e800718b603645c580cd1a9213946b186e1002a00dc6bb8d6f007a35d206cc4dd12863c3c34c83231ac61adc27584e50da21b6469282d71a910006000807580ea35e2000ccaf000229cc06c80e101ca1f3c285871d1ae903963c084ff1a91038636f82fb251a35bc06fcb8b0416036e194804280eb11ac508834300ea056c3528cfb10463e442fd8d7480eb13b4354882b0be601d206cc001090223e422c891a800312040008d7901b211ac07940d99aee00046bc860101b228441a1807881b300042358d78800335dc5398d750af60aac06c86010902036c47c86e117ee1894582921b0b1e00044008621045d)))) (q (q (ReplayFast.packedGroup 6 0xc0458093017a0032001c003001f001c007805300b200ac02080270056011401886bf0d0a024c02d80951e0d00ae29f804f00b2011c015803d11f20cec067800f023629b40b088330f1a1e641b9803b0a5a00cc0508038807b0d7c067800f0102009c01e811b004e01840ff830280c30cec6668096807b01e4162821e8057338c0078079005a091c018400f809e0014000803d03fe0c0c01380cf001e024c045804701760102007c03d03fe0c0c007805911f2009c015806906760fc49ba811b034a05844198046801f0d7c0078ce300b900f602c807d00c20054181802d00b60a7c0228069004e018c01e4061805a01a402c807d11f2009c022805b0d0a0fcc23c879927fa019403040638a42000201ec06f2441009e01380630019009e01885ff018d007e1b28de0803b2d5c6ac4013806e007c00980071bf6007200fc0131bf6048c01e4013824613dc4b084610026166c1ad401382460c0427c83c70246258427b801301861a6c00f8e570aa9007e091860d1de22e1c36a847520ee13542688027003d030e09184f7170e25847698ed90c6a112205ec8570061020601580810c0e033400640818a7a0142015c51d000214ec02c802b0d82011402d802d0d0a11e4032c53f019d00ae29e80510a3a019400086c10a7607fc18183f10fb200ac0228081006100ae000853b008a11bc29b853d00a20194360851d017a003406180cd00563392066c60b018f07fc01640c3808a1a1402c804b0abe14fc0ff80cf1b9e00b205ec0450d0a016402586070582157c29f80cf0e7d0196027833b00b1018e2fd80308077018c03282ab007502ee0b48096817301440208091005902d602585410099017e28f852300bd00461fc801081670fec00840af87fa0042054c4e50021029e275801081430cec37e409f802e02a2005c0170015025e361904680f7013c03d8235066e025600280ce812701042928000801b00346c9408f801a02ca030c00d00c102360068260811700341044087801a0472042c00d024d01fe00680e280fb0034129407b801a097a03cc00d059101de006905c80eb00343d9406f801a3aaa034c00d1b8501960068c3680c70034685405f801a33d202dc00d150901660068c7680a700346ce4051801a3432027c00d182501360068d5e809700346c34047801a2e7a022c00d1a8101060068a2c807700345304039801a29a2019c00d1a7900c60068d9a805b0034592402b875a0042014c4e10021009609181f90569008e0169080804304947299053009d007e09a84cf06cd006e1d8801080330d946ef4011803e004400c86e10652141435b8695197d00660028007184a00840088695094a006400d8cbd0d06297c5ad8cc7055618047da8bc08037006c0088b37002e01a40ff8cc711f232645698685213637ca00dccb506d200840088b3713ba006c65e801703fe02a46638ad3015e03541948e8a8037075400d852b14be004434a8b370046240c334808a8033006447c4023894a331a010c01f197d006e1a1801a803f16840028a5f16b6082c00280db0021006e0038c24803300dc008400d800e00140064011800a004200bc00700de005c0ff86df0bae183405c80411e860c5c76b801906523cb45cc4019802e07fc2eb8edd1bb60ca48ce401783fe175c36f860d0cb23dfc05c80410072411400b83290ce219b435d8db30b3e4a544658007009a0254742835f06fa12c4015811125ba239c4b680150125004e00a87a4800b0c6c714801b00260014102801914be001c00f85df03fe332424888290ec608ac569829f1849007e34e82d1003601b405680050026079c48485b10cfe395400f8ca5040a006452f8007004202342e880af04563324310868b1c2d008600f8019000a07fc65e8ca519922f643458230803f006c00c801305a2001c00f81ff0bbe07e40fe806d0b6202b470d80c30435007e947801b000a0b4400f821b00a2079c40b80c700fd007e52f8007010a021c06188c311b62244012829f0051006e5d3853f05a2004c00c80210076232434e830f0392006c003879306c64c6c14880ad00f637242f18459003d008694780050032048c28387470511006e00c801305a2001c17081ff00a2177c2f181f90d3a232418780f50186031c01980631032190c2e7401985a2001c34c801903fe006c18780c300b20b4434c82e100360c3c003831301ea0724004800514be050480c8551059a3db4a0088608037006403680ad002610340fc82d105c201440ff8699000a001c00d86d70db2496c36f86ad02ca045c2ee85b11c36034c1bf82890aa20b3424a817c8037006403680ad000a07fc65e82d10d32004c52f80070042032c70380350b62331c33f921700461b6c30b826511de268c61280450036274a011c005003201b4056802105a20b840658e070d32001c01a82cb198e07fc65e8a5f15021b7428e81a11346017a010c69905a2001c01093f50621008634c80210d6d006600c8013000e19541624019800a001c0238005000e00c434c801305a20b8c00c831320e2205c146840d0b4216e41b18eed22ea45b40d69171096604c200cc023000a2a2c81f800700621e4c98d80ad00321a6400982d1060a07243fd800914a60a448a681e100a6012c3ae8ffe809745d4171916d12ca012c6e6838922d5014e2578012808f0f5c05740318046) (q (ReplayFast.packedGroup 5 0x3605480190f7600fc000802f02fe0032012c0031ffa3e8400d802317da006411680a911f224143e7850b123e3fe40fe87cb0fda1f243ec801f17321a5403680ad07921d243d5861710d200945e48101000202a400c800d81320032012c003023648ac356815e8047000c00f8b991ffa006411680131f42029c00d84ff234601543a483cf08f6015c40681390aa9007e00185a1003e177436f881b00063ff400c803717da08b4054857911f23e8400d846d0916111c3e7401f80063ff401b84351f420cd400d91b100e6469a00cc003003e0064003825117da00dc28285091f421a540148335062e46b200fc003000e006412885050a121a54036835f003d008620f8a78803f3d948cc80b3015e4654039919280333c3c0014015854631d2007ca6f0a8229d2006c551000e00147d08bc917da08b405382870a8242f43e581690fda15945d9400b80d625ba001c00d03fe0034001800f0026002c00c8015005a0164026805b0082012c14f80a902550066007800d0476007c0428003058a01e400580870126014401680530082024400c8da0803f000c1628079001602e400f400b801e0034001853b00162fac2508d8300f20b1402481530b3a08fc0b6400d8042003c0198001004a017c01c800d004e028c0278031074e0cec4514021801e004c0198001016a009402f86c10006008c006868300ea0014010808f010e0fb4026870d08e600ac25a4033806600ec37280a5001d00ce012803b0dca003c2998003000a0d7c02e89190042004c0198023007a11dc064924b2186048c1b290311fae0634020403d9e0a003a01dc025001e012401d4025801e004c0128001016a15440118003000a048c1dd803306be492c8e5402b8152012a012c02b08b200f430b8003001e14e4009804502ca0e9404e80248057000c0154045804600cc2f191cc807b00f400180870126003c006812304720e9c4518030807b00f4024800e807b00f40008033001e004c05a855100060014122835f00de456a01ec8e3001d00ae002835e8047008c0168027001e028c01e8003006600141af804511c628542308047005614ec3ca4047801e00ac40f80a303f2238c1ea8031057a3c2c05b9098808b009c007880f03f2239480a403d801e004c0464023801e004c046800f004e049412484a10a760f5400280230cea0a543ca85e280470034007853b0006207472983a7148e058401885e70fee4dd403d4021801e1284092880f0a76008452381ab1cee02fc04d802306c100ee01c8003011601fc049800f007641dc067403b800601a4006868300ee48ba01cc00300b100ce00180948057077c0fe9234804f) (ReplayFast.packedGroup 4 0x1c2005c001044a0024288800d00da001c005919d1006022453c400b800200342d0822500121444007831700163c7a007c51100da001c00085a1044a0024006800f233e467400a85dd00423eac04440159b0a000a007c0030b423614319400b801a1684422919c8003000400180cb0182031400680190aaa005400b851123360074007869709fe4664005811b1b66127426880670035002e00e80cb0a22003400c85552336005c00a92dd21de002c85b401d802e010a005c003001a006400784ff2332157c00540178006030400c803508d1003e007820b00390056001801524f2032c00c8555001a0d7c00b919a80374c6c8c980af1ec9005e00184ff001a466400c90ef0abe2e4a00ac0cb0032155400680150a22466a006c007001900564de8b92801b00140018347147e003403680150d2a0f6c04f81ff0ba615fc36b81fb0402020c742859f208a3b9c1c985c4802b000c00680171f56000c00c822d006e3e8451f806d014e00541ec800300121d5c11484ff066a0c5c8b64015801a07fc001800d002e28fc1628ff9002a3d72006c003006e000c7fe8fa10036008c5f68019045a02a447c89050f9e142c48f8ff90f961fb43e487d9003e2e6401a806d015a00948d391a30d5a009c30b922b001a2f22013c003003e2e6401a801908c1))) (q (ReplayFast.packedGroup 2 0x448cc9195233a02ac83c82d505ba0622000c0030002002c0068511001e464c21d80350d2a01b4056800700321f1c23087bb0012004c2e984d90afe09d416340138006003400c803508c211047e88423002601b47b2812f04920ce2004c51100da0004006808908760022007c0030a2200340368f65015e) (q (ReplayFast.packedGroup 1 0x144400680072326000c01a800d00da3d940568019119611840589195087a02cc8cc8d5d2339001e0018001001600d4288800d00da3d940568019015e) (ReplayFast.packedGroup 0 0x60ca400280010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40532 : (runProg 6 (evenMask 217) (s40532,get4 s40532 0) p40532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h100 h103 h104 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s40532 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,Z7065,(R u1 Z4 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5021 u109 109),(R Z7851 u52 52),(R u90 (R u82 Z910 82) 90)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5573 u93 93) u117 117),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u62 Z2783 62),Z6128,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4182 u84 84),(R (R Z7255 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5190 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z5657 u100 100),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6472,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4490 u100 100),(R Z7468 u80 80),(R u65 Z430 65)⟩,⟨Z1378,(R (R Z5288 u109 109) u117 117),Z1378,Z1378⟩,⟨(R u76 Z2281 76),(R Z5743 u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3335,Z6725,Z3335,Z3335⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4931,Z7712,(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5480 u63 63) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u121 Z2541 121),(R (R Z5846 u63 63) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z6866,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,Z7120,(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z5046 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5595 u100 100),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨Z2831,Z6212,Z2831,Z2831⟩⟩,⟨⟨Z294,Z4320,(R Z7303 u80 80),Z294⟩,⟨Z1194,(R Z5225 u93 93),Z1194,Z1194⟩,⟨(R Z2186 u122 122),(R Z5677 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3071,(R Z6528 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z481 76),(R Z4590 u109 109),(R Z7591 u28 28),(R u76 Z481 76)⟩,⟨Z1427,Z5310,Z1427,Z1427⟩,⟨(R u62 Z2354 62),(R Z5765 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,Z6751,Z3382,Z3382⟩⟩,⟨⟨Z696,(R Z4966 u93 93),(R Z7741 u28 28),Z696⟩,⟨(R u65 Z1703 65),(R (R Z5509 u93 93) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z5886,Z2613,Z2613⟩,⟨Z3620,Z6920,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7152,(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),(R (R Z5102 u84 84) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1963 104),Z5612,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),Z6284,(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4374 u93 93) u100 100),(R Z7361 u28 28),(R u71 Z321 71)⟩,⟨Z1228,(R Z5243 u117 117),Z1228,Z1228⟩,⟨Z2224,(R (R Z5703 u100 100) u117 117),Z2224,Z2224⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6592,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7616 u52 52),(R u76 Z574 76)⟩,⟨(R u62 Z1515 62),Z5433,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2402,(R (R Z5788 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3443,(R Z6787 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),Z4985,(R (R Z7768 u28 28) u52 52),(R u7 Z725 7)⟩,⟨Z1755,(R (R (R (R Z5531 u63 63) u93 93) u100 100) u127 127),Z1755,Z1755⟩,⟨Z2658,(R Z5992 u28 28),Z2658,Z2658⟩,⟨Z3672,Z6964,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4092 u109 109),(R Z7195 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z1115 82),(R Z5146 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z5635,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u57 Z2942 57),(R Z6409 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4428,(R (R Z7421 u52 52) u80 80),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5265,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2244,Z5723,Z2244,Z2244⟩,⟨(R u126 Z3302 126),(R Z6668 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z599,(R Z4712 u117 117),Z7667,Z599⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5456 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2467,(R (R Z5819 u109 109) u117 117),Z2467,Z2467⟩,⟨Z3509,Z6833,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z823 1),Z5003,Z7802,(R u1 Z823 1)⟩,⟨Z1787,(R Z5548 u93 93),Z1787,Z1787⟩,⟨(R (R Z2717 u84 84) u100 100),Z6059,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3739,Z7016,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R Z7075 u80 80),(R u1 Z12 1)⟩,⟨Z922,(R Z5029 u109 109),Z922,Z922⟩,⟨Z1874,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1874,Z1874⟩,⟨(R u62 Z2790 62),Z6156,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4200 u93 93),Z7268,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z5209,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,(R (R (R Z5662 u63 63) u100 100) u127 127),Z2151,Z2151⟩,⟨(R u57 Z3020 57),Z6492,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z4512 u63 63) u100 100) u127 127),(R Z7473 u80 80),(R (R Z461 u12 12) u26 26)⟩,⟨Z1386,Z5293,Z1386,Z1386⟩,⟨Z2297,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2297,Z2297⟩,⟨Z3351,(R Z6733 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z655,Z4935,Z7717,Z655⟩,⟨(R u1 Z1663 1),(R Z5485 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z5857 u117 117),Z2560,Z2560⟩,⟨Z3579,(R Z6879 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R Z7129 u28 28),(R u65 Z29 65)⟩,⟨Z976,(R (R (R Z5053 u63 63) u117 117) u127 127),Z976,Z976⟩,⟨Z1934,Z5599,Z1934,Z1934⟩,⟨(R Z2849 u63 63),Z6232,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z298,Z4334,(R Z7330 u52 52),Z298⟩,⟨Z1199,(R Z5229 u93 93),Z1199,Z1199⟩,⟨Z2194,(R (R (R Z5683 u100 100) u109 109) u117 117),Z2194,Z2194⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6539 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z493,Z4603,(R Z7596 u28 28),Z493⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5419 u93 93) u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2362 62),(R Z5770 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,Z6760,Z3388,Z3388⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4971 u93 93) u109 109),(R Z7747 u28 28),(R Z703 u94 94)⟩,⟨Z1714,(R Z5514 u93 93),Z1714,Z1714⟩,⟨(R Z2634 u52 52),Z5918,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3644,Z6928,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3967,Z7157,(R u65 Z65 65)⟩,⟨Z1076,(R (R Z5110 u84 84) u93 93),Z1076,Z1076⟩,⟨Z1969,(R Z5617 u109 109),Z1969,Z1969⟩,⟨(R u104 Z2914 104),(R Z6304 u80 80),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4405 u93 93) u117 117),Z7367,(R u71 Z328 71)⟩,⟨Z1232,(R Z5247 u100 100),Z1232,Z1232⟩,⟨Z2232,(R (R (R Z5707 u63 63) u100 100) u127 127),Z2232,Z2232⟩,⟨(R u62 Z3191 62),Z6608,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4670 u63 63) u127 127),(R Z7628 u52 52),(R u76 Z581 76)⟩,⟨Z1554,(R (R Z5442 u63 63) u127 127),Z1554,Z1554⟩,⟨(R Z2425 u63 63),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3452,(R Z6792 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4990 u63 63) u127 127),Z7778,(R u71 Z748 71)⟩,⟨(R Z1759 u100 100),(R Z5535 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2662,Z6008,Z2662,Z2662⟩,⟨Z3707,Z6984,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,(R Z4108 u117 117),Z7219,Z141⟩,⟨Z1129,(R Z5155 u84 84),Z1129,Z1129⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5643 u117 117),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u57 Z2948 57),Z6420,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,Z4434,(R Z7436 u80 80),Z387⟩,⟨Z1355,(R Z5269 u109 109),Z1355,Z1355⟩,⟨Z2250,(R (R Z5728 u109 109) u117 117),Z2250,Z2250⟩,⟨(R u126 Z3306 126),(R Z6704 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z609,(R (R Z4728 u63 63) u127 127),(R Z7688 u28 28),Z609⟩,⟨Z1606,Z5461,Z1606,Z1606⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5825 u109 109),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3521,(R Z6841 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5007,(R Z7817 u52 52),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1791,(R Z5556 u93 93),Z1791,Z1791⟩,⟨Z2726,Z6072,Z2726,Z2726⟩,⟨Z3757,(R Z7032 u52 52),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R Z7097 u28 28),(R u1 Z16 1)⟩,⟨Z938,(R (R (R Z5035 u63 63) u109 109) u127 127),Z938,Z938⟩,⟨Z1885,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1885,Z1885⟩,⟨(R u126 Z2813 126),(R Z6176 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z267,(R Z4208 u100 100),Z7275,Z267⟩,⟨(R u71 Z1175 71),Z5215,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,(R Z5666 u100 100),Z2164,Z2164⟩,⟨(R u57 Z3033 57),Z6500,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4548,(R Z7576 u52 52),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1390,(R Z5299 u117 117),Z1390,Z1390⟩,⟨Z2308,Z5754,Z2308,Z2308⟩,⟨Z3357,Z6741,Z3357,Z3357⟩⟩,⟨⟨Z660,(R Z4954 u100 100),(R Z7730 u52 52),Z660⟩,⟨(R u1 Z1675 1),Z5492,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2584 u18 18) u52 52),(R (R Z5861 u63 63) u127 127),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3609,Z6892,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,Z7138,(R u65 Z33 65)⟩,⟨Z1023,(R Z5062 u84 84),Z1023,Z1023⟩,⟨(R Z1950 u40 40),Z5603,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6248,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4348,Z7339,(R u7 Z309 7)⟩,⟨Z1205,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1205,Z1205⟩,⟨Z2206,(R (R Z5689 u100 100) u117 117),Z2206,Z2206⟩,⟨Z3117,(R Z6556 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4618 u63 63) u127 127),Z7604,(R Z518 u12 12)⟩,⟨Z1461,(R (R Z5423 u93 93) u109 109),Z1461,Z1461⟩,⟨(R u62 Z2368 62),(R Z5775 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3415,Z6772,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z710 7),(R Z4977 u93 93),(R (R Z7752 u28 28) u52 52),(R u7 Z710 7)⟩,⟨Z1726,(R Z5519 u93 93),Z1726,Z1726⟩,⟨Z2643,Z5956,Z2643,Z2643⟩,⟨Z3651,(R (R Z6936 u28 28) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4069,(R Z7168 u52 52),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1086,(R Z5117 u84 84),Z1086,Z1086⟩,⟨(R u7 Z1993 7),(R (R Z5624 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u104 Z2921 104),(R Z6320 u80 80),(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4416 u93 93),Z7377,(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5256 u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2236,Z5712,Z2236,Z2236⟩,⟨(R u126 Z3195 126),Z6628,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4686,(R Z7645 u28 28),(R u76 Z588 76)⟩,⟨Z1565,(R (R Z5446 u100 100) u109 109),Z1565,Z1565⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z5800,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3471,Z6812,Z3471,Z3471⟩⟩,⟨⟨Z761,(R (R Z4994 u100 100) u109 109),Z7783,Z761⟩,⟨Z1763,(R Z5539 u93 93),Z1763,Z1763⟩,⟨Z2693,Z6028,Z2693,Z2693⟩,⟨Z3713,(R Z6992 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4132 u84 84),(R Z7238 u28 28),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),(R (R Z5170 u84 84) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),Z6440,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4456 u117 117),(R (R Z7445 u28 28) u80 80),(R u1 Z402 1)⟩,⟨Z1361,Z5274,Z1361,Z1361⟩,⟨Z2259,Z5732,Z2259,Z2259⟩,⟨Z3319,Z6714,Z3319,Z3319⟩⟩,⟨⟨Z621,Z4922,(R Z7694 u28 28),Z621⟩,⟨Z1620,Z5466,Z1620,Z1620⟩,⟨(R u104 Z2491 104),(R (R Z5832 u109 109) u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3528,(R Z6847 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),Z5012,Z7822,(R u65 Z851 65)⟩,⟨(R Z1815 u100 100),(R (R Z5560 u93 93) u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2735,Z6092,Z2735,Z2735⟩,⟨Z3761,Z7049,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7105 u52 52),(R u65 Z20 65)⟩,⟨Z943,Z5040,Z943,Z943⟩,⟨Z1895,(R Z5589 u100 100),Z1895,Z1895⟩,⟨Z2825,(R Z6196 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z271,(R (R Z4252 u63 63) u127 127),(R Z7295 u80 80),Z271⟩,⟨Z1184,(R (R Z5221 u63 63) u127 127),Z1184,Z1184⟩,⟨Z2177,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2177,Z2177⟩,⟨(R u121 Z3048 121),Z6517,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4570,Z7581,(R u76 Z477 76)⟩,⟨(R u90 Z1421 90),(R Z5303 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2318,Z5759,Z2318,Z2318⟩,⟨Z3375,(R Z6746 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z675,(R Z4958 u109 109),(R Z7737 u28 28),Z675⟩,⟨(R u65 Z1695 65),(R (R Z5502 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u82 Z2599 82),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3615,Z6898,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,Z7148,(R u1 Z37 1)⟩,⟨Z1044,(R Z5071 u84 84),Z1044,Z1044⟩,⟨(R u104 Z1954 104),(R (R Z5607 u63 63) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2882,Z6264,Z2882,Z2882⟩⟩,⟨⟨(R u7 Z317 7),Z4362,(R Z7354 u28 28),(R u7 Z317 7)⟩,⟨Z1212,Z5238,Z1212,Z1212⟩,⟨Z2217,(R Z5695 u100 100),Z2217,Z2217⟩,⟨(R Z3121 u122 122),Z6572,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4633 u109 109) u117 117),Z7611,(R u76 Z526 76)⟩,⟨Z1472,(R (R Z5427 u93 93) u117 117),Z1472,Z1472⟩,⟨(R u126 Z2391 126),(R Z5784 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R (R Z6783 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),Z4981,(R Z7763 u28 28),(R u7 Z719 7)⟩,⟨Z1735,(R (R (R Z5524 u93 93) u100 100) u109 109),Z1735,Z1735⟩,⟨Z2649,(R Z5972 u80 80),Z2649,Z2649⟩,⟨Z3661,(R Z6943 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,(R Z7178 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1105,Z1105⟩,⟨(R u104 Z2070 104),(R Z5630 u109 109),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2926,(R (R Z6344 u52 52) u80 80),Z2926,Z2926⟩⟩,⟨⟨(R u7 Z340 7),(R Z4423 u100 100),Z7394,(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5261,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,(R (R Z5716 u63 63) u127 127),Z2240,Z2240⟩,⟨(R u126 Z3202 126),(R Z6648 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4702,(R (R Z7650 u28 28) u52 52),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1579 u63 63),(R Z5452 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R Z5810 u63 63) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3501,Z6823,Z3501,Z3501⟩⟩,⟨⟨(R Z780 u12 12),(R Z4999 u100 100),(R Z7796 u52 52),(R Z780 u12 12)⟩,⟨Z1770,(R (R Z5543 u93 93) u109 109),Z1770,Z1770⟩,⟨(R Z2713 u100 100),(R Z6044 u80 80),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3733,Z7006,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,(R Z4171 u84 84),(R Z7249 u28 28),Z194⟩,⟨(R u7 Z1146 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z5653 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),(R Z6456 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4470 u100 100),(R (R Z7459 u52 52) u80 80),(R u65 Z421 65)⟩,⟨Z1367,Z5282,Z1367,Z1367⟩,⟨(R u76 Z2272 76),(R Z5739 u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3323,Z6720,Z3323,Z3323⟩⟩,⟨⟨(R Z646 u93 93),Z4926,Z7706,(R Z646 u93 93)⟩,⟨Z1637,(R (R Z5472 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u57 Z2509 57),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z6857,Z3545,Z3545⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5016,(R Z7832 u52 52),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1822,(R Z5566 u93 93),Z1822,Z1822⟩,⟨(R u62 Z2774 62),Z6108,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3776,(R Z7058 u28 28),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,Z7067,(R u1 Z5 1)⟩,⟨(R (R u82 Z913 82) u84 84),Z5023,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5575 u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u62 Z2786 62),(R Z6132 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4183 u84 84),(R Z7263 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2141,(R (R Z5659 u100 100) u117 117),Z2141,Z2141⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6480,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4494 u100 100),(R Z7470 u80 80),(R u65 Z431 65)⟩,⟨Z1379,(R Z5289 u109 109),Z1379,Z1379⟩,⟨(R u76 Z2284 76),(R (R Z5746 u63 63) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3337,Z6728,Z3337,Z3337⟩⟩,⟨⟨Z652,Z4932,Z7714,Z652⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5481 u109 109),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u121 Z2542 121),(R Z5847 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,(R Z6867 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,Z7121,(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5047 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,(R Z5596 u100 100),Z1924,Z1924⟩,⟨Z2832,Z6220,Z2832,Z2832⟩⟩,⟨⟨Z295,(R Z4321 u100 100),(R Z7306 u80 80),Z295⟩,⟨Z1195,(R Z5226 u93 93),Z1195,Z1195⟩,⟨(R Z2187 u122 122),(R Z5678 u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6532,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4594,(R Z7593 u28 28),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u76 Z1430 76),(R (R Z5311 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2356 62),(R Z5766 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z6754 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4967 u93 93) u100 100),(R Z7744 u28 28),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),(R Z5510 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,Z5890,Z2626,Z2626⟩,⟨Z3632,(R Z6922 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3899,Z7154,(R u65 Z62 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5104 u84 84) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z1965 104),(R Z5613 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2910 104),(R Z6288 u52 52),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4376 u93 93) u100 100),Z7363,(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),Z5244,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2226,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),Z2226,Z2226⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6596 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7617,(R u76 Z575 76)⟩,⟨(R u62 Z1516 62),Z5434,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2406,(R Z5790 u109 109),Z2406,Z2406⟩,⟨Z3445,(R Z6789 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),Z4986,Z7769,(R u71 Z742 71)⟩,⟨Z1756,(R Z5532 u93 93),Z1756,Z1756⟩,⟨Z2659,Z5996,Z2659,Z2659⟩,⟨Z3674,(R Z6969 u52 52),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4098,(R (R Z7200 u52 52) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R Z5148 u84 84),Z1118,Z1118⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R (R Z5637 u63 63) u127 127),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u57 Z2943 57),(R Z6411 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4429,(R (R Z7424 u28 28) u80 80),(R u71 Z366 71)⟩,⟨Z1341,Z5266,Z1341,Z1341⟩,⟨Z2245,(R (R Z5724 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u126 Z3303 126),Z6672,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z603,(R Z4716 u117 117),(R Z7671 u52 52),Z603⟩,⟨(R (R Z1603 u93 93) u127 127),Z5457,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3512,(R Z6837 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z825 1),(R Z5004 u109 109),(R Z7806 u52 52),(R u1 Z825 1)⟩,⟨Z1788,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1788,Z1788⟩,⟨(R (R Z2718 u84 84) u100 100),Z6060,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3752,Z7018,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R Z7078 u80 80),(R u1 Z13 1)⟩,⟨Z926,(R Z5030 u109 109),Z926,Z926⟩,⟨Z1876,(R (R Z5581 u93 93) u117 117),Z1876,Z1876⟩,⟨(R u62 Z2792 62),Z6160,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z247,Z4201,Z7269,Z247⟩,⟨(R u71 Z1171 71),(R Z5210 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2157,(R Z5663 u100 100),Z2157,Z2157⟩,⟨(R u57 Z3021 57),(R Z6493 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4514,(R (R Z7484 u52 52) u80 80),(R Z462 u12 12)⟩,⟨Z1387,(R Z5294 u117 117),Z1387,Z1387⟩,⟨Z2299,Z5750,Z2299,Z2299⟩,⟨Z3352,Z6735,Z3352,Z3352⟩⟩,⟨⟨Z656,(R (R Z4936 u63 63) u127 127),Z7719,Z656⟩,⟨(R u1 Z1666 1),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2566,(R Z5858 u117 117),Z2566,Z2566⟩,⟨Z3589,(R Z6881 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R Z7130 u28 28),(R u65 Z30 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5055 u63 63) u127 127),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R Z1945 u40 40),(R Z5600 u109 109),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2850 u63 63),(R Z6236 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z303 7),Z4336,(R Z7333 u28 28),(R u7 Z303 7)⟩,⟨Z1200,(R (R Z5231 u93 93) u117 117),Z1200,Z1200⟩,⟨Z2196,(R (R Z5684 u100 100) u109 109),Z2196,Z2196⟩,⟨Z3105,(R Z6544 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R Z514 u12 12),(R Z4608 u117 117),Z7598,(R Z514 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5420 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2364 62),Z5771,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,(R Z6762 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4972 u93 93),(R Z7748 u28 28),(R (R Z704 u80 80) u94 94)⟩,⟨Z1720,(R Z5515 u93 93),Z1720,Z1720⟩,⟨(R Z2635 u52 52),Z5930,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3645,Z6931,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4050 u84 84),Z7160,(R u65 Z66 65)⟩,⟨Z1078,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1078,Z1078⟩,⟨Z1975,Z5618,Z1975,Z1975⟩,⟨(R u104 Z2916 104),(R Z6308 u80 80),(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4406 u93 93) u117 117),(R Z7368 u52 52),(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),(R Z5252 u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2233,(R Z5709 u109 109),Z2233,Z2233⟩,⟨(R u62 Z3192 62),Z6616,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4672 u63 63) u127 127),(R Z7630 u52 52),(R u76 Z582 76)⟩,⟨Z1555,(R Z5443 u100 100),Z1555,Z1555⟩,⟨(R Z2426 u63 63),Z5796,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3456,(R Z6808 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),(R Z4991 u100 100),Z7779,(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),(R Z5536 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2663,Z6016,Z2663,Z2663⟩,⟨Z3708,Z6985,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z157,Z4114,Z7220,Z157⟩,⟨(R u7 Z1132 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R (R Z5646 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2954 121),Z6424,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4435,(R Z7437 u80 80),(R u1 Z389 1)⟩,⟨Z1358,Z5270,Z1358,Z1358⟩,⟨Z2253,(R Z5729 u109 109),Z2253,Z2253⟩,⟨(R Z3315 u127 127),Z6708,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z615,(R (R Z4732 u63 63) u127 127),(R Z7689 u28 28),Z615⟩,⟨Z1608,(R (R Z5463 u63 63) u127 127),Z1608,Z1608⟩,⟨(R u104 Z2482 104),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3522,(R Z6844 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5008 u117 117),Z7819,(R u82 (R u65 Z845 65) 82)⟩,⟨Z1805,(R Z5557 u93 93),Z1805,Z1805⟩,⟨Z2729,Z6075,Z2729,Z2729⟩,⟨Z3758,(R Z7034 u52 52),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,Z7099,(R u1 Z17 1)⟩,⟨Z940,Z5036,Z940,Z940⟩,⟨Z1888,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1888,Z1888⟩,⟨(R u126 Z2815 126),Z6184,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z268,(R Z4240 u117 117),(R Z7276 u52 52),Z268⟩,⟨Z1177,Z5216,Z1177,Z1177⟩,⟨Z2171,(R (R Z5668 u100 100) u117 117),Z2171,Z2171⟩,⟨(R u57 Z3034 57),Z6504,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4554,Z7577,(R u76 Z470 76)⟩,⟨Z1391,Z5300,Z1391,Z1391⟩,⟨Z2310,Z5755,Z2310,Z2310⟩,⟨Z3359,Z6742,Z3359,Z3359⟩⟩,⟨⟨Z663,Z4955,(R Z7733 u28 28),Z663⟩,⟨(R u65 Z1689 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2586 u18 18) u52 52),(R (R Z5862 u63 63) u127 127),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3610,Z6893,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R Z7143 u52 52),(R u65 Z34 65)⟩,⟨Z1025,(R Z5066 u84 84),Z1025,Z1025⟩,⟨(R u104 Z1951 104),(R Z5604 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6252,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4352,(R Z7343 u28 28),(R u7 Z314 7)⟩,⟨Z1206,(R Z5235 u100 100),Z1206,Z1206⟩,⟨Z2207,(R Z5691 u100 100),Z2207,Z2207⟩,⟨(R Z3118 u122 122),(R Z6560 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z519,(R (R Z4620 u63 63) u127 127),Z7605,Z519⟩,⟨Z1469,(R Z5424 u93 93),Z1469,Z1469⟩,⟨(R u126 Z2386 126),Z5777,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z6777 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z7753 u28 28),(R u7 Z713 7)⟩,⟨Z1729,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1729,Z1729⟩,⟨Z2645,Z5960,Z2645,Z2645⟩,⟨Z3653,(R Z6937 u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R Z7170 u52 52),(R u65 Z70 65)⟩,⟨Z1090,(R (R Z5119 u84 84) u109 109),Z1090,Z1090⟩,⟨(R u7 Z1995 7),(R Z5625 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2922,(R Z6324 u80 80),Z2922,Z2922⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4418 u63 63) u93 93) u127 127),Z7379,(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2237,(R Z5713 u117 117),Z2237,Z2237⟩,⟨(R u126 Z3197 126),Z6632,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4692 u63 63) u127 127),(R Z7646 u28 28),(R u76 Z592 76)⟩,⟨Z1574,(R Z5447 u100 100),Z1574,Z1574⟩,⟨(R (R Z2449 u103 103) u109 109),(R (R Z5801 u63 63) u127 127),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3472,(R Z6816 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z772,(R Z4995 u100 100),(R Z7785 u52 52),Z772⟩,⟨(R Z1764 u100 100),(R Z5540 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2694,Z6032,Z2694,Z2694⟩,⟨Z3716,(R Z6994 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z164,(R Z4150 u84 84),Z7240,Z164⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5650,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),(R Z6444 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4462,(R (R Z7446 u28 28) u80 80),(R u1 Z405 1)⟩,⟨(R Z1363 u28 28),(R (R Z5276 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2264 u12 12),(R Z5734 u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3320,Z6715,Z3320,Z3320⟩⟩,⟨⟨Z623,(R Z4923 u93 93),(R (R Z7695 u28 28) u52 52),Z623⟩,⟨(R (R Z1628 u28 28) u64 64),Z5467,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u104 Z2497 104),(R (R Z5833 u109 109) u117 117),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3530,Z6849,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z853 65),(R Z5013 u109 109),(R Z7828 u52 52),(R u65 Z853 65)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2738,(R Z6096 u52 52),Z2738,Z2738⟩,⟨Z3762,Z7050,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,Z7106,(R u65 Z21 65)⟩,⟨Z958,(R (R Z5041 u63 63) u127 127),Z958,Z958⟩,⟨Z1897,(R Z5591 u100 100),Z1897,Z1897⟩,⟨Z2826,Z6200,Z2826,Z2826⟩⟩,⟨⟨Z284,(R Z4313 u93 93),(R (R Z7297 u28 28) u80 80),Z284⟩,⟨Z1187,(R Z5222 u93 93),Z1187,Z1187⟩,⟨Z2180,(R Z5673 u100 100),Z2180,Z2180⟩,⟨(R u121 Z3058 121),Z6519,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4576 u117 117),(R Z7588 u28 28),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5307 u117 117),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2320,(R (R Z5760 u63 63) u127 127),Z2320,Z2320⟩,⟨Z3376,Z6747,Z3376,Z3376⟩⟩,⟨⟨Z683,Z4959,(R Z7738 u28 28),Z683⟩,⟨(R u65 Z1698 65),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u82 Z2602 82),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3616,(R Z6899 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,Z7149,(R u1 Z39 1)⟩,⟨Z1046,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1046,Z1046⟩,⟨Z1957,Z5608,Z1957,Z1957⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),Z6268,(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4368 u63 63) u127 127),(R Z7358 u28 28),(R u71 Z318 71)⟩,⟨Z1217,Z5240,Z1217,Z1217⟩,⟨Z2220,(R Z5696 u100 100),Z2220,Z2220⟩,⟨(R Z3123 u122 122),Z6576,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4636 u109 109) u117 117),Z7612,(R u76 Z529 76)⟩,⟨(R u62 Z1504 62),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2393 126),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R Z6784 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),Z4982,(R (R Z7764 u28 28) u52 52),(R u7 Z720 7)⟩,⟨Z1743,(R (R Z5526 u93 93) u100 100),Z1743,Z1743⟩,⟨Z2651,Z5980,Z2651,Z2651⟩,⟨Z3663,(R (R Z6944 u52 52) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4086,Z7180,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1108 82),(R (R Z5131 u84 84) u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u104 Z2071 104),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2938 57),(R Z6348 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4424 u100 100),(R (R Z7413 u28 28) u80 80),(R u7 Z342 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5262,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2241,(R Z5717 u109 109),Z2241,Z2241⟩,⟨(R u126 Z3207 126),Z6652,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4706 u63 63) u127 127),Z7657,(R u76 Z596 76)⟩,⟨Z1585,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1585,Z1585⟩,⟨Z2454,(R Z5812 u117 117),Z2454,Z2454⟩,⟨Z3503,(R Z6827 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z782,(R Z5000 u100 100),Z7797,Z782⟩,⟨Z1771,(R Z5544 u93 93),Z1771,Z1771⟩,⟨(R Z2714 u84 84),Z6052,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3735,(R Z7007 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4172 u84 84),(R Z7250 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5187 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z5654 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z6460,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4471 u100 100),(R Z7461 u80 80),(R u65 Z422 65)⟩,⟨Z1372,Z5283,Z1372,Z1372⟩,⟨Z2274,Z5740,Z2274,Z2274⟩,⟨Z3324,(R Z6721 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z647 u109 109),Z4927,Z7708,(R Z647 u109 109)⟩,⟨Z1650,(R Z5473 u109 109),Z1650,Z1650⟩,⟨(R u57 Z2512 57),(R Z5839 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,(R Z6861 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5017 u117 117),(R Z7838 u52 52),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1827,(R (R Z5568 u93 93) u117 117),Z1827,Z1827⟩,⟨(R u62 Z2777 62),(R Z6112 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,Z7059,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R (R Z7072 u28 28) u80 80),(R u1 Z6 1)⟩,⟨Z917,(R Z5025 u117 117),Z917,Z917⟩,⟨Z1871,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1871,Z1871⟩,⟨(R u62 Z2787 62),Z6136,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4186 u63 63) u84 84) u127 127),Z7265,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,(R Z5660 u100 100),Z2145,Z2145⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6484,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4500 u100 100) u117 117),(R Z7471 u80 80),Z436⟩,⟨Z1384,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1384,Z1384⟩,⟨(R u76 Z2287 76),(R Z5747 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3339,(R Z6729 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z653,(R Z4933 u117 117),Z7715,Z653⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5482 u109 109),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u121 Z2547 121),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z6870,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R Z7126 u52 52),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R (R Z5050 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1931,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1931,Z1931⟩,⟨Z2837,Z6224,Z2837,Z2837⟩⟩,⟨⟨Z296,(R Z4324 u100 100),(R Z7322 u28 28),Z296⟩,⟨Z1197,(R (R Z5227 u93 93) u109 109),Z1197,Z1197⟩,⟨(R Z2188 u122 122),(R (R (R Z5679 u63 63) u100 100) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6536 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),Z4600,(R Z7594 u28 28),(R u90 Z485 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5312 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2358 62),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,Z6757,Z3385,Z3385⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4969 u93 93),(R Z7745 u28 28),(R (R Z701 u80 80) u94 94)⟩,⟨Z1706,(R Z5511 u93 93),Z1706,Z1706⟩,⟨Z2631,Z5902,Z2631,Z2631⟩,⟨Z3633,Z6923,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3939,Z7155,(R u65 Z63 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5105 u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 Z1966 104),Z5614,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2911,Z6292,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4392 u93 93) u109 109),Z7364,(R u71 Z325 71)⟩,⟨(R Z1230 u84 84),Z5245,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2228,(R Z5705 u100 100),Z2228,Z2228⟩,⟨(R u62 Z3181 62),Z6600,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4660 u117 117),Z7619,(R u76 Z576 76)⟩,⟨(R u62 Z1520 62),Z5436,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2408,(R (R Z5792 u109 109) u117 117),Z2408,Z2408⟩,⟨Z3446,(R Z6790 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),(R Z4987 u117 117),Z7773,(R u71 Z745 71)⟩,⟨Z1757,(R Z5533 u93 93),Z1757,Z1757⟩,⟨Z2660,Z6000,Z2660,Z2660⟩,⟨Z3675,(R Z6972 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4100,(R Z7217 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1121 82),(R Z5150 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z5639 u117 117),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u57 Z2945 57),(R Z6412 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4431,(R Z7427 u80 80),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1352,(R (R Z5267 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2247,(R Z5725 u109 109),Z2247,Z2247⟩,⟨(R u126 Z3304 126),(R Z6696 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z605,(R (R (R Z4720 u63 63) u117 117) u127 127),Z7672,Z605⟩,⟨(R Z1604 u127 127),Z5458,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2477 u64 64),(R Z5823 u109 109),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3515,(R Z6839 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z827 1),Z5005,(R Z7813 u52 52),(R u1 Z827 1)⟩,⟨Z1789,(R Z5552 u93 93),Z1789,Z1789⟩,⟨Z2722,(R Z6064 u28 28),Z2722,Z2722⟩,⟨Z3754,(R Z7020 u52 52),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R Z7079 u80 80),(R u1 Z14 1)⟩,⟨Z928,(R (R Z5032 u109 109) u117 117),Z928,Z928⟩,⟨Z1877,(R (R Z5582 u93 93) u117 117),Z1877,Z1877⟩,⟨(R u126 Z2809 126),Z6168,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z259,Z4203,(R Z7270 u52 52),Z259⟩,⟨(R u71 Z1172 71),Z5211,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2159,(R (R Z5664 u100 100) u109 109),Z2159,Z2159⟩,⟨(R u57 Z3022 57),(R Z6496 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4530,(R (R Z7486 u52 52) u80 80),(R (R Z464 u12 12) u26 26)⟩,⟨Z1388,Z5295,Z1388,Z1388⟩,⟨Z2304,(R (R Z5752 u63 63) u127 127),Z2304,Z2304⟩,⟨Z3353,Z6737,Z3353,Z3353⟩⟩,⟨⟨Z657,(R Z4952 u93 93),(R Z7728 u52 52),Z657⟩,⟨(R u1 Z1672 1),Z5488,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u52 52),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3591,(R Z6883 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R Z7133 u28 28),(R u65 Z31 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5056 u63 63) u127 127),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R Z1948 u40 40),Z5601,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6244,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4340 u109 109),Z7334,(R u7 Z304 7)⟩,⟨Z1201,(R Z5232 u93 93),Z1201,Z1201⟩,⟨Z2198,(R (R Z5685 u100 100) u109 109),Z2198,Z2198⟩,⟨Z3114,(R Z6548 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R Z515 u12 12),Z4610,Z7601,(R Z515 u12 12)⟩,⟨Z1450,(R Z5421 u93 93),Z1450,Z1450⟩,⟨(R u62 Z2365 62),Z5772,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3412,(R Z6764 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z705,(R Z4973 u93 93),(R Z7750 u28 28),Z705⟩,⟨Z1723,(R (R Z5517 u93 93) u117 117),Z1723,Z1723⟩,⟨(R Z2637 u52 52),Z5942,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3647,(R Z6933 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4056,(R Z7161 u52 52),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1079,(R (R Z5112 u84 84) u93 93),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z5621 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2917,(R (R Z6312 u28 28) u80 80),Z2917,Z2917⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4408 u93 93) u117 117),Z7369,(R (R u71 Z333 71) u103 103)⟩,⟨(R Z1234 u84 84),(R (R Z5254 u100 100) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2234,Z5710,Z2234,Z2234⟩,⟨(R u62 Z3193 62),Z6620,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z586 76),Z4674,(R Z7633 u28 28),(R u76 Z586 76)⟩,⟨Z1558,(R Z5444 u100 100),Z1558,Z1558⟩,⟨(R Z2427 u63 63),(R Z5798 u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3469,Z6810,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),(R Z4992 u100 100),(R Z7780 u52 52),(R u71 Z751 71)⟩,⟨(R Z1761 u100 100),(R Z5537 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2664,Z6020,Z2664,Z2664⟩,⟨Z3710,Z6989,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z160,Z4116,(R Z7225 u52 52),Z160⟩,⟨(R u7 Z1135 7),(R Z5158 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z5647 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z6428,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4440 u109 109),(R (R Z7442 u52 52) u80 80),(R u1 Z392 1)⟩,⟨Z1359,Z5271,Z1359,Z1359⟩,⟨Z2254,(R Z5730 u109 109),Z2254,Z2254⟩,⟨Z3317,(R Z6712 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z618,(R Z4912 u84 84),(R Z7690 u28 28),Z618⟩,⟨Z1609,Z5464,Z1609,Z1609⟩,⟨(R u104 Z2485 104),(R (R Z5828 u109 109) u117 117),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3524,(R Z6845 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5010,Z7820,(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5558 u63 63) u93 93) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2731,Z6076,Z2731,Z2731⟩,⟨Z3759,Z7045,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,Z7100,(R u1 Z18 1)⟩,⟨Z941,Z5037,Z941,Z941⟩,⟨Z1893,(R Z5587 u100 100),Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z6188,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,Z4244,(R Z7288 u52 52),Z269⟩,⟨Z1182,(R Z5218 u117 117),Z1182,Z1182⟩,⟨Z2173,(R Z5669 u100 100),Z2173,Z2173⟩,⟨(R u121 Z3046 121),Z6508,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4560 u109 109),(R Z7578 u28 28),(R u90 Z472 90)⟩,⟨Z1392,Z5301,Z1392,Z1392⟩,⟨Z2313,(R Z5757 u117 117),Z2313,Z2313⟩,⟨Z3372,Z6744,Z3372,Z3372⟩⟩,⟨⟨Z666,Z4956,(R Z7734 u28 28),Z666⟩,⟨(R u65 Z1692 65),(R Z5495 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u82 Z2590 82),(R (R Z5868 u63 63) u127 127),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3613,Z6894,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z7145,Z35⟩,⟨Z1032,(R Z5068 u84 84),Z1032,Z1032⟩,⟨(R u104 Z1952 104),Z5605,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6256 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4356 u117 117),Z7346,(R u7 Z315 7)⟩,⟨Z1207,Z5236,Z1207,Z1207⟩,⟨Z2210,(R (R (R Z5692 u63 63) u100 100) u127 127),Z2210,Z2210⟩,⟨(R Z3119 u122 122),(R (R Z6564 u28 28) u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4624 u109 109),Z7609,(R u76 Z523 76)⟩,⟨Z1470,(R Z5425 u93 93),Z1470,Z1470⟩,⟨(R u126 Z2388 126),(R (R Z5778 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z6780 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),(R Z4979 u100 100),(R Z7756 u28 28),(R u7 Z714 7)⟩,⟨Z1732,(R (R Z5522 u93 93) u100 100),Z1732,Z1732⟩,⟨Z2646,Z5964,Z2646,Z2646⟩,⟨Z3656,(R Z6939 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4076 u100 100),(R Z7172 u52 52),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1098 u18 18),(R Z5120 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1996 7),(R Z5626 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2923 104),(R Z6328 u80 80),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4420 u63 63) u93 93) u127 127),Z7384,(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5258,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2238,Z5714,Z2238,Z2238⟩,⟨(R u126 Z3198 126),Z6640,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4696 u117 117),(R Z7648 u28 28),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1577 u63 63),(R Z5448 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z5803 u117 117),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3498,Z6818,Z3498,Z3498⟩⟩,⟨⟨Z774,(R Z4996 u100 100),(R Z7792 u52 52),Z774⟩,⟨Z1765,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1765,Z1765⟩,⟨Z2697,Z6036,Z2697,Z2697⟩,⟨Z3719,(R (R Z6999 u28 28) u52 52),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4154 u84 84),Z7241,(R Z166 u12 12)⟩,⟨(R u7 Z1143 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R (R Z5651 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2959 121),Z6448,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4467 u63 63) u127 127),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),Z5278,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2267 u12 12),Z5736,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3321,(R Z6716 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z625,Z4924,(R Z7696 u28 28),Z625⟩,⟨(R (R Z1629 u28 28) u64 64),Z5470,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2503 u80 80),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3531,(R Z6854 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),Z5014,(R Z7830 u52 52),(R u65 Z854 65)⟩,⟨(R Z1817 u103 103),(R (R Z5564 u93 93) u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2740,Z6100,Z2740,Z2740⟩,⟨Z3763,(R Z7051 u52 52),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,Z7110,(R u65 Z22 65)⟩,⟨Z961,(R Z5043 u117 117),Z961,Z961⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5592 u100 100),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2828,Z6204,Z2828,Z2828⟩⟩,⟨⟨Z292,(R Z4316 u93 93),(R Z7298 u80 80),Z292⟩,⟨Z1191,(R (R Z5223 u93 93) u100 100),Z1191,Z1191⟩,⟨(R Z2183 u122 122),(R Z5674 u100 100),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3059 121),Z6520,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4582,(R Z7589 u28 28),(R u76 Z479 76)⟩,⟨(R u90 Z1424 90),(R Z5308 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2348,(R Z5761 u109 109),Z2348,Z2348⟩,⟨Z3378,Z6748,Z3378,Z3378⟩⟩,⟨⟨Z685,Z4960,(R (R Z7739 u28 28) u52 52),Z685⟩,⟨(R u65 Z1700 65),(R (R Z5507 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u82 Z2605 82),(R (R Z5872 u63 63) u127 127),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3618,Z6909,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R Z7150 u52 52),(R u1 Z40 1)⟩,⟨Z1047,(R Z5096 u84 84),Z1047,Z1047⟩,⟨(R u104 Z1961 104),Z5610,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6272,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4369 u93 93),(R Z7359 u28 28),(R u71 Z319 71)⟩,⟨Z1223,Z5241,Z1223,Z1223⟩,⟨Z2222,(R (R (R Z5697 u63 63) u100 100) u127 127),Z2222,Z2222⟩,⟨Z3124,Z6580,Z3124,Z3124⟩⟩,⟨⟨Z535,(R Z4642 u109 109),Z7614,Z535⟩,⟨(R u62 Z1509 62),(R Z5431 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2394 126),Z5786,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z6785 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R Z4983 u109 109),(R (R Z7766 u28 28) u52 52),(R u7 Z722 7)⟩,⟨Z1744,(R (R Z5529 u93 93) u100 100),Z1744,Z1744⟩,⟨Z2655,Z5984,Z2655,Z2655⟩,⟨Z3668,(R Z6961 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4088,Z7181,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1109 82),(R (R Z5136 u84 84) u100 100),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u104 Z2072 104),Z5632,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2939 57),Z6404,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4425,(R Z7415 u80 80),(R u71 Z361 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5263,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2242,Z5718,Z2242,Z2242⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6660,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4707 u63 63) u127 127),(R Z7658 u52 52),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1600 u93 93),Z5454,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2458,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2458,Z2458⟩,⟨Z3505,(R Z6829 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5001 u63 63) u100 100) u127 127),Z7800,(R Z783 u12 12)⟩,⟨Z1773,(R Z5545 u93 93),Z1773,Z1773⟩,⟨(R (R Z2715 u84 84) u100 100),Z6056,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3737,Z7009,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4176 u84 84) u117 117),(R Z7253 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R (R Z5655 u100 100) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z6464,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4478 u100 100),(R Z7465 u80 80),(R u65 Z424 65)⟩,⟨Z1373,(R (R Z5284 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u76 Z2275 76),Z5741,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3326,Z6723,Z3326,Z3326⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4928,Z7709,(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5474,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u57 Z2518 57),Z5840,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z6863,Z3547,Z3547⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5019,(R Z7842 u52 52),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1833,(R Z5569 u93 93),Z1833,Z1833⟩,⟨(R u62 Z2780 62),Z6120,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3780,Z7060,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R Z7073 u80 80),(R u1 Z7 1)⟩,⟨Z919,(R (R Z5028 u63 63) u127 127),Z919,Z919⟩,⟨Z1873,(R (R Z5577 u93 93) u117 117),Z1873,Z1873⟩,⟨(R u62 Z2789 62),Z6148,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7266,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5208 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2147,(R Z5661 u100 100),Z2147,Z2147⟩,⟨Z3018,(R Z6488 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z440,(R (R (R Z4510 u63 63) u100 100) u127 127),(R (R Z7472 u52 52) u80 80),Z440⟩,⟨Z1385,Z5292,Z1385,Z1385⟩,⟨(R Z2289 u100 100),(R Z5748 u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3341,Z6731,Z3341,Z3341⟩⟩,⟨⟨Z654,Z4934,(R Z7716 u52 52),Z654⟩,⟨Z1659,(R (R Z5484 u109 109) u117 117),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R (R Z5852 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z6872 u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R Z7128 u28 28),(R u65 Z28 65)⟩,⟨Z969,(R Z5052 u117 117),Z969,Z969⟩,⟨Z1933,Z5598,Z1933,Z1933⟩,⟨Z2848,(R Z6228 u52 52),Z2848,Z2848⟩⟩,⟨⟨Z297,Z4332,Z7325,Z297⟩,⟨Z1198,(R Z5228 u93 93),Z1198,Z1198⟩,⟨Z2189,(R (R Z5681 u100 100) u109 109),Z2189,Z2189⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6537 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),Z4602,(R (R Z7595 u28 28) u52 52),(R u90 Z486 90)⟩,⟨(R u90 Z1433 90),(R Z5418 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2360 62),Z5768,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,Z6758,Z3386,Z3386⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4970 u93 93),(R (R Z7746 u28 28) u52 52),(R (R Z702 u80 80) u94 94)⟩,⟨Z1712,(R (R Z5513 u93 93) u109 109),Z1712,Z1712⟩,⟨Z2632,Z5906,Z2632,Z2632⟩,⟨Z3642,Z6925,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3947,(R Z7156 u52 52),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1968,(R (R Z5616 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u104 Z2912 104),(R Z6300 u80 80),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4400 u93 93),Z7366,(R u71 Z327 71)⟩,⟨(R Z1231 u84 84),(R (R Z5246 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2230,(R (R (R Z5706 u63 63) u100 100) u127 127),Z2230,Z2230⟩,⟨(R u62 Z3182 62),Z6604,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z580 76),Z4666,(R Z7621 u52 52),(R u76 Z580 76)⟩,⟨Z1553,Z5437,Z1553,Z1553⟩,⟨Z2423,(R Z5794 u109 109),Z2423,Z2423⟩,⟨Z3447,(R (R Z6791 u52 52) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),Z4989,Z7776,(R u71 Z746 71)⟩,⟨Z1758,(R (R Z5534 u93 93) u109 109),Z1758,Z1758⟩,⟨Z2661,Z6004,Z2661,Z2661⟩,⟨Z3677,Z6976,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,Z7218,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5153 u84 84) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R Z5642 u63 63) u127 127),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u57 Z2947 57),Z6416,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4432,(R (R Z7432 u52 52) u80 80),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1353,Z5268,Z1353,Z1353⟩,⟨Z2248,(R Z5726 u109 109),Z2248,Z2248⟩,⟨(R u126 Z3305 126),Z6700,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z606,Z4722,(R Z7683 u52 52),Z606⟩,⟨(R (R Z1605 u93 93) u127 127),Z5459,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z5824 u109 109) u117 117),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3519,(R Z6840 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5006,(R Z7815 u52 52),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1790,(R Z5553 u93 93),Z1790,Z1790⟩,⟨Z2723,Z6068,Z2723,Z2723⟩,⟨Z3756,(R Z7025 u52 52),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R (R Z7080 u52 52) u80 80),(R u1 Z15 1)⟩,⟨Z932,(R Z5034 u109 109),Z932,Z932⟩,⟨Z1879,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1879,Z1879⟩,⟨(R u126 Z2812 126),Z6172,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z261,Z4204,Z7274,Z261⟩,⟨(R u71 Z1174 71),Z5212,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,(R Z5665 u100 100),Z2162,Z2162⟩,⟨(R u57 Z3032 57),Z6497,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4540 u117 117),(R Z7568 u28 28),(R (R Z466 u12 12) u26 26)⟩,⟨Z1389,(R (R Z5297 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2306,(R Z5753 u109 109),Z2306,Z2306⟩,⟨Z3355,(R Z6738 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z658,Z4953,Z7729,Z658⟩,⟨(R u1 Z1674 1),Z5491,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2582 u18 18) u52 52),Z5860,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3596,(R Z6891 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R (R Z7135 u28 28) u52 52),(R u65 Z32 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5060 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1949,Z5602,Z1949,Z1949⟩,⟨(R (R Z2874 u103 103) u117 117),Z6245,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z305 7),Z4344,Z7337,(R u7 Z305 7)⟩,⟨Z1203,(R Z5233 u93 93),Z1203,Z1203⟩,⟨Z2200,(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),Z2200,Z2200⟩,⟨Z3116,(R Z6553 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R Z517 u12 12),Z4614,(R Z7603 u52 52),(R Z517 u12 12)⟩,⟨Z1459,(R Z5422 u93 93),Z1459,Z1459⟩,⟨(R u62 Z2367 62),(R (R Z5773 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3413,(R Z6769 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4975 u93 93) u117 117),(R Z7751 u28 28),(R u7 Z707 7)⟩,⟨Z1724,(R Z5518 u93 93),Z1724,Z1724⟩,⟨Z2642,Z5950,Z2642,Z2642⟩,⟨Z3649,(R Z6935 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,Z7167,(R u65 Z68 65)⟩,⟨Z1080,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z1080,Z1080⟩,⟨(R u7 Z1992 7),Z5622,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u104 Z2920 104),(R Z6316 u80 80),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z334,(R Z4412 u93 93),Z7370,Z334⟩,⟨(R u57 Z1248 57),(R Z5255 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,Z5711,Z2235,Z2235⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6624 u52 52),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4680 u117 117),Z7636,(R u76 Z587 76)⟩,⟨Z1564,(R Z5445 u100 100),Z1564,Z1564⟩,⟨Z2434,Z5799,Z2434,Z2434⟩,⟨Z3470,Z6811,Z3470,Z3470⟩⟩,⟨⟨(R Z754 u80 80),(R Z4993 u100 100),Z7781,(R Z754 u80 80)⟩,⟨(R Z1762 u100 100),(R (R Z5538 u93 93) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2665,(R Z6024 u52 52),Z2665,Z2665⟩,⟨Z3712,(R Z6990 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4120 u63 63) u127 127),(R Z7228 u28 28),(R Z162 u12 12)⟩,⟨(R u7 Z1137 7),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5648 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z6436,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4444,(R (R Z7444 u28 28) u80 80),(R u1 Z398 1)⟩,⟨Z1360,(R Z5273 u117 117),Z1360,Z1360⟩,⟨Z2256,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2256,Z2256⟩,⟨Z3318,Z6713,Z3318,Z3318⟩⟩,⟨⟨Z620,(R Z4914 u84 84),(R Z7693 u28 28),Z620⟩,⟨Z1614,(R Z5465 u109 109),Z1614,Z1614⟩,⟨(R u104 Z2488 104),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3525,(R (R Z6846 u28 28) u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5011 u63 63) u127 127),(R Z7821 u52 52),(R u65 Z849 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5559 u93 93) u109 109),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2732,Z6080,Z2732,Z2732⟩,⟨Z3760,Z7046,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,Z7104,(R u65 Z19 65)⟩,⟨Z942,(R Z5038 u117 117),Z942,Z942⟩,⟨Z1894,(R Z5588 u100 100),Z1894,Z1894⟩,⟨(R u126 Z2818 126),Z6192,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,Z4248,(R Z7292 u52 52),Z270⟩,⟨Z1183,Z5219,Z1183,Z1183⟩,⟨Z2175,(R Z5670 u100 100),Z2175,Z2175⟩,⟨(R u121 Z3047 121),Z6512,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4566,Z7580,(R u90 Z476 90)⟩,⟨Z1393,(R (R Z5302 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2316,Z5758,Z2316,Z2316⟩,⟨Z3373,Z6745,Z3373,Z3373⟩⟩,⟨⟨Z667,Z4957,(R Z7735 u28 28),Z667⟩,⟨(R u65 Z1694 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u82 Z2596 82),(R Z5869 u117 117),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3614,Z6897,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z7146,(R u1 Z36 1)⟩,⟨Z1034,(R (R Z5069 u84 84) u117 117),Z1034,Z1034⟩,⟨(R u104 Z1953 104),Z5606,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2878,Z6260,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z316 7),Z4360,(R Z7353 u28 28),(R u7 Z316 7)⟩,⟨Z1210,Z5237,Z1210,Z1210⟩,⟨Z2213,(R (R Z5694 u100 100) u117 117),Z2213,Z2213⟩,⟨(R Z3120 u122 122),(R Z6568 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4632 u109 109),(R Z7610 u52 52),(R u76 Z525 76)⟩,⟨Z1471,(R Z5426 u93 93),Z1471,Z1471⟩,⟨(R u126 Z2390 126),(R Z5783 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z6782 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),Z4980,(R (R Z7757 u28 28) u52 52),(R u7 Z716 7)⟩,⟨Z1734,(R (R Z5523 u93 93) u100 100),Z1734,Z1734⟩,⟨Z2647,Z5968,Z2647,Z2647⟩,⟨Z3658,(R Z6942 u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z88,Z4082,Z7175,Z88⟩,⟨(R Z1102 u18 18),(R Z5125 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u7 Z1997 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u104 Z2924 104),(R Z6340 u80 80),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4421 u100 100),(R Z7393 u52 52),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),Z5259,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z5715,Z2239,Z2239⟩,⟨(R u126 Z3201 126),Z6644,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4700,(R Z7649 u28 28),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1578 u63 63),(R Z5451 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2452 u103 103) u127 127),Z5804,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3500,Z6822,Z3500,Z3500⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4998 u100 100) u117 117),(R Z7794 u52 52),(R Z779 u12 12)⟩,⟨Z1767,(R Z5542 u93 93),Z1767,Z1767⟩,⟨Z2703,Z6040,Z2703,Z2703⟩,⟨Z3729,Z7002,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4162 u84 84),Z7247,(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R (R Z5652 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2960 121),Z6452,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4468 u63 63) u127 127),(R Z7454 u80 80),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5281 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2269,(R (R Z5737 u63 63) u127 127),Z2269,Z2269⟩,⟨Z3322,Z6718,Z3322,Z3322⟩⟩,⟨⟨Z626,(R Z4925 u100 100),Z7705,Z626⟩,⟨(R (R Z1632 u28 28) u64 64),Z5471,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2507,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2507,Z2507⟩,⟨Z3534,Z6856,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z856 65),Z5015,Z7831,(R u65 Z856 65)⟩,⟨Z1820,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1820,Z1820⟩,⟨Z2772,Z6104,Z2772,Z2772⟩,⟨Z3775,Z7056,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R Z7116 u52 52),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z5044,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R Z5594 u100 100) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2829,Z6208,Z2829,Z2829⟩⟩,⟨⟨Z293,Z4319,(R Z7300 u80 80),Z293⟩,⟨Z1193,(R Z5224 u93 93),Z1193,Z1193⟩,⟨(R Z2185 u122 122),(R (R Z5676 u100 100) u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3060 121),Z6524,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4588 u63 63) u127 127),(R Z7590 u28 28),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u76 Z1426 76),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2351 62),(R (R Z5764 u109 109) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,(R Z6749 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z687,(R (R Z4965 u63 63) u127 127),(R Z7740 u28 28),Z687⟩,⟨(R u65 Z1701 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u122 122),Z5878,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3619,(R Z6915 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,Z7151,(R u1 Z42 1)⟩,⟨Z1049,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1049,Z1049⟩,⟨(R u104 Z1962 104),Z5611,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z6280,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4372 u93 93),(R (R Z7360 u28 28) u52 52),(R u71 Z320 71)⟩,⟨Z1224,Z5242,Z1224,Z1224⟩,⟨Z2223,(R (R (R Z5701 u63 63) u100 100) u127 127),Z2223,Z2223⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6588,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z545,(R Z4644 u109 109),Z7615,Z545⟩,⟨(R u62 Z1510 62),Z5432,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2401,(R (R Z5787 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3441,(R Z6786 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),Z4984,(R Z7767 u28 28),(R u7 Z723 7)⟩,⟨Z1746,(R (R Z5530 u93 93) u100 100),Z1746,Z1746⟩,⟨Z2656,Z5988,Z2656,Z2656⟩,⟨Z3671,Z6963,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4090 u109 109),(R Z7194 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z1114 82),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u104 Z2076 104),(R Z5634 u117 117),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2940 57),Z6408,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4427,(R Z7416 u80 80),(R u71 Z363 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5264 u117 117),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2243,Z5719,Z2243,Z2243⟩,⟨(R u126 Z3301 126),Z6664,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4708 u63 63) u127 127),(R Z7665 u52 52),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5455,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2461,(R (R Z5816 u63 63) u127 127),Z2461,Z2461⟩,⟨Z3506,Z6832,Z3506,Z3506⟩⟩,⟨⟨Z811,Z5002,(R Z7801 u52 52),Z811⟩,⟨Z1779,(R (R Z5547 u93 93) u117 117),Z1779,Z1779⟩,⟨(R (R Z2716 u84 84) u100 100),Z6057,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3738,(R Z7014 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4180 u84 84),(R Z7254 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u109 109),(R Z5656 u100 100),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6468,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4486 u100 100),(R (R Z7466 u52 52) u80 80),(R u65 Z427 65)⟩,⟨Z1375,(R Z5285 u109 109),Z1375,Z1375⟩,⟨(R u76 Z2278 76),(R (R Z5742 u63 63) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3333,Z6724,Z3333,Z3333⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4930,(R Z7710 u52 52),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1654 u94 94),Z5475,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2535 121),(R (R Z5842 u63 63) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,Z6865,Z3548,Z3548⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z5020 u63 63) u127 127),(R Z7849 u52 52),(R u90 (R u82 Z908 82) 90)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R (R Z5571 u63 63) u93 93) u127 127),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u62 Z2781 62),Z6124,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3782,Z7064,Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40532 ok40532)
