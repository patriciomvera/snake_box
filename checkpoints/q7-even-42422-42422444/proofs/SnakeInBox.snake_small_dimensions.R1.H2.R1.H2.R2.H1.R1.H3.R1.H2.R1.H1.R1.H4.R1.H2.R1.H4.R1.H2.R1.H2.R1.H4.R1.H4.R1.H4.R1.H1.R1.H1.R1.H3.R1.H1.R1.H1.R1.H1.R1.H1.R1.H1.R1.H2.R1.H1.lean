import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39307 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309929) (lf 108863999836230) (lf 155653)) (node (lf 11208532105) (lf 9371981911925203976236) (lf 11208532105) (lf 11208532105)) (node (lf 119310502125765) (lf 101166210785318) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438324271) (lf 7010456384819777716246) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 253969) (lf 126455380754476) (lf 111057654382666) (lf 253969)) (node (lf 7449600047) (lf 7822320309438543102010) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 747672311913824264) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 7453223284083444187168) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087049461892) (lf 128658162139236) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325107) (lf 9150620998433449492552) (lf 12819325107) (lf 12819325107)) (node (lf 120410617757850) (lf 828747003226963980) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326223) (lf 7453250307880231714852) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 8634058096983858167836) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 125359358771296) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369781444) (lf 7453160227091591118868) (lf 15369781444) (lf 15369781444)) (node (lf 3522875) (lf 999890383721447462) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3473779) (lf 882809985938522174) (lf 1409359877)) (node (lf 58826892337187) (lf 8486403092794760036404) (lf 58826892337187) (lf 58826892337187)) (node (lf 129206375243971) (lf 6051162634893771505672) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994831) (lf 855785094336987158) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731789) (lf 109963645616186) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 125356808634426) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 855758701360300040) (lf 14698569875) (lf 14698569875)) (node (lf 136905708208312) (lf 7010555469509138186272) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10404368998033204142098) (lf 94568469331996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 102266662387868) (lf 131955086458956) (lf 102266662387868) (lf 102266662387868)) (node (lf 140202699612367) (lf 720652913172807692) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375389) (lf 8191210142822503530532) (lf 3375389) (lf 3375389))) (node (node (lf 123705863954589) (lf 9150638988642703196188) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571875973) (lf 139654083887216) (lf 125907571875973) (lf 125907571875973)) (node (lf 127008828350631) (lf 7453205263087864905748) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227975) (lf 7453367404769078444074) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 104460584615998) (lf 11074183301)) (node (lf 1053937981860438178) (lf 9371900851529957670964) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1495237412451287052) (lf 5903633718300100444168) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129454063665) (lf 6125039693076896153626) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 1671244) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 9150639005135377612858) (lf 12148170915) (lf 12148170915)) (node (lf 117112082825364) (lf 909801896888844296) (lf 117112082825364) (lf 117112082825364)) (node (lf 140203706269886) (lf 7969849211738563002400) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 981886983952621714) (lf 102265050841116) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1144019321196232862) (lf 123159530176596) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1585320401054597152) (lf 7305703363693911605260) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260711) (lf 972867686445547556) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 8855337969871575646252) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347394) (lf 9150621011627589025888) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 66527500755017) (lf 7453250299084138692628) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342673) (lf 7453340386469849055280) (lf 3342673) (lf 3342673)))) (node (node (node (lf 42334217805837) (lf 1277980) (lf 972885278631592004) (lf 42334217805837)) (node (lf 11611234445) (lf 9150593965840568942644) (lf 11611234445) (lf 11611234445)) (node (lf 6375989319) (lf 7305631303900850290696) (lf 6375989319) (lf 6375989319)) (node (lf 13651122103079349665842) (lf 909828290133966874) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1220629) (lf 1835104) (lf 1220629) (lf 1220629)) (node (lf 12148056213) (lf 123158724870216) (lf 12148056213) (lf 12148056213)) (node (lf 136354476007636) (lf 828743704692031500) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211529) (lf 909815092638990368) (lf 3211529) (lf 3211529))) (node (node (lf 10805813397) (lf 8412670146501176623132) (lf 10805813397) (lf 10805813397)) (node (lf 14161584323) (lf 9150611997831264501844) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 855760901994168332) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 7305766428382346068006) (lf 3309873) (lf 3309873))) (node (node (lf 125905692565667) (lf 9371900847131911159852) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 9372063007504822370404) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857656139978) (lf 8781505944386189901844) (lf 130857656139978) (lf 130857656139978)) (node (lf 3244383) (lf 96764003221552) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 111063023091786) (lf 548883)) (node (lf 12416589989) (lf 9372026947921477763116) (lf 12416589989) (lf 12416589989)) (node (lf 118760746303684) (lf 909823889604427824) (lf 118760746303684) (lf 118760746303684)) (node (lf 110621361578709332567638062) (lf 7010483406417541988374) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 647199) (lf 139649520484396) (lf 8781623067663315697738) (lf 647199)) (node (lf 16040468655) (lf 9150485882748046737466) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298487312) (lf 765686708812726280) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 6494001599448057430048) (lf 16712130791) (lf 16712130791))) (node (node (lf 152834129715218) (lf 131956831289446) (lf 152834129715218) (lf 152834129715218)) (node (lf 12550758555) (lf 9371999941716876279880) (lf 12550758555) (lf 12550758555)) (node (lf 69825498701915) (lf 7453178237092054122508) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326229) (lf 7010555471708161441828) (lf 3326229) (lf 3326229))) (node (node (lf 12819095707) (lf 8634085118581622439964) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943860034904068) (lf 139653010145376) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369535652) (lf 7010456383720266088468) (lf 15369535652) (lf 15369535652)) (node (lf 3440961) (lf 7305703380186586021930) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 8781532989073698357310) (lf 2483134469)) (node (lf 58827831894059) (lf 7822338320538517733428) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314768067) (lf 5682263782215928414216) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773452495) (lf 999900282413105174) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473609) (lf 136351925076026) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 9150566947541339553850) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 8781505937789120135176) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 792721500716531744) (lf 2089087) (lf 2089087))) (node (node (lf 87421711769747) (lf 9150359765465805717532) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 9150593979034708475980) (lf 4228341791) (lf 4228341791)) (node (lf 1144037465621479582) (lf 7453223273088327909388) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178785) (lf 882795692287361060) (lf 3178785) (lf 3178785))) (node (node (lf 123156108132508) (lf 7527082324569524437036) (lf 123156108132508) (lf 123156108132508)) (node (lf 125908377182341) (lf 9150612001129799385178) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 6272631656766815633428) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162443) (lf 891806190077001770) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 3383707) (lf 8781623061066245931070) (lf 1122313)) (node (lf 1417261) (lf 126455917625396) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 675614717875765256) (lf 112713499443340) (lf 112713499443340)) (node (lf 1657386792259289136) (lf 7305631313796454940698) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1812127763) (lf 131955086458956) (lf 1812127763) (lf 1812127763)) (node (lf 837768498751226002) (lf 9372062984415078187066) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769429) (lf 972852292208951304) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 7453367399271520305184) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 8265042150715703230492) (lf 15944730714125) (lf 15944730714125)) (node (lf 21475344432) (lf 131955623329876) (lf 21475344432) (lf 21475344432)) (node (lf 123709958062240) (lf 882806691430170636) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195179) (lf 828759099599880230) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 8265060173910305767468) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 9150666047623862812768) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 882806691967041556) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473749) (lf 7305793455477668479024) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9887797121271134814221) (lf 126454307012636) (lf 8191264204709729747014) (lf 9887797121271134814221)) (node (lf 11611185293) (lf 8855464075059188760628) (lf 11611185293) (lf 11611185293)) (node (lf 14966972619) (lf 6125057697579801018376) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 8191210137324945391642) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 1966192) (lf 46732801187861) (lf 46732801187861)) (node (lf 7986470951) (lf 136352864600136) (lf 7986470951) (lf 7986470951)) (node (lf 1794139) (lf 7453151215494289850380) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 1071944679627030560) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 9150539909450900865052) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 9150621005030519259220) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 882782498147827724) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 7453376409769309945894) (lf 3424565) (lf 3424565))) (node (node (lf 15369412773) (lf 131952938975276) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964745) (lf 9372026979807314968678) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071985919098699946) (lf 891794095449096212) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3408225) (lf 909831590682116158) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 118759604551760) (lf 1335429)) (node (lf 828759099600830600) (lf 8486340042399976734772) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 104461457227838) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 6272631657866327261206) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433745) (lf 1474612) (lf 130849266532432) (lf 1433745)) (node (lf 12819226791) (lf 8486421110491804434490) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 891813890416492552) (lf 6107603027) (lf 6107603027)) (node (lf 66528440295513) (lf 7305658338692754096160) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1294487) (lf 136355146301546) (lf 1294487) (lf 1294487)) (node (lf 102816351084699) (lf 116561923440716) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393756454942) (lf 6125039685380314759180) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 8191147092427720228900) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 8634103132980131954716) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 136354743648356) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 693635711844433940) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457347) (lf 909828291207708714) (lf 3457347) (lf 3457347)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 8191246185913173721150) (lf 4630814725)) (node (lf 10994736881380318601250) (lf 8486421107193269551156) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1053962173263995074) (lf 828743704423596040) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8855513644349823500462) (lf 7453376400973216923670) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5436219409) (lf 1638472) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 9150593969139103825978) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308434414017740820) (lf 7969876220142187741192) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884563509310) (lf 909828290536620064) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 102815008776339) (lf 98966515908636) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 9150611993433217990732) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 7453232280287582666764) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 8191246171619522560036) (lf 3326241) (lf 3326241))) (node (node (lf 1335331) (lf 8486313016404165951532) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 9150639022727563657306) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 7305649324896429572116) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342667) (lf 909820590197129258) (lf 3342667) (lf 3342667)))) (node (node (node (lf 145140366778372) (lf 3506559) (lf 7969885260326791331908) (lf 145140366778372)) (node (lf 26941055082509) (lf 139650057355316) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 7305604282303086018568) (lf 1695823) (lf 1695823)) (node (lf 16175186096) (lf 7453223280784909303834) (lf 16175186096) (lf 16175186096))) (node (node (lf 12013707411) (lf 123159530176596) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703188) (lf 9150503904843137646664) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549304248956297288) (lf 999873891047030792) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3318163) (lf 882793494874718240) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 8265060165114212745244) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 8855419056655101018196) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 972878683977744396) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 891813892429758502) (lf 3375405) (lf 3375405))) (node (node (lf 55528894275619) (lf 9150503889449974857772) (lf 55528894275619) (lf 55528894275619)) (node (lf 126457260597442) (lf 8855473108646722584676) (lf 126457260597442) (lf 126457260597442)) (node (lf 1925227) (lf 972878684514615316) (lf 1925227) (lf 1925227)) (node (lf 3211609) (lf 7453376415266868084784) (lf 3211609) (lf 3211609)))) (node (node (node (lf 112711552868493) (lf 139648446742556) (lf 999907975236288582) (lf 112711552868493)) (node (lf 3288719399) (lf 8855473082258443518004) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 7453223270889304653832) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 909811792493494298) (lf 991349) (lf 991349))) (node (node (lf 10182981059645083369476) (lf 131956025983066) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622837) (lf 9150593976835685220424) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 666609717644263436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 828753601907441700) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 125354795368476) (lf 6375612447) (lf 6375612447)) (node (lf 46734412128323) (lf 9371999948313946046548) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 8191246158425383026700) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 909818389563260966) (lf 3359031) (lf 3359031))) (node (node (lf 6912532515) (lf 8855446056262632734764) (lf 6912532515) (lf 6912532515)) (node (lf 44535120437257) (lf 9372063014101892137072) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929871) (lf 909808495569223700) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391845) (lf 104465953521726) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597603) (lf 3408241) (lf 118759604682840) (lf 1597603)) (node (lf 101166882275464) (lf 7822320306140008218676) (lf 101166882275464) (lf 101166882275464)) (node (lf 113813212455107) (lf 7852589136) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192058031) (lf 7453232285785140805654) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695919) (lf 128654940913716) (lf 1695919) (lf 1695919)) (node (lf 3288719405) (lf 8412670162993851039802) (lf 3288719405) (lf 3288719405)) (node (lf 14698586323) (lf 101164197412872) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988130267224) (lf 7231889376796291186720) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 32437673615379) (lf 139654620758136) (lf 32437673615379) (lf 32437673615379)) (node (lf 1532061) (lf 8855392030659290234956) (lf 1532061) (lf 1532061)) (node (lf 140202833862875) (lf 7231844329804901122060) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 7231979450987862016036) (lf 3244315) (lf 3244315))) (node (node (lf 2214830097) (lf 8634112140179386712092) (lf 2214830097) (lf 2214830097)) (node (lf 125907840344261) (lf 139653412798566) (lf 125907840344261) (lf 125907840344261)) (node (lf 65428391780423) (lf 828750302298767380) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260741) (lf 855777393057972266) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 8191264200311683235902) (lf 13221568645)) (node (lf 129204361715875) (lf 8412670159695316156468) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921869) (lf 7453151213295266594824) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 8191264178321450680342) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 131954818023496) (lf 10805715081) (lf 10805715081)) (node (lf 3557187619) (lf 9371972912422530613306) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 891787498379329544) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773386943) (lf 7231979448788838760480) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 837756402579759250) (lf 8633886960198017777692) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 140200551866527) (lf 9371981929517390020684) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332287299617) (lf 7453250294686092181516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309861) (lf 8191264186018032074788) (lf 3309861) (lf 3309861))) (node (node (lf 11208532131) (lf 102266124582956) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 8634103170363527299168) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755045) (lf 828753600833699860) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211601) (lf 909828291610361904) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13490069641) (lf 102265050841116) (lf 972885277557784644) (lf 13490069641)) (node (lf 97318390292645) (lf 9371927873127721943092) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 6051252706886319079432) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 7453250302382673575962) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 131955623329876) (lf 14161207443) (lf 14161207443)) (node (lf 12148170917) (lf 8855392028460266979400) (lf 12148170917) (lf 12148170917)) (node (lf 136903762026697) (lf 6051198665889813790732) (lf 136903762026697) (lf 136903762026697)) (node (lf 3482023) (lf 891800694129475616) (lf 3482023) (lf 3482023))) (node (node (lf 10805813403) (lf 8855355975473992138780) (lf 10805813403) (lf 10805813403)) (node (lf 5570617411) (lf 9371954912317672259668) (lf 5570617411) (lf 5570617411)) (node (lf 6913024035) (lf 7453340366678639755276) (lf 6913024035) (lf 6913024035)) (node (lf 3522861) (lf 999900283486847014) (lf 3522861) (lf 3522861))) (node (node (lf 10773348927598900822020) (lf 8486457131592242069548) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 9150639028225121796196) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 7453340371076686266388) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359067) (lf 909823887121399856) (lf 3359067) (lf 3359067)))) (node (node (node (lf 918820095555379332) (lf 1409068) (lf 999907975907491910) (lf 918820095555379332)) (node (lf 4228243499) (lf 9371999930721760002100) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 828753600028393480) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 999883786651680794) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 131956428636256) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439015923739) (lf 8855464086054305038408) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 6493929530858903093260) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 747687703466000420) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 136349911810076) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 125358956118106) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604255219359170596) (lf 8781559983183671934988) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3359035) (lf 8781559997477323096102) (lf 3359035) (lf 3359035))) (node (node (lf 15503581351) (lf 9150611975841031946284) (lf 15503581351) (lf 15503581351)) (node (lf 57730333810761) (lf 855771897982861344) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574767) (lf 972858890352525332) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539301) (lf 107764488208452) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 972886383511928902) (lf 286725)) (node (lf 12416589991) (lf 9150638997438796218412) (lf 12416589991) (lf 12416589991)) (node (lf 110514274869385) (lf 909818392046288934) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291535) (lf 7453178242589612261398) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385041) (lf 128654404042796) (lf 1071967769371213898) (lf 385041)) (node (lf 11879702699) (lf 109963645616186) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487368) (lf 6494019600652427411464) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1040503) (lf 738678305187987488) (lf 1040503) (lf 1040503))) (node (node (lf 7822230220957683957892) (lf 131956697071716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819325099) (lf 9371981927318366765128) (lf 12819325099) (lf 12819325099)) (node (lf 999919527894007962) (lf 7010456379322219577356) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178773) (lf 765702101975515172) (lf 3178773) (lf 3178773))) (node (node (lf 12819112095) (lf 9150566931048665137180) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 126458870415456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369781412) (lf 6051225691885624573972) (lf 15369781412) (lf 15369781412)) (node (lf 3350935) (lf 8781650069469870669862) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3539315) (lf 7969876249829001691198) (lf 2483101701)) (node (lf 58827831877675) (lf 8855337974269622157364) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 6272523563778688778248) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411994799) (lf 909828289865531414) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473613) (lf 1523770) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 131953878499386) (lf 11879702701) (lf 11879702701)) (node (lf 981901281160872082) (lf 7969849198544423469064) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905708208312) (lf 7231916398394055458848) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10404369013426501156891) (lf 8412490002516081475612) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564735) (lf 136353133035596) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 828752500785184780) (lf 140202699612319) (lf 140202699612319)) (node (lf 3473693) (lf 855774096133701668) (lf 3473693) (lf 3473693))) (node (node (lf 123705863938193) (lf 9371999917527620468764) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377247941) (lf 139654620758136) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941383) (lf 720657309608706068) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260743) (lf 882798990822244394) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 1071961172301447230) (lf 13221666949)) (node (lf 1053944579064430763) (lf 119858847760436) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1495239061920055308) (lf 7305586267904576503816) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792662138960) (lf 828750302701420570) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1543675923) (lf 123158993305676) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 9371999934020294885434) (lf 12148170899) (lf 12148170899)) (node (lf 118761551593620) (lf 8191264170624869285896) (lf 118761551593620) (lf 118761551593620)) (node (lf 3162371) (lf 8191210140623480274976) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 8486340029205837201436) (lf 1286173) (lf 1286173)) (node (lf 139650795946142) (lf 125358553464916) (lf 139650795946142) (lf 139650795946142)) (node (lf 123710025179297) (lf 7453277316283856453644) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309863) (lf 999889284209819684) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 9150485875051465343020) (lf 12013854883) (lf 12013854883)) (node (lf 1468229558850879559) (lf 9371981940512506298464) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 66528037642341) (lf 828759098391920660) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375445) (lf 7969849220534656024624) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9887652997286160605188) (lf 119857237147676) (lf 999906876395864132) (lf 9887652997286160605188)) (node (lf 11879686309) (lf 9371954894725486215220) (lf 11879686309) (lf 11879686309)) (node (lf 7449731143) (lf 7453205256490795139080) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 101165405175834) (lf 2023651) (lf 2023651))) (node (node (lf 29139004465171) (lf 1867876) (lf 29139004465171) (lf 29139004465171)) (node (lf 828761849185206420) (lf 125357748158536) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136354006204616) (lf 7010429357724455305228) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227913) (lf 8781559994178788212768) (lf 3227913) (lf 3227913))) (node (node (lf 10805813389) (lf 8486457122796149047324) (lf 10805813389) (lf 10805813389)) (node (lf 15235326147) (lf 9371972926716181774420) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 8781505939988143390732) (lf 15369789603) (lf 15369789603)) (node (lf 3326257) (lf 7453340380972290916390) (lf 3326257) (lf 3326257))) (node (node (lf 11611185285) (lf 123156845821996) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874311) (lf 8855491124144743727206) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857656139946) (lf 7453367392674450538516) (lf 130857656139946) (lf 130857656139946)) (node (lf 3277151) (lf 999895881279586352) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 972888582535184458) (lf 548899)) (node (lf 11879620745) (lf 9372062976718496792620) (lf 11879620745) (lf 11879620745)) (node (lf 110514207752328) (lf 111063023394890) (lf 110514207752328) (lf 110514207752328)) (node (lf 110621361578709332299202606) (lf 7453205264187376533526) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647215) (lf 109963242962996) (lf 1071967769371410506) (lf 647215)) (node (lf 11745452199) (lf 9371846811632964010042) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 765686710423339016) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114783975) (lf 828753601639006240) (lf 17114783975) (lf 17114783975))) (node (node (lf 10604437650) (lf 136354877866086) (lf 10604437650) (lf 10604437650)) (node (lf 105015911276715) (lf 9150666034429723279432) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034719) (lf 693631313797922828) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162391) (lf 7305703376888051138596) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 8855446047466539712540) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 126459138850916) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 7231817312605183361044) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 7453277332776530870314) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 7453376422963449479230) (lf 4630618117)) (node (lf 10994520702001000833058) (lf 112162266251316) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 981897982156300482) (lf 5903624711100845686792) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 140203773452463) (lf 7453340372176197894166) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957257) (lf 139650460008506) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 8412724206189379584058) (lf 16174686381) (lf 16174686381)) (node (lf 48933972254741) (lf 7305793433487435923464) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438225983) (lf 792721502327144480) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407194837147) (lf 7379508363183486566428) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 8486529206778466173004) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 738667310071709708) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211553) (lf 882795693897973796) (lf 3211553) (lf 3211553))) (node (node (lf 1008894837821505680) (lf 7822230229749414133804) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172896167502018) (lf 9371972930014716657754) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846534) (lf 6493992585651732906004) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3195211) (lf 891806191687614506) (lf 3195211) (lf 3195211)))) (node (node (node (lf 145136608681988) (lf 3408255) (lf 999903577860980798) (lf 145136608681988)) (node (lf 26941055131685) (lf 128654940913716) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758972044) (lf 5903651732698609958920) (lf 13758972044) (lf 13758972044)) (node (lf 1974510) (lf 7453205266386399789082) (lf 1974510) (lf 1974510))) (node (node (lf 5570256915) (lf 136353133035596) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 112163608428616) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 999873890375827464) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 882793493264105504) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 8486403079600620503068) (lf 18143888187405) (lf 18143888187405)) (node (lf 21475344416) (lf 136353669906516) (lf 21475344416) (lf 21475344416)) (node (lf 15101264032) (lf 891813890684928012) (lf 15101264032) (lf 15101264032)) (node (lf 3244331) (lf 7453277330577507614758) (lf 3244331) (lf 3244331))) (node (node (lf 8338730055520019054755) (lf 8412634126500250615852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 9372026976508780085344) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282160193960349040712) (lf 891813891221798932) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490133) (lf 7453367408067613327408) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9887797121271134789636) (lf 128653330300956) (lf 909835983359918150) (lf 9887797121271134789636)) (node (lf 792728653582860428) (lf 9150611980239078457396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 6272631650169745866760) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 882790194729222170) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122309) (lf 2031736) (lf 46732801122309) (lf 46732801122309)) (node (lf 1396180759832051750) (lf 139651399532616) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 52232909840411) (lf 666609716033650700) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 972865487422292000) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 9371900838335818137628) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 9371981933915436531796) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 882782499758440460) (lf 15772442819) (lf 15772442819)) (node (lf 3473717) (lf 891803991053746214) (lf 3473717) (lf 3473717))) (node (node (lf 15369281669) (lf 136350985551916) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 9372063008604333998182) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 891794097059708948) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 104465953325118) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 122058139484240) (lf 1597573)) (node (lf 101166882275492) (lf 8855274923874838855732) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979623499) (lf 1071961172771455038) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 6493992586751244533782) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695889) (lf 123157382692916) (lf 1071978764487688286) (lf 1695889)) (node (lf 16040452263) (lf 9150503897146556252218) (lf 16040452263) (lf 16040452263)) (node (lf 5704933443) (lf 909828288926007304) (lf 5704933443) (lf 5704933443)) (node (lf 13872496543863466164312) (lf 7453232291282698944544) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 139653681234026) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 8412670172889455689804) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658228184424664121374) (lf 6272613637970259607564) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326231) (lf 792723701350400036) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 8855464061865049227292) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 139653278580836) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 693635713455046676) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178821) (lf 972878685991010346) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 891817186803892286) (lf 9463472261)) (node (lf 129204361732267) (lf 8633995059783214399540) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173398212802) (lf 7010429355525432049672) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9372026984762365821102) (lf 891795194960723990) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9731940489) (lf 123158724870216) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 9371954898024021098554) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486509076) (lf 8191237149027105013768) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1720444884026638398) (lf 101165807829024) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120407194820755) (lf 8264952078723155656732) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228341807) (lf 9371972922318135263308) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018385) (lf 828755799320117260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178789) (lf 891802893152731172) (lf 3178789) (lf 3178789))) (node (node (lf 2617548835) (lf 8633886968994110799916) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 9372026973210245202010) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 7453223277486374420500) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457357) (lf 8781559999676346351658) (lf 3457357) (lf 3457357)))) (node (node (node (lf 145140366835721) (lf 3539327) (lf 891820485338775620) (lf 145140366835721)) (node (lf 1351106279510458404) (lf 8486484157588052852788) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 7453178234893030866952) (lf 5436465227) (lf 5436465227)) (node (lf 1974448) (lf 738675008263716890) (lf 1974448) (lf 1974448))) (node (node (lf 14161191059) (lf 125358553464916) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 8412670170690432434248) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691900407449987481672) (lf 5534689831825006821388) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326211) (lf 7453376406470775062560) (lf 3326211) (lf 3326211))) (node (node (lf 1279039888305586188) (lf 8412634117704157593628) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 8412724220483030745172) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 101164465848332) (lf 6778806339) (lf 6778806339)) (node (lf 3391789) (lf 909828290939273254) (lf 3391789) (lf 3391789))) (node (node (lf 55528894341157) (lf 116559775957036) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457663258823) (lf 9150621013826612281444) (lf 126457663258823) (lf 126457663258823)) (node (lf 61030076604459) (lf 999900282278887444) (lf 61030076604459) (lf 61030076604459)) (node (lf 3227993) (lf 891809488611885104) (lf 3227993) (lf 3227993)))) (node (node (node (lf 112710479093893) (lf 98967589650476) (lf 108858631127110) (lf 112710479093893)) (node (lf 4228259887) (lf 9150620987438333214772) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412365) (lf 738665111048454152) (lf 53331750412365) (lf 53331750412365)) (node (lf 958565) (lf 8191264180520473935898) (lf 958565) (lf 958565))) (node (node (lf 117108525670547) (lf 125359358771296) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513972) (lf 9371954905720602493000) (lf 16644513972) (lf 16644513972)) (node (lf 122610245066955) (lf 8781316788803793485836) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 7010510435711887654948) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 126454307012636) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 9150666041026793046100) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139264549) (lf 891789699013197836) (lf 57731139264549) (lf 57731139264549)) (node (lf 3408183) (lf 7969903258232626429990) (lf 3408183) (lf 3408183))) (node (node (lf 6912598055) (lf 9150593961442522431532) (lf 6912598055) (lf 6912598055)) (node (lf 57730333745221) (lf 909801899371872264) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856929839) (lf 8781559987581718446100) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424613) (lf 1071961177267748926) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 106663500726404) (lf 3457393) (lf 1071975470918910040) (lf 106663500726404)) (node (lf 101166882259080) (lf 109963242962996) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410416455883) (lf 5460866824533992112136) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735759) (lf 6494019608349008805910) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113261375897744) (lf 131953475846196) (lf 113261375897744) (lf 113261375897744)) (node (lf 7583703087) (lf 8855392020763685584954) (lf 7583703087) (lf 7583703087)) (node (lf 14295916739) (lf 7231979435594699227144) (lf 14295916739) (lf 14295916739)) (node (lf 136905775325369) (lf 7305676353091263610912) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738740763) (lf 6641602571436743295004) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482925) (lf 9150539935839179931724) (lf 1482925) (lf 1482925)) (node (lf 123710025195679) (lf 7305631306099873546252) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 7305766427282834440228) (lf 3277083) (lf 3277083))) (node (node (lf 6509830173) (lf 8855473069064303984668) (lf 6509830173) (lf 6509830173)) (node (lf 112713432342661) (lf 131957099724906) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 7010483405318030360596) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342661) (lf 8191210146121038413866) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 909831585313407038) (lf 10000375941)) (node (lf 129205167055019) (lf 8486457135990288580660) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 666607517010395144) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 909809595080851478) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456905) (lf 136352864600136) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 8855473085556978401338) (lf 3557187603) (lf 3557187603)) (node (lf 119311307415701) (lf 7969885227341442498568) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204243271902) (lf 7305766425083811184672) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 981871590655615122) (lf 8855247889082935050268) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015844126878) (lf 9150639015030982262860) (lf 105015844126878) (lf 105015844126878)) (node (lf 1585320401457315920) (lf 765688909446594572) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162407) (lf 909817291662245924) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 9150422824656682041388) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 8855464099248444571744) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498697) (lf 7453232284685629177876) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244369) (lf 101166881570864) (lf 3244369) (lf 3244369)))) (node (node (node (lf 109960827576452) (lf 109961632350236) (lf 999906875724660804) (lf 109960827576452)) (node (lf 97318390292621) (lf 8412724202890844700724) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 6125039683181291503624) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 7010555466210603302938) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 136353669906516) (lf 12013756563) (lf 12013756563)) (node (lf 12148170901) (lf 9150539933640156676168) (lf 12148170901) (lf 12148170901)) (node (lf 136904298930377) (lf 6124985642184786214924) (lf 136904298930377) (lf 136904298930377)) (node (lf 3547567) (lf 8781541979780278698016) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 9150503880653881835548) (lf 86322065875085) (lf 86322065875085)) (node (lf 97322144410151951708749891) (lf 8486529211176512684116) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181459523) (lf 855760900383555596) (lf 7181459523) (lf 7181459523)) (node (lf 3178801) (lf 101166210678822) (lf 3178801) (lf 3178801))) (node (node (lf 11611185315) (lf 8634031084182186917932) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 9371999957110039068772) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962059) (lf 855765298430066708) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391835) (lf 8191264192615101841456) (lf 3391835) (lf 3391835)))) (node (node (node (lf 918828891648401540) (lf 119858310889516) (lf 8781650087062056714310) (lf 918828891648401540)) (node (lf 7449468971) (lf 9150666023434607001652) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 7305658325498614562824) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523817079) (lf 6125057710773940551712) (lf 8523817079) (lf 8523817079))) (node (node (lf 810733704834072708) (lf 136354475212896) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814629418) (lf 9150611991234194735176) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489244874) (lf 7453160222693544607756) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244303) (lf 828755800930730020) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 139648446742556) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 126458467762266) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604253569890156580) (lf 76972793921548) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391803) (lf 972868784883367974) (lf 3391803) (lf 3391803))) (node (node (lf 126455515504802) (lf 9371972904725949218860) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933703852041) (lf 909815093511405600) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 999880488116797460) (lf 69826438324327) (lf 69826438324327)) (node (lf 3178857) (lf 972885284000301124) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 108864000032838) (lf 548869)) (node (lf 11879637129) (lf 9371999926323713490988) (lf 11879637129) (lf 11879637129)) (node (lf 119310502125705) (lf 855777395541000234) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438291503) (lf 8191048005539336503318) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647185) (lf 131952938975276) (lf 8191327257303536304202) (lf 647185)) (node (lf 11879702695) (lf 8265042167208377647162) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 7305676339897124077576) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974951) (lf 738678306798600224) (lf 974951) (lf 974951))) (node (node (lf 954862087519248516) (lf 136354743648356) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819325083) (lf 8855491107652069310536) (lf 12819325083) (lf 12819325083)) (node (lf 1826911) (lf 7231817308207136849932) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 765702103586127908) (lf 3195157) (lf 3195157))) (node (node (lf 14966595743) (lf 8412724189696705167388) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 131956428636256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909249589412) (lf 6125012668180596998164) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375425) (lf 828759099868315690) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 8191237178713918963774) (lf 4630585349)) (node (lf 32438747488291) (lf 9150485879449511854132) (lf 32438747488291) (lf 32438747488291)) (node (lf 120410416439491) (lf 6493884492663606050824) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203773485263) (lf 101165136740374) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957261) (lf 123157785346106) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 136351925076026) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 8191210127429340741640) (lf 1744981) (lf 1744981)) (node (lf 16711876792) (lf 7305703374689027883040) (lf 16711876792) (lf 16711876792))) (node (node (lf 10404369013426366930962) (lf 8633850931400998748188) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 516155) (lf 139651667968076) (lf 516155) (lf 516155)) (node (lf 1144037465621479630) (lf 7010501415318493364236) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3490077) (lf 7305793448880598712356) (lf 3490077) (lf 3490077))) (node (node (lf 88521290514576) (lf 9372026939125384740892) (lf 88521290514576) (lf 88521290514576)) (node (lf 117111747289221) (lf 8486511200076538052698) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 8191075026037589147668) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293511) (lf 882798992432857130) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 8191327250706466537534) (lf 13221798021)) (node (lf 1053944578930204834) (lf 123157382692916) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 112713566560397) (lf 7453160220494521352200) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662138928) (lf 7010483408616565243930) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1812111379) (lf 125358016593996) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 9150666026733141884986) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 909801898499457032) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 855771897110446112) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 9371783744745506291740) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019321196232862) (lf 126458065109076) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101313240) (lf 792710507210866700) (lf 15101313240) (lf 15101313240)) (node (lf 3326247) (lf 828755801064947750) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 7822338316140471222316) (lf 15235080355) (lf 15235080355)) (node (lf 1468229558850871362) (lf 9150639026026098540640) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 62129454227529) (lf 7010555462912068419604) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391829) (lf 8191210149419573297200) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9887797112474236461060) (lf 123155772080156) (lf 1071964470836527172) (lf 9887797112474236461060)) (node (lf 97318390243469) (lf 8486529193584326639668) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 720650712538939400) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 972878684917268506) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122323) (lf 1884262) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228276263) (lf 128656283091016) (lf 4228276263) (lf 4228276263)) (node (lf 136354476007624) (lf 7231790286609372577804) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260681) (lf 999887084515360800) (lf 3260681) (lf 3260681))) (node (node (lf 10537312397) (lf 8634031075386093895708) (lf 10537312397) (lf 10537312397)) (node (lf 13624729795) (lf 8634112170965712289876) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 7305793435686459179020) (lf 15772475619) (lf 15772475619)) (node (lf 3375413) (lf 855775195645329446) (lf 3375413) (lf 3375413))) (node (node (lf 15369347237) (lf 125355869110316) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 9150639029324633423974) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857655943338) (lf 882786896194338836) (lf 130857655943338) (lf 130857655943338)) (node (lf 3318163) (lf 882809992917844030) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1161964990027153412) (lf 3539307) (lf 999910180299456586) (lf 1161964990027153412)) (node (lf 12416491657) (lf 8264979113515059462196) (lf 12416491657) (lf 12416491657)) (node (lf 118760746303624) (lf 909831586185822270) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507192090855) (lf 8191075027137100775446) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1216014783430770704) (lf 112162266251316) (lf 118754235842640) (lf 1216014783430770704)) (node (lf 12819226795) (lf 7822338323837052616762) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461164236816) (lf 7453277314084833198088) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139654621749478) (lf 7010510433512864399392) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10604437650) (lf 139653412798566) (lf 10604437650) (lf 10604437650)) (node (lf 105015911276699) (lf 9372026963314640552008) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701855) (lf 693631315408535564) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211543) (lf 7453277329477995986980) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 9150593952646429409308) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 128658162139236) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273482311) (lf 7305604288900155785236) (lf 57731273482311) (lf 57731273482311)) (node (lf 3522881) (lf 792726999885283370) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 891817185193279550) (lf 2483200005)) (node (lf 10994736874783114616866) (lf 8265060178308352278580) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1053955576194228418) (lf 6124985639985762959368) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9372026984762366017742) (lf 8191210135125922136086) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288604689) (lf 112163608428616) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 8486511182484352008250) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308436063486623812) (lf 7453367386077380771848) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1720444884563640414) (lf 8781442900588476366880) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 120407060603027) (lf 7527082315773431414812) (lf 120407060603027) (lf 120407060603027)) (node (lf 516143) (lf 8634103159368411021388) (lf 516143) (lf 516143)) (node (lf 1144037465621381278) (lf 738667311682322444) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244321) (lf 7453376408669798318116) (lf 3244321) (lf 3244321))) (node (node (lf 123156108132496) (lf 8264952087519248678956) (lf 123156108132496) (lf 123156108132496)) (node (lf 7822338331541218279556) (lf 8855473103149164445786) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 828752501322055700) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244363) (lf 909820588586516522) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989885118226436) (lf 3441023) (lf 1071961172301643838) (lf 1188989885118226436)) (node (lf 26941055131661) (lf 131953475846196) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713499443340) (lf 6125012661583527231496) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175186096) (lf 720660608143589402) (lf 16175186096) (lf 16175186096))) (node (node (lf 10134659219) (lf 139651667968076) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 8486421118188385828936) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 74773770665992) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 7969876233336327274528) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635348) (lf 8855337961075482624028) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926021586976) (lf 139652204838996) (lf 175926021586976) (lf 175926021586976)) (node (lf 1859683) (lf 909828289194442764) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 855785095410728998) (lf 3260715) (lf 3260715))) (node (node (lf 1351717) (lf 8486421102795223040044) (lf 1351717) (lf 1351717)) (node (lf 113263121064130) (lf 9372063005305799114848) (lf 113263121064130) (lf 113263121064130)) (node (lf 13282196226605860044872) (lf 909828289731313684) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3539285) (lf 882802289357127728) (lf 3539285) (lf 3539285)))) (node (node (node (lf 112709673787525) (lf 131951865233436) (lf 8781560015069509140550) (lf 112709673787525)) (node (lf 1433647) (lf 9371972909123995729972) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 6493992579054663139336) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 882790196339834906) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931262867980292) (lf 2080894) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1396180759832051734) (lf 8412724213885960978504) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 1558297154224275530) (lf 7969660049559096819724) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 999887085186564128) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 119857237147676) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 8855491114249139077204) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 7453376395475658784780) (lf 15772442787) (lf 15772442787)) (node (lf 3506485) (lf 8191246172719034187814) (lf 3506485) (lf 3506485))) (node (node (lf 8412526040113556504708) (lf 9150566939844758159404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 9150666053121420951658) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929895) (lf 909808493958610964) (lf 62129856929895) (lf 62129856929895)) (node (lf 3514795) (lf 972881985465417790) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 12348883024) (lf 1335443)) (node (lf 96768164659336) (lf 9150422829054728552500) (lf 96768164659336) (lf 96768164659336)) (node (lf 12175256455500821782594) (lf 111058526797898) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 140203907735783) (lf 7453223278585886048278) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433759) (lf 125356405981236) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 116560715481146) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 101164197216264) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583272) (lf 747685504442744864) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 32437673631771) (lf 136355548954736) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532085) (lf 8486457149184428113996) (lf 1532085) (lf 1532085)) (node (lf 12913288357932668928030) (lf 828750301761896460) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162395) (lf 855785095276511268) (lf 3162395) (lf 3162395))) (node (node (lf 2214846493) (lf 9150611967044938924060) (lf 2214846493) (lf 2214846493)) (node (lf 125908377182403) (lf 131956831289446) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427989127239) (lf 6051252713483388846100) (lf 65427989127239) (lf 65427989127239)) (node (lf 3195205) (lf 1071957877793341482) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 8781541996272953114686) (lf 10000343173)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679437) (lf 7231790284410349322248) (lf 1679437) (lf 1679437)) (node (lf 9372026984762097385646) (lf 891795196571336726) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805715085) (lf 125357748158536) (lf 10805715085) (lf 10805715085)) (node (lf 434227) (lf 8855464078357723643962) (lf 434227) (lf 434227)) (node (lf 119311307530437) (lf 882780300735184904) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310388959) (lf 972878685319921696) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120409073901723) (lf 8412526031313100505116) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 8634112166567665778764) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018337) (lf 7010528436916257636364) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 909817290051633188) (lf 3195173) (lf 3195173))) (node (node (lf 2885984291) (lf 9150395803058917769260) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 9372063002007264231514) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870067985174806694) (lf 738671708118220820) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 93465468338218) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9731907717) (lf 94568469331996) (lf 909834882237677636) (lf 9731907717)) (node (lf 1351104630041640972) (lf 8855419039062914973748) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 693629114774667272) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 828753601236353050) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461588500) (lf 8486457146985404858440) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709622493385) (lf 5682263784414951669772) (lf 123709622493385) (lf 123709622493385)) (node (lf 3416479) (lf 891800692518862880) (lf 3416479) (lf 3416479))) (node (node (lf 88521223397525) (lf 8486421093999130017820) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 8855446078252865290324) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1071957875780075532) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 101166210482214) (lf 3440941) (lf 3440941))) (node (node (lf 10773132750418740527108) (lf 8265096202707324796972) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 126457663250626) (lf 9371981942711529554020) (lf 126457663250626) (lf 126457663250626)) (node (lf 1630363545429098570) (lf 101165002719252) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3277145) (lf 8191246178216592326704) (lf 3277145) (lf 3277145)))) (node (node (node (lf 112711552966797) (lf 102266124582956) (lf 1071965570347958342) (lf 112711552966797)) (node (lf 7449485359) (lf 9371981916323250487348) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434573) (lf 8191093033839028895752) (lf 62127843434573) (lf 62127843434573)) (node (lf 958549) (lf 909811794104107034) (lf 958549) (lf 958549))) (node (node (lf 117110136283283) (lf 126458870415456) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 8486529204579442917448) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 6051207673089068548108) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 7305658340891777351716) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 128653330300956) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 9372026969911710318676) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 909804095912099852) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 8191264187117543702566) (lf 3424567) (lf 3424567))) (node (node (lf 1324114368627269666) (lf 8486529189186280128556) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 48933166948361) (lf 666609718516678668) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 999880487445594132) (lf 69826572574823) (lf 69826572574823)) (node (lf 3457381) (lf 891820490707484740) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 130854232637544) (lf 1089541)) (node (lf 1400875) (lf 8265042163909842763828) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 5682227753418909384712) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203907735727) (lf 7453250300183650320406) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187857) (lf 136351522422836) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 9150539925943575281722) (lf 7583703085) (lf 7583703085)) (node (lf 14295916691) (lf 7305766411889671651336) (lf 14295916691) (lf 14295916691)) (node (lf 16712122584) (lf 7453250305681208459296) (lf 16712122584) (lf 16712122584))) (node (node (lf 50031738707987) (lf 7527046286976412385308) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482909) (lf 9371900864724097204300) (lf 1482909) (lf 1482909)) (node (lf 140202833862863) (lf 7453205258689818394636) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293467) (lf 7453340379872779288612) (lf 3293467) (lf 3293467))) (node (node (lf 6509830161) (lf 9150620974244193681436) (lf 6509830161) (lf 6509830161)) (node (lf 125908377215173) (lf 136355146301546) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526599) (lf 7231844334202947633172) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 855777394668585002) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 972881979022901310) (lf 11074117765)) (node (lf 129205167022243) (lf 8634031088580233429044) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 8191020976244990836744) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 82470352060438) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879587985) (lf 139651399532616) (lf 11879587985) (lf 11879587985)) (node (lf 483379) (lf 9150620990736868098106) (lf 483379) (lf 483379)) (node (lf 118761551708356) (lf 8191246156226359771144) (lf 118761551708356) (lf 118761551708356)) (node (lf 140204243271870) (lf 7453340377673756033056) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 981886983952629915) (lf 9150395794262824747036) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139650796044462) (lf 9150666036628746534988) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401457315872) (lf 828759097855049740) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211559) (lf 8781559996377811468324) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 9371783753541599313964) (lf 12013838499) (lf 12013838499)) (node (lf 56630151012419) (lf 9371972933313251541088) (lf 56630151012419) (lf 56630151012419)) (node (lf 66528037642343) (lf 6494019607249497178132) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260753) (lf 972878686393663536) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1155085) (lf 112160655638556) (lf 107759119499332) (lf 1155085)) (node (lf 11611234469) (lf 8486511179185817124916) (lf 11611234469) (lf 11611234469)) (node (lf 6375989323) (lf 7010483398720960593928) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 7453277323980437848090) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 139652204838996) (lf 14161240211) (lf 14161240211)) (node (lf 12416622741) (lf 9371900862525073948744) (lf 12416622741) (lf 12416622741)) (node (lf 1117015867454554312) (lf 6272559594774731063308) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3383707) (lf 909815091028377632) (lf 3383707) (lf 3383707))) (node (node (lf 10537361549) (lf 9371864809538799108124) (lf 10537361549) (lf 10537361549)) (node (lf 13356277955) (lf 8634103163766457532500) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 7969849200743446724620) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 1071957877524906022) (lf 3211569) (lf 3211569))) (node (node (lf 12148056227) (lf 8855392013067104190508) (lf 12148056227) (lf 12148056227)) (node (lf 57729259987013) (lf 9150666049822886068324) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411962027) (lf 8191210134026410508308) (lf 131407411962027) (lf 131407411962027)) (node (lf 3162463) (lf 909823888732012592) (lf 3162463) (lf 3162463)))) (node (node (node (lf 918828892453732493) (lf 123156845821996) (lf 972888576092667978) (lf 918828892453732493)) (node (lf 4228243495) (lf 9372026952319524274228) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 7453232278088559411208) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 7231862355198526914592) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 139653010145376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629402) (lf 8634112164368642523208) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060489244826) (lf 6051225687487578062860) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260687) (lf 7010528450110397169700) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 8412697168098940895260) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 131956025983066) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604255219358924836) (lf 999876090070286348) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3440955) (lf 91266445082662) (lf 3440955) (lf 3440955))) (node (node (lf 11879637157) (lf 8855473077860397006892) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874249) (lf 87968782811168) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076833839) (lf 1071938082557460500) (lf 61030076833839) (lf 61030076833839)) (node (lf 3211625) (lf 107764488405060) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286739) (lf 3391851) (lf 1071965575314260038) (lf 286739)) (node (lf 12416508041) (lf 9150666019036560490540) (lf 12416508041) (lf 12416508041)) (node (lf 119310502109321) (lf 909820591069544490) (lf 119310502109321) (lf 119310502109321)) (node (lf 110620845065368920025317422) (lf 693636812966674454) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385055) (lf 136350985551916) (lf 972888577166475338) (lf 385055)) (node (lf 12819243183) (lf 8855337977568157040698) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 7453250292487068925960) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114800375) (lf 6272640670563140157472) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (node (lf 12550824091) (lf 9150639012831959007304) (lf 12550824091) (lf 12550824091)) (node (lf 53332690034767) (lf 7305604284502109274124) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227925) (lf 828759099465662500) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 8486511165991677591580) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 136354475212896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 125909249589412) (lf 828747003763834900) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408193) (lf 7010555475006696325162) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 882809987549134910) (lf 1409392645)) (node (lf 58827026554915) (lf 9371846808334429126708) (lf 58827026554915) (lf 58827026554915)) (node (lf 129207314800843) (lf 7453115184498247565320) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485231) (lf 972878684648833046) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214731785) (lf 131953878499386) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 8486484160886587736122) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369429) (lf 855758702970912776) (lf 48933972369429) (lf 48933972369429)) (node (lf 3113076) (lf 7453277327278972731424) (lf 3113076) (lf 3113076))) (node (node (lf 10404369013426501148690) (lf 8855211860285916020764) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4228341807) (lf 8412724216084984234060) (lf 4228341807) (lf 4228341807)) (node (lf 1008928926708908190) (lf 7305649320498383061004) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 7453367401470543560740) (lf 3522845) (lf 3522845))) (node (node (lf 1008894837821505680) (lf 9372062967922403770396) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840311429) (lf 9150593986731289870426) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 720657311219318804) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 7453376411968333201450) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 972881980096708670) (lf 7231862348606289805445)) (node (lf 1053944579064422562) (lf 125356405981236) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13758972100) (lf 675614716265152520) (lf 13758972100) (lf 13758972100)) (node (lf 1657386792661942320) (lf 7231844337501482516506) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5570207763) (lf 126457528238156) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 9372026955618059157562) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 8781559980984648679432) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 7305793446681575456800) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 109961632350236) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228259873) (lf 128657088397396) (lf 4228259873) (lf 4228259873)) (node (lf 15101313184) (lf 855785093665898508) (lf 15101313184) (lf 15101313184)) (node (lf 3162411) (lf 7453250308979743342630) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 112161729380396) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 9371999954911015813216) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 7453277320681902964756) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424597) (lf 855780693203468336) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 909835981749305414) (lf 9887797121270329483268)) (node (lf 11879686285) (lf 8634103146174271488052) (lf 11879686285) (lf 11879686285)) (node (lf 13893198023) (lf 720650714149552136) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 7453340374375221149722) (lf 2023603) (lf 2023603))) (node (node (lf 29139004465157) (lf 1917034) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228177943) (lf 131954818023496) (lf 4228177943) (lf 4228177943)) (node (lf 1117015867454554312) (lf 7305577262904345001996) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293449) (lf 87967910199328) (lf 3293449) (lf 3293449))) (node (node (lf 720662262378037388) (lf 8855392004271011168284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 8855473099850629562452) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 7453367388276404027404) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 8781505954281794551846) (lf 3391797) (lf 3391797))) (node (node (lf 12148056197) (lf 128654404042796) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745223) (lf 9150666050922397696102) (lf 57730333745223) (lf 57730333745223)) (node (lf 129207784521898) (lf 882786897804951572) (lf 129207784521898) (lf 129207784521898)) (node (lf 3342687) (lf 891817192172601406) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 111063023288394) (lf 1204357)) (node (lf 12416589961) (lf 8412553066105004310580) (lf 12416589961) (lf 12416589961)) (node (lf 118760746287240) (lf 999903578733396030) (lf 118760746287240) (lf 118760746287240)) (node (lf 140203907735787) (lf 720658410730946582) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302673) (lf 116560312827956) (lf 122052770775120) (lf 1302673)) (node (lf 16040452267) (lf 8412634134196832010298) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 855785093397463048) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 7231871362397781671968) (lf 2039929) (lf 2039929))) (node (node (lf 1237138) (lf 131957099724906) (lf 1237138) (lf 1237138)) (node (lf 105015911211163) (lf 9372062992111659581512) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357932669026382) (lf 6051252709085342334988) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3227927) (lf 792723699739787300) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 8486529180390187106332) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 131956697071716) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273482279) (lf 7453178241490100633620) (lf 57731273482279) (lf 57731273482279)) (node (lf 3547567) (lf 855785095679164458) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 7969885257028256448574) (lf 4630683653)) (node (lf 10994736881380318609451) (lf 8412634130898297126964) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1053962173398221003) (lf 6272559592575707807752) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9372026984762366017710) (lf 855766399552307222) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5436088337) (lf 116561655005256) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 8634085135074296856634) (lf 16174686353) (lf 16174686353)) (node (lf 12544308436063486623764) (lf 882780299124572168) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1720444884563640382) (lf 855785095008075808) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120409073885339) (lf 7822230220953321111580) (lf 120409073885339) (lf 120409073885339)) (node (lf 1040447) (lf 8855464088253328293964) (lf 1040447) (lf 1040447)) (node (lf 1144036915530023070) (lf 828753600296828940) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277089) (lf 891802891542118436) (lf 3277089) (lf 3277089))) (node (node (lf 123156108116112) (lf 8412526040109193527340) (lf 123156108116112) (lf 123156108116112)) (node (lf 8412634141899923931268) (lf 9371981937213971415130) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071983720075411622) (lf 7231862348601457147924) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3293515) (lf 8191264189316566958122) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1188989885118226436) (lf 3473791) (lf 891820483728162884) (lf 1188989885118226436)) (node (lf 24741897609229) (lf 136351522422836) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758922892) (lf 7231817306008113594376) (lf 13758922892) (lf 13758922892)) (node (lf 16175186096) (lf 720660609754202138) (lf 16175186096) (lf 16175186096))) (node (node (lf 10403094675) (lf 1736788) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703204) (lf 8855355999663247949896) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549291054346960968) (lf 972852293282758664) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3293443) (lf 8191237162221244547104) (lf 3293443) (lf 3293443))) (node (node (lf 1279039888305635340) (lf 9150485866255372320796) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 21475229728) (lf 8412697198885266473044) (lf 21475229728) (lf 21475229728)) (node (lf 6913040483) (lf 101164465651724) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867))) (node (node (lf 29140078338083) (lf 8633995055385167888428) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035941177416278210) (lf 8634112179761805312100) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 13282196226605860028488) (lf 101165002522644) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178841) (lf 882802290967740464) (lf 3178841) (lf 3178841)))) (node (node (node (lf 112710479126669) (lf 136349911810076) (lf 972886377069412422) (lf 112710479126669)) (node (lf 3288719403) (lf 8634112153373526245428) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 7305649318299359805448) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 891797393983979546) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10182981046450943836164) (lf 125358956118106) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1396180759026647062) (lf 8855446071655795523656) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1558297154224275482) (lf 8191020978444014092300) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 1071944679627227168) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 123155772080156) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 9150639019429028773972) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 891789697402585100) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522869) (lf 891803992664358950) (lf 3522869) (lf 3522869))) (node (node (lf 1368103) (lf 8412724198492798189612) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 9372063010803357253738) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574827) (lf 8191264177221939052564) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375461) (lf 999903583229689918) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597587) (lf 3375473) (lf 999917876880851032) (lf 1597587)) (node (lf 101166211170440) (lf 9371783757939645825076) (lf 101166211170440) (lf 101166211170440)) (node (lf 12175328513094859710530) (lf 111058526994506) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 132507192058063) (lf 828753600967917590) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695903) (lf 126455917625396) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 8265096210403906191418) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 972878683709308936) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583256) (lf 747685506053357600) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738724379) (lf 139654083887216) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532077) (lf 8634031101774372962380) (lf 1532077) (lf 1532077)) (node (lf 123710025195727) (lf 7010483400919983849484) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 909828290805055524) (lf 3195163) (lf 3195163))) (node (node (lf 6509830175) (lf 9371972895929856196636) (lf 6509830175) (lf 6509830175)) (node (lf 117111747322053) (lf 136354877866086) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 6125039689778361270292) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 7453340383171314171946) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 909831583702794302) (lf 11074084997)) (node (lf 129205167038635) (lf 8265096207105371308084) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921925) (lf 7305577260705321746440) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372022478413690945710) (lf 909809593470238742) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11879456909) (lf 126457259802696) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 9150611983537613340730) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 7453376393276635529224) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310257855) (lf 101165808025632) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120409073868947) (lf 8486313007608072929308) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 9150621000632472748108) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689952801) (lf 7305676342096147333132) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 7969903257133114802212) (lf 3227941) (lf 3227941))) (node (node (lf 2886000675) (lf 9371756731943835041836) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 8486529217773582450784) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 8191093040436098662420) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178833) (lf 855785096081817648) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13490004101) (lf 98966515908636) (lf 909834883848290372) (lf 13490004101)) (node (lf 1351106279510409228) (lf 9150566944242804670516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 693629116385280008) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 7453232287984164061210) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 128657088397396) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 8634031099575349706824) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930389) (lf 5903624713299868942348) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 7969885240535582031904) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397517) (lf 8633995046589074866204) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 9150593983432754987092) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 7231979437793722482700) (lf 6913024067) (lf 6913024067)) (node (lf 3457325) (lf 972878685722574886) (lf 3457325) (lf 3457325))) (node (node (lf 10773348923200854310916) (lf 8412670155297269645356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 8855491123045232099428) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098538) (lf 7305766418486741418004) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342681) (lf 891809490222497840) (lf 3342681) (lf 3342681)))) (node (node (node (lf 774704907479523460) (lf 116559775957036) (lf 972886378143219782) (lf 774704907479523460)) (node (lf 3154468903) (lf 9150639001836842729524) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 738665112659066888) (lf 62127843434569) (lf 62127843434569)) (node (lf 958517) (lf 84669375315994) (lf 958517) (lf 958517))) (node (node (lf 117108525670533) (lf 128657893703776) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 8634103157169387765832) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 6272568601973985820684) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 7453232293481722200100) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 131951865233436) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 9372062998708729348180) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604255219359170628) (lf 909804097522712588) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3522871) (lf 909818391173873702) (lf 3522871) (lf 3522871))) (node (node (lf 15503515811) (lf 8855464070661142249516) (lf 15503515811) (lf 15503515811)) (node (lf 57729259970569) (lf 909804098395127820) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856897071) (lf 81370840432660) (lf 62129856897071) (lf 62129856897071)) (node (lf 3506533) (lf 909834889216999492) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 872488965) (lf 3359091) (lf 7305793463174249873470) (lf 872488965)) (node (lf 32438747504683) (lf 8412616116499787612212) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410282221763) (lf 5903588682303826657288) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773485287) (lf 7453277321781414592534) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1140957193) (lf 139650057355316) (lf 1140957193) (lf 1140957193)) (node (lf 7583703057) (lf 9371900854828492554298) (lf 7583703057) (lf 7583703057)) (node (lf 14698569923) (lf 7453340364479616499720) (lf 14698569923) (lf 14698569923)) (node (lf 16712122552) (lf 765699902952259616) (lf 16712122552) (lf 16712122552))) (node (node (lf 10404224882845128286226) (lf 7822194192156302082076) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1417373) (lf 123158993305676) (lf 1417373) (lf 1417373)) (node (lf 140202833862815) (lf 720652911562194956) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326235) (lf 7969849213937586257956) (lf 3326235) (lf 3326235))) (node (node (lf 10625756950164884652048) (lf 9371981903129110954012) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111478853765) (lf 136355548954736) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 7305631310497920057364) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211591) (lf 8781505956480817807402) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 999903577189777470) (lf 13221601413)) (node (lf 837765199746654370) (lf 9150539922645040398388) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1495239061920104516) (lf 666607518621007880) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 6051252716781923729434) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 792721505079361672) (lf 116561923440716) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550840499) (lf 9371981919621785370682) (lf 12550840499) (lf 12550840499)) (node (lf 118761551708308) (lf 891787499989942280) (lf 118761551708308) (lf 118761551708308)) (node (lf 140204243140798) (lf 855771895499833376) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 981886983818403986) (lf 9371756723147742019612) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139650796044446) (lf 9372062994310682837068) (lf 139650796044446) (lf 139650796044446)) (node (lf 1585320401457250336) (lf 7010555458514021908492) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 90166933454884) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 109962706092076) (lf 15235063971) (lf 15235063971)) (node (lf 1468216364308684866) (lf 8634112177562782056544) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 62129454243913) (lf 828755799856988180) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293521) (lf 1071957878195994672) (lf 3293521) (lf 3293521)))) (node (node (node (lf 42333143932933) (lf 116558702215196) (lf 8191327254005001420868) (lf 42333143932933)) (node (lf 95119232770189) (lf 8634085131775761973300) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 7231844327605877866504) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 855785094605422618) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 1785946) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 119860189937736) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866671304) (lf 6493920523659648335884) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178761) (lf 8191264183819008819232) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 116558702215196) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 8855464092651374805076) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 8191210129628363997196) (lf 15772459235) (lf 15772459235)) (node (lf 3244337) (lf 7231979452087373643814) (lf 3244337) (lf 3244337))) (node (node (lf 15369281699) (lf 9150539918246993887276) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 9372026978707803340900) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 855765300040679444) (lf 131407411765419) (lf 131407411765419)) (node (lf 3211615) (lf 8781560002974881234992) (lf 3211615) (lf 3211615)))) (node (node (node (lf 918828892453707908) (lf 125355869110316) (lf 999910174259544138) (lf 918828892453707908)) (node (lf 7449468967) (lf 9372062981116543303732) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 747672310303211528) (lf 62128917192781) (lf 62128917192781)) (node (lf 991351) (lf 7305649331493499338784) (lf 991351) (lf 991351))) (node (node (lf 954862087519248530) (lf 126459138850916) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414162721943142426) (lf 8855473093253559795784) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122060489179290) (lf 6125012663782550487052) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293455) (lf 7305676355290286866468) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 8486484144393913319452) (lf 10805829787) (lf 10805829787)) (node (lf 46734412128261) (lf 136354072559706) (lf 46734412128261) (lf 46734412128261)) (node (lf 125909316706469) (lf 828744804740546580) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473723) (lf 1071947978161913894) (lf 3473723) (lf 3473723))) (node (node (lf 12416508069) (lf 9150620983040286703660) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745161) (lf 909817292534661156) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324303) (lf 5903651740395191353366) (lf 69826438324303) (lf 69826438324303)) (node (lf 3228009) (lf 909835988728627270) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p39307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec291cc8350e2948de05182510052018a91ac825106e1cdc39f875d2467075c0fa85b7054148c600b83b2a45f0604085522d8302026a915c019076546d68da8230a393144c04691c90fc548a6058845701191bf637e808ca44f0a9c04d52258c7e121a911c79d0dbd48863c7878d069d487e0a181a48f5720dc3d5521d8506026a3d0c08d0dee20d436f804f00064572156c2ad01351bee04686f70df620d441286df0f42485e90b83bea4370a1404d521987e2121290bc005009d4856238852ea42708c4003811ea42302dc227520f803e019a906d1af0e951b2e054845b0d95482e229835707ca0f02904c7b7090d481e05b86528e031c040465205811a1bdc41a86df009d480e29b90cca40346bc3dd46cb87d61b2a8ffc6f7011945768ae81f4a3fb0d7425d83aca3f70d741e651f9814e014a8fbc023009547d629b848aa2ef003404691770d8d47ce3f2874ea3e303348f651ef851218da8f6c18f02191e5e4128796a3d703348dc47a78f061e9a8f4c6f9011945e617b808d22f2047a866c08d0916433437b51e78512192a8f2d1cf069d478e04f8063009a47868d786eea3bf0bdc11551dd83120a1c1a0513b8ce244ea8edc32b06911dee41e877aa3b320443a651d78f821e0c37a51d580c6474e3a787e50de5474605b82652341473e4158788913322648e6c8d701d221aa8e5c69510771a9c414883d1075472640886fca35b19dc8d6513b8cf61a523edc83d0fb51de689d8778905720b441546ff8dfe02323e2c83d0f89471e15b82d08f0b0d243c28778a38b0adc167c677059d470e0c48344a38316e485b51bf857a0cd417e5189816a4622382c705106e1b828dec0b30da146ee047881aa373063408551b7817206928d6c2b7235946d604691770e911d1e41a8746a367209439f51b18e5a46be41286e2a35b0b3c0e282fca35721243bc518d8e92463415051a9806a43ea8d3c02100951bb641b86eca2b3456415050bd8cc21a9c85e881ea34b211c358514b8ce2452a3f7d0a90fdd459633091650fdd468e8798578a34300f403b519f836e465c116873d233b20dc3a4518b811a019437b88350dd51d0e051825105411b4601980768d8b1cec3a186c50da21b7c3d2918aa3371bec04646cb811a1bdc37d86c50d961b7c3d0918ba316013a8ccc8250f41465e0db81f4a32b0634088519382be06928c8c3570789463e376918d906e1d72387c8250e1d1d863688760a31700141e0518982be206a8c3c8350e1546160259157811a455c36f518390221c6a8b5d16b0e75460641a873aa2ff20dc38b479d906a1e728bec08d0df61b2c3d083bea2f702348bcc71722ef20dc37c51758e52067a8b9c0c922e3023437d916f8d961c3c0844741819a042a388c71110221d028b6c70b22d720d436f51698e56459e41b8704a2cb212440f51638da21d0a8b0c55122bf175436ec6dd1009201e425883d100d45763a1808d0da21bfa8adc28d04854566046875b22af20d437b481b807601da36cc6d9103545563409153908e1aba8a8c46d0a5d42be33d90aea29f11b42a2433f90961aba19ec33f012a0cf2899c6150d791dde1cb84bc8db71b6c3bb41c5a2661de20e1c1c3038a19ba29dd1410a75453626c869ca297211c862514980de113a8a3c36f089d451633e85c10d25431633d86b08dab1b5441d90c48ecf20f43b35143852e0d22423c8470dbb1b7441cc8390d4d450689487e8a27f43bc00d47858dba1e1289ec6830d6144ee36e878506951f1e3c2877190921dc236bc7c70dae20fe41f86a6a27314ec3e2883d0fd144de0cd834a8ed31da41a586d70f1144d6423913390921d92898c2d121e31a9c8788768a25f066c896c34b22571e1c894c6d510761a9a34bc6710d2d1f6641687c68e431f644248720a24f1a1c35e512581ba036c337512390921f62890c7d91092209a88fc82d0ed1447600a80170add446e0e4828f04814466146823ea22f0a2c12051158746111a889c6632223135c34e44978922125c1c1800d0f2620d4361510f8846111a886c683065e0baa885c00f002e0eb212ec1bb04ba08fa884c46d21b943261b290c8a20f119c1b28432a20b441466483e31975441687e8ccd07ce32e2881c2a10e7620d43ad5101811e024c29350ff88da063c29350fd87f20f8465f50fb8172016a87cc005000211541f083bf02121e8c87bc8110e2143d6339857d21e71a9c3f990f1905a20fa877c1bd037e19ba876c467079943ae2348432a1d3281c18b8ac4a1cf02e4872c1810349438e325865321c30a2486fc471013543760c285268d471a2435150db88a6122229fc5090a7d436605c8181034d435e05c840700b51f7641a87dc835f033407e41a9835e023c0d450d589b61a92869c6870d41434605e82b0a19f12143ce90cd906a1eda865c2890c694326233842a8a5307a42c445258a52025c29250c78d4e0d2441d883d0f0d431633886a6a187104c860c4ed217f1a9c3ec90bd909220e285dc28f048542e60e0823ea16f19c434a8579216b20a43f8c83d0fe142ce3538757103a2102858c5a7213142be34a90ad8d5e42ae41390a99092211a853c0dd027542965c284c91691428e338867f0d2d428624d909f893a006a84ec6710d2e1964167509b857a0c9417d509983820a2c0fd5097853a094a349c6710d25425623e84811651) (ReplayFast.packedGroup 6 0x1dd641687748fe720b43f94753907a1d4a364c8250d911ffe41287fe8fa720943e94737904a1cda383c8250e0d1fb641a91fe8d8720d436147a9906a203a3c7c8350f511e363c7878c8f031e3c3c0476f8f1e1dba3acc78f0eb11c9e3c787268fd71fb43f547cb8fda1f2a3dac7ed0f691c963f6872486b720741ad480b903a202a3d9c81d0f651fd640e87f48da721243694805909220123c1c7831029200e3c188028fcf1e0c3f347d78f061f5a3e0c7830f811e6e3c1879a8fcb1f9440948018fca200239cc7e50e711f8e40887e28fab20443ea472f90221cba363c8370d8d1e5641b87948e6b20dc39a46a7908a1a9a410c8430d4d207e42086a68cc3208c330479190421982369c81f0cc10d6e3c8835a801b1b4c00646cf8d9e0032366c6cd00191b26364800c8d8f1b1c00646c38d8600323abc16b0ead435e33b91c6a073060c8db4f738d1245323a7c54322111d26344869c8e770d94876471d8072435a37cc15f25051b467bc84591ee10236368808d1ec63f049328ebd1cce3e5c60686f9193e1c549438dd88e2b02b40b581b704e203140a28021234e1b7c41a86c30e2a1cec006871d0ead1be67e092651d7a399c0b58f97036e09c4088818f2072496c37c88370e9208b492a8fe88e3b04848cb8557092a0be434290bc811b1b448ea808d1ee639747a58f8b1a8605d413e82f7036e08c43a787e50e3a49fc917925e9ee7499493b8f7324f209cc0db9273021d3dce1398f4718fa3a4c69882f70152051c00f824d1ee549ae61c8149184d042e0c08740811b1b440468e5d1e963e2c0ba82f704fa06dc118874f0fca1c74085925f9d4e1d5c9438dc68eaf03140a2811e8217060408580c125010236368808d24f51cfe9438dc08dc715ac00d43b9903a1d5a046d1d50da249ac92f9277011a4a1c944408d84e606dc17b82310e9220dc37c874b104a1cfc37186c902ea031492c814518c602a4010808d232e003402784510b160d441dc83d7079e3b4a944c3471b414a1e066810ea50b02a48d35283816a0692940c0b5243e4962935d2650da1475636891d51cba49ac7a5527f8182033408f81491b8d49ae7c5827d036e0bdc1188749106e1be40ba926b1d4e3f64057808d08ae3f6c93ec18f022149ae0c090e70216050c0609258a3ab1b448ea926b24f7499493cc3471d3948d63a592350e9149ae932926aa4ef0d1c7255275849a3532939c0c1019a4964938d271028e051467452719a3a05246d0526f841a34a2935d26f1cc206dc139820d1ca2092c935822ca4df06dc13982f7046249bc1a38eb0a4df49ac125820d068e3a02936ceb1028a3732935c749106e1d7493580b1015a3b72935c27305420d1c77086411db949a6116874f0fca1bcc90f8062a4cf09341258d28a4cb0604088525982ea0bdc8ecd1d9023d47561398f471cae0bdc8ea925ea42714dc7ba47178e5e1cac40888370e9a1c5c90951d58302042c0668dbb0e3634c4051824d004e05247b9d1d5045d1c6e0b190e68da33dcc3688f631f821c6c7cb52558496083478e52539e3a08347f4471b9fd21c6c05890368e3706dc138820d1e3a40ec125822d0e9220dc81b875d0c820a82368c6d11e960b9c70f46d18da21c6c92a8273036e0b9c7018cfb05ee08c43a58749104a20dc39b873f0eba388c12680a3036e083470a8029232e0a840eb85b71c751c6e1398f471cae3864698817505ee0324126822f0e921d3c41b87e50df21c7408f8143028e3a4c05c81a5030a494c7ba46d18e361b4492ac2e71c391b4636882e71c051b460db827305ee08c43a4874f106e1f943ae871d0da202c41738e368da30bdc0ba827305ce496492a80b30da2092471d82a10c8238da38dce570e3602c47b8471b9c3203240ba8f4705ee09cc9328143023e1c6c408874d046206d477b820d1ea5499605982730da246841248749106e1d741508f7724c319047b84f739ee63f047338c9f24c238aa92bc24924ad498e0c281a4a4c302a49148053206e0ff481d5229819205cc385c6df106a1c2c08446f7a452115c29b86f7106a1edc14e8488a4bb04848b7d16f0e31496e9149036a4af496c1165249906a1c540904f739ee649247a58f4718fa395c70c82f702ea032492b811f24ba497e1a38e92a4bb050c13980b524b64686118822f036a09248d08ef6a4b745bc3a5525781520bdc13987190e36209440886e30e9a08c4001804aa4933dcc13e82e71c06387c70e817505ee06dc11887490e9e20dc3f286f90e3a492471c925724b30d1c705525782ea02d40c281a524ab050c0af811f018a3602924d2291c6d49060c28543034d3dce92492411e963d1c63e8e571a6209cc17b80a902ea007c126822f0e961d243a78825106e1f9437186f90de6018c0a181471d2649547ba81a90a863dcc7b883fb009949561399253a4523dc2920c2e72482380a928c351077a162c228924f87aa3f42926c1850a5d492e22b8faca4933d8c7e08e671f2e327c7158d5904e206dc0548173003e0934116874b0e92209441b86e30df21d74027808d054211dc81b51d9a3b208c2923c543248b061429652438c1e1b028ecd1d90e3549060ba827d05ce387c6228e1d19f602a417b81b7003e0934118874b0e92209441b86e30df21d74027808d054211dc71b523f8cca1afa91ecf5324770b9c71147b18f06)) (q (ReplayFast.packedGroup 6 0x47cc116824900f6111c20192a0a1072fec0468def028a00cc8d381b702d6420c124807724c2084a841c0ad04de08b48c6874d0e5e402423cc479033d0b365fd91a7011a0b34048808f01663304056816b036e09bc841927f8dfe47cc93f508388ae11646618cc71be71ae41a14837849220da166c08d234e2fec1668df3015a05ac660803b036e09bc84186ff23e608b4949c24902ca01da93cccc12107114422b8459198649e46634df3a3d600ec9498143041a016c05692c907ae05ac0db8df321054b260db826f0002032470a8e3b049648d41165083815a09bc37f87ed23e61edc116824904960a7403d8f35086a121a6f9c1b704de11446f9822d04963cd422b84591e7249e479e4df3815a05ac0db826f0e961d348d991830e5e465c090819f09d2141c6f984052106115423c8f2d258b092c8c65083a106064483f5293a52646f2953c50724b942260b5874d233a460c39791e90242067c22884e90a0e14c466181910a4d421622c863f0dfe1f943044df39be6064483f8539210937ce298845101360a546f984590a7242226f9c52720fd37be2288ded08ae11646f78df324f3064493c42cd82d606dc13782cd016630e40a280c523b20bd493dc08f01220cea93bd2a706753cde8ca8c44859b06dc13782cd045a092c79b5275a1e20b3a79bc2491e6e31c401e807724c30c74930829d24f549862f3855f0ada07b279bc1930066016c03d820d1e763cd432084470ca6101c79b854b0a7223e2166c26f015a05ac8ce91e90e9a460c1668c3919821d5c22b845905ea330c9308cc6859b06dc137874b2366465c3a69183015a05ac019820d059a4634124824b00f636cc79d8f35086a1d5c2c986f705ea3cf479c92618d720cf2166c26f015a05ac8ce91e90e9a1cbc9308145033e11e4166526986ba0f525fdc08d064649dc5fd9275234e0234934809125894b1e025801f1a994b160c180a904de4b0436f804b00a6007c961cd7507fa35da960c1b70e8e49fa95fc3fd1ae94af605481b704de2044116918d0e9616fc92f5269a34e06dc93a808d030649a45fd92bd1a9949a6054826f049a007c93452bd830606b40d28319063a0cf419d82f3052a1a1c35d85430d3949fe8fa823097f749fc93a808d17f647ac70580c902e602a476e870b00a60ff477052bb85ea047a6d0c2df04d249525fdd27f24ea4abc740803d17f602a48d381b704de02346d080c5250a008436f86e123021d1c3619167232e08b411885570d0a092417c92b105ea050c08a80770fda024404783451dba116422b8ee30d723b7a95cd0ef03d94ade8d7804ea56b11bc959c35d079d43b605483fb21d94ac607692b101dd4abe054826f049647fa5ffc1b704de4abc1258db317fe031494280210dbe1b848c087470d86459c8cb82310aae03b4077868505f24ac68e284930da61d92957c0a9036e09bc8ff822d1b661d2c8d79284859b30546f68f35018a0b32956c6b906814aae6ba91d51e694aa622a8ed2a54f0a5435d52a1a01e165c7ff5083a102165c2c990672536420a94fc531035949d693a929f25414a962cb92a386a60f02950c0a3016235d294fd275016249fc76e528d81320cea93ad1a7011a0c8c946927524ef2fec8965275836e09bc93a8c27049a08b43a591f30e1e1bcc93b810b188a4a560b980c9021149de613926b252a30e293ac18324ee083493a81b706eb0dd48c65277817206940a19276a53b153c85b5277836e499c8c6826f24ee47546bb86411ae94a6e14a929988de026a94ac02700c54a36046928d251e318c94a929782ca46f294ac16525270c6c059803b00f2016c0829291872e111a947c1830df14a368d3927f251a318a8c6c26f231a08b2946cda1018a2fec94691bd02860b34740820d1d610b360db826f04962044166822ca51b06dc137824904d208b4740802d246a3b8293fd27f01194a2e3db8484a51300f405a82692507058c03b52818d720a541a1527f816a060c0b181a4859b06dc137874b0d0a1cdc38391f3005a48d4166527b8ca6243a93cc2950135459614a833a86eb49e480742cd805a1b3c0ea81d701de155c16683750aee124c8b252798c82402293bcf3b0c823cd2930cdf10c8237b28fac2f5067546de891850709d9469e8d38e93011a46dc8fa8c7ca4bf46bc029525ba35e012a8fad1f51b7647ac70c80ad2452014c7b8925987fa3dda92ac03b020a03ec03f8015222a07b290cc0c900961b7c8c38812a41b0bac8948772a3ff06d4011822d241a012a8fac0ad02d6300c1378145018a008402586df0dc21b9491c87ed22ce1cbc09080ef033e1244860c507218146de8d391b6a3ab00a40da91c780c6474c11651b79d2602b47a9826f041a3bdc7bb824b036a08b48ce875d24c20a828d3c08d0646064c601912ca33f0d8c1b0866ea1fb05dc3f650ed8c7e11642434849804203140b9870b009521160ea87370e95210e0a4882c9083455c942483d8f6a208241bc14300ed20d69258fae905b031441146f781621bda412c17722e5125e24a8496904709e492c481d8156486240ac45723e9204e0b68108902309dc8cf480f87f643f22bdc6730af50b4e33b82d285a319dc16842d58cee0b52259c675096512c633a84b0895f19d425746958ce21a5234cc6710d3112b633a84ac8afb19cc2be45778ce615da2bcc6730af1) (q (ReplayFast.packedGroup 6 0x7c5fb8dc723d63cf470f4d099a863d2c13b8e5d1d4e051c0508c09041a3c32604c24f23a921067c58e5d1a862104646809f003e2fdc6e391eb1c3e05cc79e4bf798120524062801f013e06dc13b804b0dbe1b848c087470d86459c8cb822d04621a142ab824f05f24ac2420cf8b04ee350c10690391e1a050c12791d5014a3f6223cc2cd011a120c1388841015a11e472c8d09036e0934116874b235e2fdc6298d77803e012a5fbc0ad1cb206dc1388d09049a08b41068e51005248d473a447988f22fdc69c801f028e301c0b580ad0646012c36f86e12472459c35387811aee37048f58e1d0192426c08f4d77818a1d5c0768c15856e0bea5fbc271036e2fdc00f8c1497ef2fdc38a8ce923d602b467d8d7724524afc0294479815a11e469c8c87028e08347ee80291e0141f621e80649fbb09c41068fb11e0206cc12880630dde1bcc39b91b30ec248ca23cc1b704e241f47ee8479184e311401391eb187111e6056847923d633ec126814723aa083470a4479815a064c23c507d836e09c483e80c9015a309c1268147211208b283ec1b7015a09c41069267231a41f40a391d52556190479d507d9aea34a4125918d0c8235da23cd27120fa11e4013926e88f3064c938816b015a33a46f6824d045a46343a6919d0e5e11e48f4507d849647540168ce89fbb06dc0568271182a309c93781b704e2092c11692351aed30560568147049a471a420c48304e20b3404688411cb2342472581b7049a028c116874b23e646bc3798c1518a6007c027920f231a11f47384c15841a40e4728814323a9210624182cd011a2fec69c8e9d1082321c0c180a3182a044470e4c15803e48a40254841814609c410690391e02050c0d982510052018c37786f30e6e46cc3b081d703ea0a842db8fb08907395c8d38f46859b023424182cd1e9639747c58c8d182a3a9c4208fd89fa30b3c3b3878706913cf60648277036e012c36f91810fda1b0c92891969083029c0b58f3d1c3e06348f588411b8d3f2e29c819e90830084053816b04ee012c36f884101224b0279ec0c91e7a00947e58fd10dbe014c1fe8fdc9fa309dc8c087ed232e114422a858b24d23f4279ec277036e012c36f91810fda1b0c8cb845108aa0d4479e4c159cba3e2c37c928f1c3e371c0108c149f5f0424366d0f70d9930560b98c149e7b162c9274c15816a3f64420c0ab04ee012c36f91650fd90b36241808d059a3d1c6438271015221046e08c151f5937ce38591f6982b47ac70e8e5902e63054925845908ae02440478fb31be63eba6c7c5010a5d30563f686df00a60ff47d848419f5a02a472c827110823a740b592850dbe48e43f687572496116422b82f50122023c7d992ad1f5d21060548e5904e202d492586f91c3a05cc42046f983060442364c0c910250b3637c86c9090602341668c531ce2380c73a4bffa35620e2166c6f9016a363c364808d059a2ffc8f5803b013a4abc23b907d1c063cf40378e3b182a48a40258053004a0f5c1f2905723fa41aa79ec249007605ac04e808f012209bc03f84350dee421c79c83430d521ae48428f3ca10f0b7c92a507d88ee09249578f3505be059492a4fdf80320eba5ffcbff1fbe380e04e808f012209bc1fe80531b434b0436f4d8f97f6392a60ac0ad182a440c1fe83fb210d3056056908120fa48a41ff805288ef05ac05681b704de08b440884770e9646742c591af23d2014c22883bb07ae0f4c8334bff982a1c546f646f98d92120c04683230df2314c5ff8d8f255e36847284bff836e09bc0109285255e1b7c3708e5123021d1c8b3803d232e08b41188685049246b415e807705fa050c3be80ed0eea030c17646f98df21b241668e03007600f45ff447784de08b48c6874b233a46bc8f4847700a536ce00283be97ff4abc5ff81451b65380e7019175255e3cec6d0c1651b4145d694992bca20748a40294e039c063f7e60b87151be1380e95e824900ee050c9308bfe8df31b240db826f090602341918bfb18a6392c0c181a50df2050c6c781110042380c06192af250a1b7c370874722ce08c48d680ec9fb709c42c9863d220607d2364d1a71cad120e04686c91e963f6405991651cba3e2c13b81b70066016c1eb8fdd09063a9c0b580af1fbe092403d843522ba1fb48ba87b70322121429b8fdaa2cb115c96281911fb53f7e13b81b7045a20448ce917523d2064422b8fda890702cc0198fdd00b60f5c7c58277036e39740c19039035a057c0a185310222371c70f80c502e6476417a91751022465c124874500f61f0421a92c5090618ec8b28fdea58b114422c809b052a3f7a8bac5930b2e3f7c94d8fd08d9302349628f470d923eb27d0c7ed22e91b260588e5904e200cc059805b041a0f5c7d88f010c823e84124807700f610d43648e9d02d64824925d24b259606447d752098fda4822965c45108b2026c14a8fb28d93050c0d98641016239641388c07030606b48c48531022237042468e1d018a00b43dd87b902e61b248d9917f023e07d409082bd0d0a163c24a909b0f0219827d0c1b304e20a843af8737236607d42cb8fa708063e84018857503ad4b169658e571ce206dc058820d1cea394432092c4a59701241664375836e0dd2964c2950c690dd60199293015a0dd2950c4ab01dd420e019805b17f602b40b591a7036e09bc84186ff22ba) (ReplayFast.packedGroup 6 0x385400f8c08992735e41738fe9019237cc638c2091e3930268e88cfa8e2f092413291ff1e39032e10f808d01961c5c16648258c4a1aea38dc4571ce11c5e13b81b70e36023c05d80b7017a309c631814702d61c5c62291eb1f7230e417a80c523b11c5e0b5828704ee06dc38b471b8e363cdc6498277104a309c6298c63028e30241048c7098a7060c601d21f0e9920960648173050e09dc0db8c0323b20bd419d81911986209422b8cc09807314c064817304ee06dc92b8c0298a705cc143818324f2314a38dc71b1c3209dc1078f631e8d3f662af85809ec7051c7584e1984ee083c70c90e702863d1e604820b1e2d38660c18277243e30243a68f628e371c6c7a38e189f7306347c5c28706753d1e38d818d050e026c22882771e8e05ac0bb8edf0de611b47718edd1da6166c8cb87450f06181c31d8ee09e8f063471cc2871f7138667ba820f17e60a1c13b8e191f16382c7dc81911c723d1c37e872f033e14dc8044f4783223d1c71c4f8b841e2fcc1438f8a9f73026c2288c529f1709dc0db80c923b20bd419d8191201a3d1c4124e1982863cf25f9c16b02e6382a38dcbf30e363dd2629c277036e49fa5f9d039028638643a6c183050e09dc0db81730e2f0324283d1f523b1032e10f8277036e023406580bb016e02f46298c9f18c6309c6988cc105ee051c38b91d904623f740cf8001233a1bac8f4847300c9032e04680cb059b314c1078e608197087c13b81b7011a0b342838d311b763e2c5f98c9f18c60bdc41187170462032c0cf874d233a460c8f48839236e048a7c5c2771812082c1078f169ec7082c70a4dbb80ba09dc0db8143028e49c46318ebd006a0bdc118874b0e6e0b9c7059273041603ec74082cb0052093c0ea4507836e331c2838c9f10860b9c61c810b1889141e13b8c0924a606dc41180c1245e141a663c143198e327c17390e51889331e7b190e70a0f083c91e42cd843e09dc0db808d059a36ec6988f8b193e318c17b82e70e2e08c4622819f0e9a4674298918323d2048c22884e90a0e330c0c790ff013632dc1448463198d3e2e10f808d1caf3d8c0db882305ce03040878e19841e388a6ddc2cd043e06dc6dd8c9f184e208c17380c5188a30e40c091929b770b3410f81b71b76356441182e7018248bc67d4dbb859a087c046820f1b76057c6bacfe9036e208c0628dcc859b023410f82cd1c3235d472b8f75841e353272bcd31028609dc0db91bd049208b48ce91e91cae3d8e1078fe89caf114404d8e57031e083c8068f4788ae402272bc20f247538661668143043e09dc0db8dbb193e0bdc0ba8231233a47a41738451245a31126ddc21f011a439c107923b1fd135e60ba81731c550b360a1821f011a1b441668d75984e1b261338c02859b0a2413b81b70d920b346ba46c982861b22698c17502d63af2601c143237a01dc631803b028a30e2368c09503491b2615191bc859b35646bc82f702ea11648da421f811a395c7a382cd18fa1b2469886d11b763d8c7498e1902d6027c00f8c0300961b7c37086e524721bb43978063033e087c08f81231072032c8918f710a6e13b27b1c08d1cae0b3463e86c91a621b446dd8287013e007c05e81831c32022c02586e10dd21bb43e0806304920ac431c8f7124b24a7c2454e19811a3d1c16686c91a621b4472b8e1918f93bde2a7857a9aef027c6bb4e199b76027c6048ef704123d4a6ddc143028e3a4c05e8fd88da30b3463e86c91a62027c7a38e571ec6420c72b8f47059a31f43648d31013e007c046804b028e3a4c05e81431ec605d417b8279013e1b7c37487470fda1f04117824900c21b4415886391eee3dc41fe8457091a3dd4298818503551b4614486d08d93023405b82cd18fa395c7a38f8b1d26029c7dc90831ec60a1c364802300423bdc6dd816523a11b26053816b00961b7c37291af230e1cbc0cf90870d923862844c1910675421e0c6809b08a2466c13d8f790de6484c7b85085a1821fb2841cfdd0dbe012c000800310453f7617b827924721d1c7ff800704613ee605b8143028a36ec01d826700ed3e2e7ee82cd18fa02347dc815f1b76008484186df1f15420e72b80c51e8e48e47ff8f63050e060c37c8e19067605cc95d4fff85ee05d408f4fdd82863ee604680b71cae3d1c1668fb91ec63f660c181a49f7331f48e88ef7004602dc13c82f723421d2c8d78f8b809602ac7b842cd859a3d4a7a5c1910de53cf613391bc9e1b14e42424ea786a60efa73ac61101350b36107808d859a02347dc4e5d808a0eb270fc58b079d380e08680170799371e0cf80651a871bb4395408d859a02347c84d09a33e0ec2646c46d07a92fee13885930c7a181a38ac35b0f211bce14a90de890711b41e944798abe179a23bc7070ddd11d62b285b0811b0b347308483036e09c4046824d045a47cc37980a3059a2fec0b581470dfe01a4804847523190236166808d1cc10dd60299201090902361668d4d17f6120c166808d06ea324c38a847708f11bde8d8819e88ef11dc8048e03201d11de38a803b02d602b4138900908ee092403d843524521bdc0258053201a00941eb83e51fee3ffc5fbc35d108311b41e6471598161c546e64479a3d6388a1bac479059a120c1ba8bfa88f302cc166908286eb02cc1ba42cd811a0b3423c8f4b1cba3e2c6a188411d4e05ac0508d09191a)))) (q (q (ReplayFast.packedGroup 6 0x1e7a64fc35707d6309a649d1870dd531c601280a907ee013a629c5650bc1311601283df184f0f0460bd223009930360198078981703549174c09830e035409c4c0789ea429a601c5650c652fce0318d43033d212606d82bf0271210e33790ef003615840f64835819e05fc0aa8138905b0294015843d00cd1e4609c813d01ba13ea3a6c24b036a463239fc18303591ce6011804e88eb18d423a86328dc715b4371471b89d2149a37cc6f908ae118483346f9a0fe1154834459d802e034406983d50a0f16742d1866e859b15bc337421f850e0ac208cc36906ce19ba08ac27922f1032e39c86ce811b032c08a808d190e02ac7d6410787d6165c028916b03e902360468107022b032c08c80ab1ce2032c08c809f014e020c04e821f011a0b3468e81150a0e35640c191eb180633ea283c2e7021633ea08acce9018a04546ac8183050e008496086df2586014208ac1b71046050c17390e502290b3616680cb023202ac053808d1dba099c8c442e9a47a3fa2166c0cb0232087c04682cd0156029c76e8081010602740c186f905d2487c1438183018a06dc28346c9a33e0eb2174c18318063602166c0cb023202ac0538edd01960464055809d043e06dc81b8ded018a208c0a182e721ca38da08cc08d059a032c04e821f011a046436482e90e36309c0508c6323d6314c622471b841e353405290088e2f099c94b46c985d21b249358c270142318c3a68f368d93083c3648d4d01423ac2364c20f050e060c36490e70e2b0c6419d46c98306027490f874d1c450ba6174809d0d92318c0578cc08d93060c37c8c0318890ba6174820f1d6202bc80442e982c63cf2172d0e30a89046617482e5043e023472b928702310ba610f80cb013a02346638dbb05d23dd461342e9811a087c065809d198e027436442e5843e0234065809d05ca35d410f81b7011a032c04e82e5041e327c4168c3885cb0b94663926c85cb0b941078c39028a318a172c14321ca083c08ccc9f05ce3112065c08d0196046417282e91f2111ce30d86ba877b124427642e99cb20ba46e091eb1c3a03240b982091be63c02174c02100961b7c91c8e591092387437c8fb91d3a0bd43ab42e581963e44065821f0232023472c8f9708e634e400f804b0dc2459c376817504fa1b7c3f6918105ce387460382091e0206cc0fa82e505d20ef439f44739f2e396405b827d02ea0b9c70e82091e023ec40d991f70dbe46043f681f508a2164c7d982890136063c41a43bb8cc61a7a0ecc40500b50466065808d190e041e1078f908197087c04680cb020e0464730828704ee082472891f703b21b7c0b492c083b30a1c13b91f70dbe1fb4960871b032239ca08cc47303b204640b4828704ee0eea239c11902e605dc0b4828704ee11cc38a92c10dbe014c3c880b7050e0ff41f28e3b0e2e4a2479c846d1e591e469448f348e2b02dc0bb816b011205a4143827717e63b7c38b86f308da3b8c76e8ed30b360f94362919688e705a414382771b4247da0ecc11902d20a1c13b92c10dbe47dc23980528233076408c466188ae1fb208cc11906460a5c60590c687774b0436f92c6823306dc13b83bb04620bd41438fb9092608240db8277077608b43c887150dbe1b943f692c10e5e064474081191c2a198479c47918046093c67d92191a391c568fb804b003e34a2249c28706e3060c19d41d986e209dc24986df036e1d1c116824904620bd40ec8eb10e2a37346058c928e2b0a1c38a833a8e2f063404d41d989261b7c8c08277232e06dc3a3822d049208c417a86e10f2a1cd48b387ed230e02dc1438fb905620cec19e82090e2a37bc0108717028605140ec8e808e2f031407686771926042470541d98e2e092403b807d007e10d42c481d88e2f3b8460b8c9283b303140db859303b203b433b81d3192626443078ee283b305140ec8ec88e2b05948dd4661833e03249534493a3ee012c029802108e63c5c8e881651be20ff46f6447384123cec1fe8f3486e3060c05b8e38820f032c083808d043e399c7308277036e0dc436f8747064a08c21b8d1f7041239420ecc0230aea0fdc0ec80e907110d6e00f83f1087a013417cd1e100c9046669481471d01045667d88431b01041e065821f04ee06dc0468c09020e11cc0ba8d31181a19846ac801f00961b7c37091810e8e1bb48b3919704621a1417c81150232042c03286c31bb2155c077849306e21e441ad8597207519860ba8c0d1a6209dc0db871723123764062802100961b7c37091810e8e1b0c8b391970462155c34282f9022a03bc24986610db60bb2239c08d043e032c6048277036e1c541dd823105ee0be46068d59003e012c36f86e10dca46043f686ed22ce1cbc8cb8685077a37640858ebd028e01940cf8473206d0ef691c83bc877709dc3a5919d235e46cc8f4804b00a6465c2288025003e0f5c1dd858b1ace4acc6b64715811a087c0658c090e2a3fa438a8107052e31c413b81b723ee1b7c8c08747232e08c434282f905da1f1c1a44c9384ee06dc0628021028a012c36f86e524721b0c3978121033e1254842471584ee06dc17b90830462050c3a5919d23a246bc8d991e923ee012c029919708a200941eb83bb0b163c9c9598f2c877b03140a486c3024201940778557077a12541b88714981309dc0db8c931c560bdc841823102861d2c8d791f70096) (q (ReplayFast.packedGroup 6 0x4d5a9b8c32b21894dbe33d8d74907720ec34c536d86320d028b9c3570829312e0b99172985720a4614c767059d307660e8c2b1836051c6144c1d983a307c0a48c4a983b052c0a28c1c88ef019423b80ee984f002c0018c26a6d70094026838526d31e543705367998601929b2c3e507c633429b1d1f70dbe07cc3f64fd1856a3f42622c35318893e0e3ca8382980716c460185b29f0303f418e81009edb4d8c7c08f6d0b223e0a9b1d36320f2164c83d53638b2e166c8495361865e44f49afc34926bb1e34429535b8f9a435a9acc55d0b61485e37287a307ca485a9abc27122b91b1636281f4a6ab19a433681caa6a70d4c1ed83bea6a306cc9a7c27f03e94d3624292b7a56e1eea9a5c0330166016a9a4c453086e10541c193478f2e1eb29a2c46f079d4d0e04b809303594d0631085650b554cfe222933d86be10aa99dc0c50292048227ac4f502811ebe20b86070fca1eba99cc31900ed4cde2758126a66b05ec37f5333816a055c03b533186da19ba997c4f721914cb625d840ca4bb05cc064814524b94b6e96d8606a65711ac2ed836d08594ca640585d4a64f33ec2255325912a219c991c0e911a51fc641487f10aed1c86390814ea6431a1c34e531f8c2a4c7634586baa63713643bb531986f64c5e2a88576a5a3195c32c92d0a62b0de42e38576a627060c8d353118cf61a4a780c37b1e0112a632d84a90af51136211844ca61f15742c04f3b8b0616040228f3aa61b0184221c81f0f66110a404c55110121752985c50909d94c262f685550ba94c1e037844aa60b0e3c1d0801aa463003c9185303865e0d2a980c03f00fd3c2633b8f08a5ff3d147a985d31eb93c762a885790ff33c743fc52fd8ce213346ba52fb8d0a155485e51338d1644ca97cc3230d794bde33a82bd066a4a82699c2511a654bd6343869ea5e71a2434f52f186ae45da977d1410a794bb685486aea5d70cd484252e98f9612b2973c6711ae94b9634b92a7a54e20a26ccc1e90b05361e6cc8d87028e3382971c671099235d2970c57925bf1fd43b552dd856a0b4296dc7e50dfd4b6633886a6a5af36540a38cd8a5ab35841278f2282a305443534d3f849e092c69f4f09a1e24712692cd25049a3c22969c5510af1396633884c9104220fc3e58e58a5a312bc967c2d10f9b1dbc3e64643903e1b64321477f90161dfa966c81f0fea15da965c01f193f116c64f52af8dba175a323c81f0db2191a681cd031b374abc6cd81491a2d340e6818e44a58f42fc27752c5a58a0bb26c4c76f1b114b1636d8832a5870adc89852c1803e01348f0920ea57f0c9489652bd8992492a685c14b028a342a36bc6d709594ac6307864e9b8319c46e04d8990661a52681cd890296340a957c145028e338a955c03f00f54a9e33b9128a2ab17ec8aa52a1844620e48d582faa53f071c0e4866ea52f09bc37f52938b360f0a947c45d0fd9417e13e817d23353b3e29985149ab310dc21e8d589d9b3b3429985391d9d3b3682f85371d994a1e05b825b00f54a160c4830f027149fe34086aea4f302f4939c183013549be05e926d830a026a935c46f07a5499e141825924c306ec11f525b9aa6009c6ea5259806e016a57fc5c70b862bfa57cc5bd0b8216e457c52578aa215ea92ad0990429494e0228d08a4a310e421b8ce4a49f19c4925c83b214548f614e90c6a47736042eb52338db220ba711ce232145488e34091a4982f305c1df521f816a33aa90cc45507ca484e60b83c2a3ff092c11551fd8ba61d328f5c01f087201928a3c029228d47669008486a3ab496c37751c7a3c2018a8dbc02f254146d62e98608a34f0a3404d470587ea12ac382804ca343030c0648cd48e0b1c14077519381b605028c6c6c70dc145be0b9916f023d45e6022801aa2eb06d4127822aa2d709bc0da824b0459459623185910781451e21c825100ce440e8c782a0a1ff061c872c0d502193dd62338f74a1bf0624187828d067543061879118a10f02dc03d4789a23e1e22842c2230bde3e7a841c33520ff428c85586b0a01b153c2bc4fb98a7a21463f58850820b033c09c40ff820a003c07f4fb38bde1aba7d8c3990b013eb633485809f2f12643bb4f91893212f27bac365079d054639381509ec719d440f4f478cea1b5c25748098aee1fcc40443b58dae12ca1d5c3ab00260ed279ec03f088a3cee1af83ac9e6f1a7433185829e4f0ad478ec76f059d3c5e24c84be907b20f422046d58daa20a47304f018f8a1fc42bb865b09593b8e24c84c09dbf0e742614ec9856a0cbc1764ebd903e202c2ec4eb183be006a3a8c8050ea13a761d185869d0313142a24e738abe1782738c42309f5399e2b1801a9cc319ec34b4e59905612bc32b86969caf19542bb4e518ac6158400d4e39a28e12b2156c49909f50a9615282ac9c6f187430d8e2d9c3a151a715c61d0135388e8e7834a9c3b068c0d0809a9c3302f40d24e158326151a705c39d09793816191834a9be708dc2f14def8e4e1a9a6ecc55f0b05370641d86929b77183c32542ff856e0bfa6d0c1bb0481360641588089af319e46bac83b0d2d35b60cd814e9acf0a3418791c29a8746648cd4d3988be1fb2698c0b5013534a61ae84010799347601f807899f710bc219835f089d331e67d8173198d33ee67d8e0102f639a267dc17902ea05f47024cc782ee05d47164cc38dda) (ReplayFast.packedGroup 6 0xcbc5f052d18cee4b446ba54b986ca119c216502fa07a40bc1ec9022a96f29aca0e8a76a96b11ac31b54b38a120cbc8a554b18bd64582a57c551234530ae15a8c2aa95b066c47954ab80b60852a54d0a1097a12fc1af94a781e6006a511c5c30b8e288aa43d4870035529604b8342a947066c4355121a24213c2a50c4e5097d2c1e2e185c5160d527e009948786be521aa4ec5c521e9526e009835f292d526633d92e4a92f1304a4ac0cf01f5524e0d28546a92319c43398a6aa91f0e5ca4480cf098152361928e22a9170cbc7115489872e521e07d84c0a90b13245c05483a3ca1a5aa40c683065e1abaa3fc01700260402152c2a50c9d4b0e07492c2a8fb071460a52c38cee4b0a984c46b051e4c22a3dc68b0b6951c61b69470a8a30724a285309848e00642194d818cfa36049844ae589962b92a3cc4cb15cd2bbe26484cb15dd51de1cc930ea8eb061c06a813aa8e707341b785868ed31da496e547186be1602a37c8290d3151b626490a2a8d7153c9ec5469973a132434b88330f1a44dc4ba5467873250da985c54f0b6e4b3285fd0bf26155186a308b6ca8cb137c35254638d1216aaa30c5f516c9517e2f785fb16cd51760748870a61712449854b018d0e11ca407cb01101d516e0589208a39f0d3c8e78694a8b311ac3275457812a06b217fc2ff038a47125b5c5ed16d551561958aa2a8a713143504e5981d23962a28c1bb0b0538e633a88210f9638e2a27c39b089d5136074937ea7174e2c851544b8cba0b42a24c4e30a89511e88f82d0a88b19c433a8a3ea88717d493f54418a8e05fc0d2543f82fe026aa1ec3a7089d44ee8948829227550ee2f5864ca62344a441493109bdf37bca165439a1e20b52a1bc1e50b1150d626384c9160d50ce0f28582a863066ca17c481228150b60cd814ca857131c50d542983820a2c12354278d0e1afaa12c0cf02052ba626384c915d1508e26388b0a84305fc0d5541f8556194aa0ec6731be93b362578ebd8cbe0b426fac5511d79054633a80e902a136962628df50a6614e476684ab1b4937d66fa905b0a6a3b2aa0dc4c7099228926fac4ab1bea14d46d153b9833645029a6c0ab26991ebe22f87aea1071a0c8414bf381422fca08ac175022903c601780f08fe316e43f85349815a4ee26e3c0a11b8d485e05592169a7f0d549a44d259a7e3492a0cc0a7033d3b3e22b8ecea43302ac90c459d88de16729fdc66b27f54e8e01493a2a7070fac9c1533782ee4cda949c46325252bfe2dc8afea0fb029483e5279850e49e28b7c0c922dd0d6e052835aa3bf09e48ef4815815e20528f1c01f23c542be33890aea7d3114c9f4452b831614aaa0bc18b278d4f7605b93dca75f009c9d754158b6e40329e2c32f22794a060c89280a41f027c90744f5831613d288dc28d2789301e0c58c068bbb177488d50b9851642e212ad0b304a9504e01e81eca823090414782830ca1503e217842d09320d7c260540d8b361b12a05c12f09fd5026238828f0135501e2368d28a80b074c12a540386fa20f2a00c4d50a894ffe09793f0a7fb199435040f1895603c29fdc313062e446a941c0b5250536066c08696a46719ac2d846498c9248cc34c53f981521b12613c46b051e177c31846c5984e1b129fbc04102054fd61be9256a7e717142df85c917a54e5e1f2938ea70f4e1c58185ed16114e1e2fa85ef15f944162ae85aa96032c04882480f960233344078cce96034e5c9c34afb8b6e17142e18b0095f32bec57c8af4a38f007c8e344f581ba13d2379c0b30de530360598c0c93ab27bc1be89d4a7e3126427e53ef831604129f6c66f233e4fae2b4801aa7d30d5421b8414a22f070488b51c7813e471c02553e780620fbc2ba83848a5711a427b852aa7cb03548dc53e38ad610842f053e1831a0d0a317c1b903f518b631680990c5d36b66e18c31041636b29efc2730162433632090cca7bb096c9edc03f00ed1fc633e854f0fe14f6615a90bc8fe31fc434a534f8b364d3a9dcc14b27714f5e0ab8078a7ab124425653d382b2112c9e8c4fd08654f3e35690ab0d2d371e0138dc6a79b1cf40fa53cb88960eb28a0d1410a814f2630685aea78f13dc09d53c5860609729e1c16d015a45c294bc22b23e64a5a9e0c16d277f030c08453bd82f604229ddcf1707594ee61288062a76f0a741a7538fa71e0fc41fb9072a76b08242c153b3863e01ea37bc16d014e1bda9d7c14b275d4ec60db86c6a75f028403253ad81de1c1c38c4dc78296371a9d5c665097d11de01380a108ed4ea633484c0a74f0e8c7d684c098bf317c63283d918c14e961f78cb8a7070f8c9c146f78dee012a9d1c25100cd4e3e9c7904ea74314443f38712a73f088c84d539d8bea0cbc93f537da6fa30c228ac7130fce14529cdc0a904e21fb48b886df0002012a8fbd1e123ed4e660db915ca72f0fa41f583e52119465e13b9196a72b0b9c7b7475d8e6a1d729c9c67f1b124b729c8c61f0d794e3e1fe9052a71b3b1c1f28ecaa71720a49c4c76725b94e1e9c383fb07fa41da9c3d06f07fe41ca9c2cc371bd20ff46f5538387ba32ba9c0c55d0b054dfe87892dc8b670f7c82e45af8b66198c2d7537d9b960fac6ea537b87fe0fa48024e4987d6406223bc14b08ed341e6838e490292346a683c14b028a341a9bcc67b0d594dde21185e0a6eb01d422753738366))) (q (ReplayFast.packedGroup 6 0x1e343b786db21520ad4341832f2606520417682d1069218042ff80c327851c9e4ae92210e4e4ca42a28319098a4272994c31926514cc60e98c2b9856428a994c98909924272913c2af01351c9e910895d0822489c2a28547098a064c18c93290aa21c9a994c9970cf61a5c419878d257b537c1a7522786324274264896ea443257491085450a8e13140c98319291624fa910c675107e20ac18c946d12652c4e33a92bd14c51c9e32586530bd60a5c39347518aa2495c1b7844f0c96194c02e85eb052e17543a8825694670abc328495d943e25724b5d11f25b9259672c8b8092bb25745254963852e431a4aec41129ce19d4536891fa252212ca67948088830abc91341518336224a02fd41f0822054498f831929d6017c220891f12ca258c4b0892f03a615544e7876b0fea202c2bc85d50b7217ac4b488458d0e1aea220d41f02a253ac02f88450882276c58b8b5d03a601844ae44418cee52e4208844112d619dc8b0883f0bd6447c35d868713aa277a4b5d31f08222d6c4b58b60888319dc98f844122c217ac36083230f6b535486344418cee2c4c4eb8b5b00c21a1441087b514661102422c15129d6017c98f8411147a28e451d86731d9a211451f4ecd8d0a255e33985b92395017ea0f815106324c7c02f8ecd2442255c492899913220df40e9854f056a1fe42bd522188220c6498f9221263e539c33a898f12d62652910d4e70cea263c2aa8685056a20fc9ec92e5223e129c1684ecd8cea0c64208893929ca24d202fd41f02a2287c02f4df5a6521daa5c6d4cf0ba92b4e3438a2989b61a7250fc0e90cea4dfa02fca4b263e52e417a841100be19d498f94e713672994535896b8aaa207c343880b0d7617ac2ea48458d0e52c435d405f8cea211441091290f6a20a44b5805f00c21104851836f06ee13142048a1e92d728c4517867d297d21164d789a9297a26c2393d2210ba9054618c8151108a25ac497867712ca52e4208881f101638544b189b312c251c4216846b0e4d26ce20889650cee207c4058e1512c61a9c36d94b913652116a75941f02a221144ed8b1700c228f45ae81d312bb19dc353875929be095a4aac67b25ca13142044845a9d60544a0f884480ff00f403f4845882252e4422892d0cee257433b8411103e202c70a912910965394a5c8b6116b653244aa492d947219cca7248458ce221144ae867b125a28a2519c36f0ce244a44148ad31ae924b633888210f6a1a9c3b7875914660184220892d06de19c4894882925ca2b4e34a84c507e610245694a3393aa2c4a514c671103e202c70a86a70db6275c4ec89b3a2c217ac2d781ef056a44324aec6a70eb22c744f08b6300c224b60e9916129ae095a422c671135628a45208a3900c215448b08821107e17ac2fd87b50fe628ec220931506de286432885af040a102a0a8c31902a221144ba49238cea208441f87cb0fe615ec32d854f095a26642628748908b53ac422491b89924b92422d41f0632054442284111236248c33a881f101644a442594b9082224b44d98997132a3854a64898f12ab10b4344836d0b5617aca40492d903e202ca5c841112b6254c4ae94c922c2385421685eb12aa0db4a3149238cea1044a72892292370c64496891a93ab074c4e7c2b5059d24b649689b312e124b633a883f0fe61a9c3b7895303a653b484e84ab24ad246e18c94e71245211633a94b9082224fc48d8939125a51c4216846b0e4e211449b492d882224e4496893513670df433a8821107e37d43da87f30882093c9fa4151a9d6507c0a889b301d219d420889e7139e01845c686752805273e4e78b2c93930dac99849b3882253ac4d94151a9d60542422c81f10163852393d3810b5e07f43284153839a4e020a8c845283e054c39380e9139201845198150939319d440f880b10421f2c353876f0822272470a94ed16623b3459549c98d4e1dbca77472781d219d440f880b10421f2c353876f0822539c4fd89f91c2a3b344fa41538822272407486750d4e1dbc41087cb29da1ed4393841129e219ec4ea806102a2054c089819309fa151c2479485095d275633a86a70ede2754a6854f181d253bc030844102a60df40c985471cb22ef2a77cb3329db074c16a54d181d2396416a81d3164d2726a76867b1392275674092e49393275472c89c893ab19d441087cb0d4e1dbc0748e5905a22754a6854ed8cea53944fd4845908a53aea3894ca9c2b15542fd85d480bf19d402f8df4908b507c70a405f86fa19d4410883f22c21ed43f9827b08824fd4030805f036a21148ba4e159c2a53a620894e78cea5396a6791609c2b19d451789af00c21a9c3938e151467044c5194e159ada053c70a8a5aa9c7044c6b64f279e4e1a9aa70c4c50d49537e14b8652939f273ca1cc1d328715376235809a84ab018412a49b38cea26ca519c4fd06d6532a4d9c9b314ce28cc1be883d80c220f2a6dc03d00f1531e15a94c6a9b344bc51b54d78bd6535614b864ca9a70cbc8964769865e1da2a68c65f0961533e2f5864aa13b19d43538821225235d43b787cb1052195c33d8699213a12b42ba89969d9b1d242628ecca71303a41a493890f0d53361a585eb06461b02a65c42d299311ac32554c7839a0b3aa62d45908594886910880ca98751c421654c1894204dc27e54bf8b721a52a5ec37d0fe13af675e84b0a977) (q (ReplayFast.packedGroup 6 0xe8c24c84c1125a19dc07084fd022610446f78677261e1b745e085550baa2624502c5eb162524ae2b181df0b051fae0a687eb00be12641d184c101c212f4262867112564b9441f8659288d24ae02f83a3261e126426080e1097a13149ff84fd14ce19c40898317125a20fc410882b0e4a2814a16892b228a24da502ca5d228a28724f3c3050d7d24b62a39189089d1faea75814c829f158c0f08582829b017c9ff8317093213f409a8a05029a19dc53587eb029e24b449449a38e7616ba0a7c41127fe126427e8135029e10d408982f513ce27cc0e98677093220fc88f87f31345279e33b883f10424584a0e87f30e4a09ec6b6942d01c2039c25f84c1098a0dbc9dc9257014a074c8ba91d300cd1fae02f93ff140a21bc02f849927fe530427e813513ce29ac18b8a05029a104447d8677093213f408987eb033644a48b08787299929ae5028b90829b044c20889b5029a053e5378546829b24f4535949114c220fc41094b703361fcc392814d029e038412784c106de495a4d1d25713460b52537ca7903492816338805f29824ffc41f882b140a126425e8f17008603ea533c397291e28f6260803b089d281626290a293cf276ca4f842c93b7024ca4949a386de03842604997a5c20b523f5c67722521e1c41087eb0e4a066ca1680e1097e131429e891917224584355834a93132f3470a8bc0930302b49b9476989320ae602280410981017e02f915f05721da451e8b5d062e276c4b2c1d32285201e19790c68ed3017c8af8769100e24fe208893e92bb0cbc7e8493f8cee5392421c6510b5e0814206480785722d0a3b4ca350573017c8af82b900be1da43439427160210cc1b5836d060219ba3b4c05f062e4af402f82b90ed247bc98f8317100e210c219835f0632004c227920700ed210e235847328b21b0433c829706320c8ca3493891311201e5338a771d9a29ba3b4c05f12ba1da23fbd31725d21fda3b4c76900be457a3b4c2b9263e10443b4868706321aec2f588070cea458433a944d1c71201e34386bb0bd61a3c98f8675082224fa3b4c76900be0ae48f794c9263e19d420888070bd60c648b08e3901d225945c6480788660d7c36083370672026c908864e8ed3291c33a8411299252c402f843306be004c00b82b908220c643b48103108624cc6d2880692fb19d489444afa1e64c5a15cc05f12ba017c25782b9082225f418c8675131242fc4c0497d8632268a4aec317257912be15c805f062e457c95e84110632539c33a8985132e42fc4be4381808a0ec2169c4910dad0ae602f915f0286470402f8317149603a450294c90866006400b801303da040ca64843306be0d440749107257a25744f3867503a620fc6da8db11b5e36dc88f87d908ae0e04169865f05760ae425786c70f3e4d4a4aec95d1771281633a8bdb2872281295ed2cf0a8d470695e91c0a59f5324910c433244233ea95ec0e90cea104441f8839223e201432585eb2896175293ac0b500ed47be02f91eea443004c94151efa99210ba8e0c675082253948e051e78cce19ac2d551c180be291c8afd471299210ca8a1c2b50cee49d284ed2cf0965054e40087a480bf017c0a98eb11626187420d89b29d6304d419c923f09f9399e10486529c7319d44c7855522bd37d62a7867d23812e365e985551bea4b72589c6c10d76199418284fc9367026c4bac2af0ca524fe8b089b290871b0493c864e900f19d489488292146539453547698cea44a43c386530c960a5c2f5834f22c2066c52d4601899229720a9c60102a60c644af46018c02017ca60841f0eb2050c32991d11086113a3acc5890b060e9c73347518cf64bf2300c15300be507c20887510a8e064c0a1875911ba21dc4038601239a1da2403d3230ed11d6651e8a411472154432585eb0baa201ca40475182a6017ca0f84110eb219dc3a889db16ba24b60e98f268ea319dc496881f0fea24fc0e98750927f1a9c3c68b5303364af2496d4e513ad1d664968a3c8e4f4b7c16a46018cee074c30045ffa3ce194a0a9c7270bfe0c643ac815312f524e632591ef0ca5054e18c841112ea19d4353881f0ede202c70a897302a6273a393d41f00be17fc18c94c10e4e1d6449f89390a8a151c53c8b129273507c02f831912725304393892b0cea104449984c71042207c3e5880b1c2a24dc987836f095a196c5c6475980be1d642a385450bfe050c53c941f29821c9c589c4e32882194c27e86650cd24ed434f4a79817a194a52fc1cd0b051d6650f87589323450c326495d83361da23acd41f00be1d64a6085ff0e4e19d420d841f082226444ae8a6114be208440f87cb1016385452e93810e921a2498784c506de0e9c256801b091e43ba4aed42b1496050c33a841b082225724c8c1430cea298c53c8a27098e257640f880b0c96194c2f582890baa18dc32d938123a238e23acc75901d2507c02f94c10bfe1c9c72c92d1124b132c5704759a83e017ca6085ff0e4e19d420f8b130eb2287426593110b8229749c0892383d63ac2393c3990b0219ac3934843874e3ac23acc67b25c51c9e1cc844f0b0216243348663007a210a36bc6750dad17fe393895d00be507c2ff8991063219d449c89251342074c49186a706de1d64329844f052e017412b4991863226422ffc95d29d217fa300c81f0fea1d422ffc3190cea24d44cb86a71072) (ReplayFast.packedGroup 6 0x296652093d514b1474e8e988e095031334540552d8122023c1a04a77942a088c53b552b97de088c5645529a0f24d94847552787c60ff464855258bce184c11f552385820b0c00d4d758ce228146ba55218122024c31b49d393a64b82856c9f30a1227b2359c67b21591ab635686b30d020cac55e53cf8cf64f3aa8dc29303f55146a288246aa33428400d80f3097d2b76a8d951915b92a4e54e8a9306ee2a22a8fcb0f06ee2ddaa8ecac905fe29faa8dcb0f16ee131c5e6551989961324579551786562a52a8ac3251155527ea4f88e0a847508c46755138d1a19baa88c12b0a01543e54e8aa915262ac489c8a88aa1b0344069866ea8fb4714195947caa170caca215509894213f267dc49f0859265e0e98996968f11b42064419889633ec20c90ea95cb132c46749d393a6132c4df475595ca2d1a16ac1d305aa1d541294a718b72170c53855078326152aa82c091011e0d0aa81c05b042154061ae83d0a9ff15442ea54fd8432496410954fb8b762f9a5bec49116f953e61438342a9ef4c7c30a91330a3a194419b9226a9eb0cbc1a447cd8f9a4f52a79d35d0d5d53c63448a288fef0dec2e287f6a9df136c2a554ed812614baa75c32f108e510aa74c32f247952be24889d2a6df12445a54a6d8ce24dbc5364aed856a36bc26294af097d15e65768578a9cf19a49f5c49b1bdd4ca62b393ea8ad315a4994439187221302277c65f09dd52de3e08730a0ff19ec83f47f98ff2495a32ec67303a620fc16ac7f3223e0b5416780e10cba52dc26054e583ba079c00d4a0992ca2822a6fc295052216baa6ad1d709094a5e1379296a5db185432544b18f9a12c2567c37d06f62b3a40bd2ed102d534637e87e30a21533614e935ea99719cc91e54c989b24c82a5fd4272936149a7dccfb90d6152f6191923ca96f0dbc2bd54b18a122df289ad3c5226a273aa57c0e1127d52963399128a93f142446f4f1d8aa2175a702c1d31e39369689492ef0f0e381240cc29d247a44a419188191b4a449aa4ec28f224d526e8938471284d525e2348526a92743cc92b548f8032128aa45c5bb201938162828e05284d521e17892f4a90b194c105840aa8db04641ea54698ce652ba9fac67521e64fd2a26c69f1cce160a95ed2bd0a01512e332869ea15b42b434b478b8db21e2aa23c5eb0a0a2112a20c4710a4d50f606c810ea8771a2c35e513b8ce244ea988c671262150e68b3879e8c8f0a74323513986ee11ec263913927a950769c0941d0d3d50b62f79480a85707348a1541d808a15741d6835d03fe16c2a0dc6670d3d191614e8644a8070e842c24ae980322ba29ffc0930a594ee6234842ca713186c325537fa5f6129c49f532983ee16c23d9c1bb22bd10fe2488413098e0ddc23d84ad087e1ecc3e45323802200641d653178072085297ec1eb0b1148ee91d869496b301cca1e4add96b2133456e52e9856a19fc17552e396ee2dbc8aa8b68943b28745128a61098e28fa50eca1d2836133450c4a1d943a132c51b52e191f622ec26388da970f106c2234ae9802a128c85b4925924a2ba48e98b4a924b2d044928b86940b19ec50252df81e61302968c46908d62112967c5550bda175a95ec4690a5948862d885ab03f218ca521ca510a12290a908c671107547be23890dca3a7133445851cfa39e40fc29c8ec2a39f14d42998ebe9d833b0481e85372089470615a893ea3130b14163801aa2eb158c0e5515f850609028a2c4710d7944de04c8526a26303bc8b4819ea2570e8c85fc35f085942de16285630cdd42d60ff869e9fa3211c3564e398cca12d434e4e15a6be1aba6f7c5b10b5a36de23783cc9b6b5204197935e9b630e8c9874daf8cfe4b926d2c5eb0c8935b62ae8584985344ac1a74bc180360b149f64b8d83a652725bcc35f08612c4e58985c30b922bda589cbd70b8e2c1257ad0b7105219746144aed8cb21fe253cc509234914f60cd853c80bf017c4734a3da87652023a8c3a30b01053626b854480bf05343a8805e93cf14245bc4751863253242198019002e004c1b59486829b053402f849909fa1d4434389e68ea3017c24c84fd0ea24ffca4d94ca927f19dc898475180be126427e814d060e53049ff893f0d121d441d293ec895f19cc257493f883624e23a8ca3d292d05363a88a4f127e0532539c03b016e01da537c509170d05363a8814d22be2e42535c5630b01299e02d821a8ea31d440a686710822457ca728a4693b70264a52499d898a4b9a3dac6710f691d464ce814d0ea20c644ed4a058cfa2e624edd15f12e11d463a8899d882219c4a724989a37a113a3a8c14d0ea125560cd91ce8ea31d44218801702860dac0098019290e017a3a8c3170ea124f61fc83f307ce413a3a8c05f0286441c208893d0ea2457c0a18955072e113c8de840a92ab19c440f880b107e20ac98f8955131217ac2ea86550aaa4bf457a49898ce21a9c3c686c1064644da4aacbb715da19f42e086948ea3017c0a1893d220e457c5c98751072e25523a8c8f30ea22b8a49ec547244224b604b89da8e4742d4349414d829a1c8ca7547eb80c235b2391c7eb029a017c24c84fd02264ffc20883a309824c3c0708989127a29cc18b8555125a2984a168723101638542ea8a0514fd262602f87eb029a0c5c33b83a3261e4ffc2088989133a155441c88051c2a175450289a69313))))) (q (q (q (ReplayFast.packedGroup 6 0x4c3c2c084470abe52d2094c1290ca60abc27182e48253047ca53892b02520e8c5bf4129823e04a418c8589039a139c227934b124a0bcc19e8ffb20323fb464b83f71506289a3aacf75088d04a608f94a7125604a42ae857f05e61d5404882a714cd1d5617981fb13a20abc10941299256047ca5383190726006c09484a1025a14042118245023e24aca5383930036128409685011e7a54242828583039a03040a1873b09ce0bcc19e8755143a44d456e4755a02239947c98d5120063fb422a81751ffe09e4052917a8253160c0e6831913461d5418c892b134609140948583023e529c1c9801b0182139c0a187af0b161494179833d1cca3e4c80b8fed1ffe1c648d991971eae07f410094591f7a325c80580a92a391ebe495811f294e0e4c00d89d3023e0e4c18c89a30b06139c21a892b048a18e4179833d1f26389c7f6827905ce3d5c0fe81fb28b254e414987ae93470c644d192cb124a047c49594a70726006c4d989d381b2035ca8949b39256139c179833d03f62e9a094c583039a0c644d981290eab287456e92e113a61d54a3e8a8082530c6449589b3023e529c1c9801b01ba036c06a812906de044c2c181cd09ce54dc52c86790cdd54de292892b048a544c2c582f3067a3e4c7f68e27202e54dc13c81790cde36dc30c85a50c2e400c7ab809b08c206dc04e915c936724ac08f94a706320e4c00d81290b0654ec20e92cb136554c6107880eaa3f0a9c30c8650aa3b117408a4a27944e2e8a925c6650cce037a52cca592495529e1d392fca5970a9c84fc6130ca1047e18f811e9ba302cc03d4a978ac20e542c049138b12160c2b083ac887f027c965411f823e194a174c3a925f9047e08f82e9261e4e041ca83a903be5464174938103fa077c0e682af261e4aac08f83a9072a157421f82970632131425a84bb09ca37bc33389130342056408889ed81be006a174c11f13da07ac0ef8b7f13da047c18c81df0afe0ba407984b92a910ba617484c5023e0e544f681eb03be427c25f42e993da15fc08f839504122a5c15781eb03fa077c0e68319087e0a9c14b94a700f60cf4489868d032606840888ba7096a150c337864b2a620acc2f594dd05d2374452782cf23cb1d9485494809ba347947304a9793da077c0f5811f152e2dfe2c086690ac2529c2604a9793da07340ef81eb063210fc15382af052e047c1ca8a97098a546254bd4a700f6244c9a186370c950ba66ba82e893db0a9c157811f0b12160c1d4856303f62746179805b042d10fe15382af023e0c642af85810b060e541d492ab03be27b4a9d84272a322a1404d84bb2a1204b40c28166823f194c08f8a970b020c645bf8a6b25fa4c3c2c481cd0ac20a5c21f944512ba064c614495d898a152a08fca970b020c645bf8a6b25fa4c3c2c481cd0ac20a5c21f82af00f608241058245023e0584271854a823f0cf40a1891302b2138c7fd8c9720323e4c6a88fed1ba2399404f801f07ee013c17b80c502ea047c32cd17f0dc110fe4ae843f2a6a006a21fc9d1087e281432c524baa56547254bca970ca52ca62d2866e952f0abcaa3831916fe55140f5857f041607f410483ad1e760d7454b84c505cb152c0d082e4952f4aaca8f84e32a95244e0b381131652492c455891311122a5c44f524b9cc220cc3c694f493a3511492589d0868306441a0554ba032400c7c98d51192e402c7ab845b07d6165c04f82770d89551eaa38652aa930b24a895547a2160c6414b82af255655140e681eb0afe077c105820912ba0eb479d82c906ba467c346858b09ba354480c900b2006325c80880a5259510fe21f92e70cb1551615393810b0619ac33185630d9207ec01c954492bb28744ae8adc887f4b9c21f554585e6085a52cc69710521f146158a58a8af126424e81409f0f0244a2b4f858086040277ec18302cd3bee11182529a6b0e8c2274ab184960d22549c3950936130252bc60d0bc527b6a9d8ab113da06ec58749a38abe4e04306953b0bc61f3685c89a28cb351145498a570f9a0cac32c4d339f0a34cc77d4d259a4a3e1c69a82511df95166a3894590865550e3388c28aa1304b4a84551f8506090aa87c2830512178a5bfcb7f1bb144e6141823e96ef088c17d49d193a22dda856d5210c992a4e5498a9c976b01142c04b7796ee0b4c5da507d805641f25d8c1bb04892e9e7ab8fed05ce389a5bfc55f1e7654ea59fc18902812ca64548911113a221c54bc22305fd2a161af801a95032a0454284cb152d2a062648a80887f2ddc21f8bcc961f026411f4ab18abe178c2f3861113db51c421549d1aa3e2cfa4e1c45d0df110fe5f78b0f167e10fc5da465993861424a8791a50cb21a049508be4938727444f689df215a270a53bca77136929862e9822c8f9b2d5c5948a6115e22e9c55883770f9a4712554c36b085529be5378b7e94af295c4f68aa928fa2ec24e1d139138553b604794eca88b19dca224a93a6de2a4c36b5541852a18daa95d52b14153b263418ec8aa7f0c94564553d86560d2aa9dc55f1ce6179c0dd9524aa734d1432855379fda405c355901aaa6b128409695312a674ee4280553189fa04b400d536fa6de2dfaa97c12b09f94b1633d92c51cc148660119218a8fb088ca3e42e997de2cfc5da841305d1289e6158a268f5f406c80c8f932006402c1ab85910ba61eba541c32b1505) (ReplayFast.packedGroup 6 0x4ce61d583b106c60d7c2259525016e4ce2b0ac04504c60ec400c836306be555c18a9524ac27194c6ec8209200158460ef8dd8ac1b192c2ff865307fa4e3c30684d72c1a3dacb07c1fd1bb207ec0088019076158361fe864b24fa4a0471982e7205941c666583eb20e114fe428853eac1719c486356098f1a476ab03c2bd064a4a82b02c67125dd556e33486652ab5580e1119601853a1e12affc4d50a9557f614e9542abf719ec8a952f189aa12fa32bc65725cd36766ce93c4a5af0ff41fb8de49b57093c1268daaa2c319cc8b04e3f8cea48f26cac2f125e5361600f85cf2116200c3744d8387d64e3a687d2d71b05341e6878e3f02923652636c45b25e130960a48d109847341c6c24c21984631b4610824b184931b6126824f18d957e62ae86890b6242d49c055f7841a160aafac2070b6148ce3339232abe7083c32955f18496337aaf7ccd90aea3392641c147033d308e6118c6b04a2320aad5c68b0aca56aaaf6c44f0b1257ae8e88652ab033dd4225553d8032005c16453a987464ea474e54f38a02560427d41e18ac6078474e432b865653cca9e42d18576038c16855e984b646f28f0d1e1241d43ce879941494d302e492c4a6594e229942de8a68abcf13dc86e4d898cfe36244e755e5888a3472af1c1b32bc309c40fa55df8f3a1e4aaeec45726994d9e05294b508724d9aaedc1fb042157660bc93beabaf153c96655d58156204aae9c4392699041e0108106aba323fcae7c5bd1205573626488f496d32d845b985b716d1187630e864cab9716f42e18b5aab932d7c2dc8b66ab8f26cc32555c59122218407488cea74700bc9d1549fa93e23b2ae1c683066a454aae0c5650bc556fe96894c2a47715542f685bd247556f62b2861f0bc556ee33991caab730c94863436b86d613cc21955b7aa1a006aad9c61f0aca56caadac297042556ce34585acab6319cc87955af8a024fbc27d52f98bd64be2ad6c1d30af156ae30f85aa9fbf00447ef55a9874612f24d9c4711365569e30f88449c1b05cc0b581771c19559e2e1898ea263030c0b69130a68f0d5420b9347070937460198dd09c87010c25e4d01866a0af417d488f8cea19dc4474a578aca295a2a9d5671c8634021b9c2510016001439e86ed0e6a389c0eb855306e64b32ad2c0cf01a613f2ad1c60d18a5559e0a58d0099ff052c0a28cfea8ab3f9c2cb8f4ca81b1fbc48c535d8b2e559a981c4632819422e04f804e9ef305bc05787009eef18b431884710d7d391e14782468f0b426c19287849b3f0de42bb4d9da6ba4c0a6cbd455174136366c68f7720d6166c8454d8d9b1a3da42c88f789b1b165c2c9906c9a0b34140a481451a313416682814b1c8d36166c28ce69a2b345466d4d8b9b16051c6ce4d859b3e051c6c64d159b0a051c6cb4d019a2a05146804e438292390a6c9cda719e2051c6c955a182960524727559f802a03eaacec01f00c5566ea8680faab3303240905597a53e08faacac46909ee4cf23c8c189061e1e42ac9c4e92b2137ae6fb83e51bd55646234933cab1f007c37b558d89d204ea700c16f1c01562e2cb86c4ab130d5c22d83c0ab0f007c0265585827255f6007957cab070af417e5581831604e2abfc04500360e54aab53b184ee4ec2abec017075d55ee6718cd32af30b9c66d55778032005c164919eaaeb3d441738fe6aae700e402d84070a953c6e3cd86f49de73bcc2cb8f1b0aea407a779cef30aea3d7a8e7c94b0b8a266a7e5c0af1f953b068e78ec0aae300d4080556f817206b2ab6c111021e023c007805aaad72edc5ad84c917a555a6233836507a94d462c993510e8a200c2e555679a860f04ab2c00b22b9558e0cd8860aac323f40cd88709e1b0f84786436d86da140427e8585279b0d7c9dc53b1a7624f32366c6cd05dd557e38793beaabb108c2804af58a3213f22bccaf50caa15e257acaf50d29556e30a85aaa457011491581ecaab3114c2435557808a07b2aaac2f103d20eec2c15553aa3e0cea1b6c66909fa14041b693b885df0bac177817902115546234842aaa9f21f426488768fbf1444090917f0fbd55362de913aaa9710a427d47efa8861fbca0a5549808a2a126d2d321098a3692aa3c59b0b2640129fcc27127f1477e0bf8138906f3ffc41b91dea44b02c4912476381620a8424387c10ec5196601080c5028a029c09086590099551621b93e6aa7305ec9df535388c24d4aa9bc45526a55476145809aa96b116c1ab83bea92303140b58120a8fb090c11f81c90bc1516629a817128314f6606a94168e0b008438253a386a60f6c9a4c4ab07054c262af85e2a5c3183c2f14df38aca37ca91ad0f70211485e2ef842ca31b03a496e517b873a160280bc0e9127d1b4e15b86d2a01746340274ffb857a0c941754fbd873a4c3a7c9c0272691399622a9216938714144e14e2b8bbe4c22379c1910de5389e05193a29b3319dca484d518cee4f6260bc2712469204e1f880250099000690b83e521ee204c0048001182d2e9e01b913e876b19d41da4b7f8086442c07e4add8d0e1aec14a9426950307949c04a67806a016a52cc68b0c561af2513c58112564c1250ec0430759274e28f854693a3186c71549b3851249ba4d1c5190a8d1ebe2ae8d988b6b142489e42e58122024c31941298bc642e42da411f863a0c7c08f82e5074604a2172c5ff0c96)) (q (ReplayFast.packedGroup 6 0x834107818319b2594c66f475d99d659a4b1a8cdb19e202e4b218ce708de598c66e875d013648b40c1957a8ebb58d466d8cf10512337c05886412c4e06dc13b8ce519b257bc018824b2c6e1d740eb55f1a68a162c8cb873d0e6a33840eb820f2be158d6b1a96698e3a33b401c8cf10172016c2018ceb2c86339ab1accf119b633cc672966b2c6a33b41f996272cd158d6679966b19ca33c466d96352cd20fbc675563599e202e492c840519d658d4673566b99e218f4b24566999b257bc9a8415382a61732b33c3d707ee0f3c1ae8ce4accb0d54aa2566388de02e4989828f19c648b4b0f5653851e02e4675965301354a6e2cb859319ce4a6c67946ab851633741428cdf052633cc1368099012a02c422c863f0e0247a43c1917f0c0e182c2e986a90d5633a4677852f09d213dc66a91a105ee049aa2dc63f28b547d6137824b23ea08aab30c79d21624264673858b07860fac678520388ae480a6c7c1910d72177c6c7565f99c207fc66c565d8176026ab2dc16f04e61fb2b2cc279233545e68cf9178acaf06142a1956eacab0f8c6785653836609c422a80b108e211ac6778ce92ca6335c0b8965126ad594e22a963d2ca646648cd817b02ee334c6058cd4aca70d5c1e096518b2e33c2b0ac17b02ee5854669564f8172487c60d963d2c9b008cb25c0ab009d58d6b218ced0e3a33941a98cf32c3618ec66f820b2c69590e05c963d08aa592c1ab8ce92c9a590c235964f0b2e336c149809b02d206140c18cef19c614cc9ef9648ac9f58f422a83c2ac97592cb26ccf32c365922b25d63d08aa0efcb21c0b92c7a11543d2919922c61eecb25964719be590cb22564ba3321eecb1e845508e233bc29996452c93337cb23c20f19c1591605886410915590e2998cef030a026c136828f0526337466d81b72c83165c0fa563fac3633c2b1ec3e507c20f6460d8ced0e3a3392b1dc28f08d6177c21680192c73091c18b8240ac6f092c15056358b223394af783dd22ca054c2e5436b88d20daab19c083090d58c6058827f07ca4c0a9f2c4f7220d2fee0408593232e1d143c18bfb0ba64f946744bfb97f658be22c8ceaac5b164cb15c27122ba4dcc0db8cd92c53446c66e5627841a33829f2c08919d6586c67396272c524f94671562982fa05d467784f719a9589e1b284670c7a432421984350ba2121c5fd87e50f7d4f960b493e519aa05cc0888cd2a7cb13dc677817b27ca334ab12c4530f41588e675962188a61cec674561f85ce334ab0ec10d19a5586e31f8275016216441f1845507861e948cc88010fca1eec8cd85cd0c16122c198850d2295586666f827501620f949818cdb243348640ff8ce0a43333c42c8921919b1585e22a8ceaac2b43fc66a553f8c7633aa6c3cd8719620f9482c4d8787b20f7c664486590be2194264886e8aa7154c6c347f1865e2ae4b0987f12a7d584e1928abe95730c9455c49bd865e0c944de4e138c5e086a67cc32f2a7d33d667a824f049633e267accf5049a384a46ed54f110d227e44f88dc90e721dc42a80e910e537969288de4ac1f583c6f6843b19d5583e21e843719d1583605592b7271d556622a853907c2122aa98c51d08e54b0604f92c0a8bb10dc9c785d30f721eac20b53958086040a9c7c4372ab148d60b99234a67302ac1fd92b7091549768eb8486a44f0d7c1d851b584f646d26a1d1711a8647de00483be913f517444f4ff581b604e2640c325153d31be182952c9047208c4584c47988e194a411c65318de208c623c0bb186f00e402d48238c9618442ff86530c1a120c4118c3718de49bc6dd8c4719020fac1f18c651fea062c62a91f709ae12ec2928c3b09d249728fbc64b0c1a120c4118ff50322311c64083eb07c6328432985ff18de583c1738c7e9feb192c32986110881311e7fa864b0c1a120c41191f707d60f8c62351f79fea192c3068483104647dc1f28c489feb192c30885ff1b76063c7fa809a9903192c329860d0906208c8fb83e51902329c1578f4a9903192c3068483104647dc1f28c990c96194c3068483104647dc1f2820305ce32028fbc64b202a25d48718f4b031e410471e865305ce080c7be4ff5a9da47dc2964c6f8c961834241882318de4e0c7d4905d07be33327d4c3e507b232d2637c6530c9618342418823041e31bc80a83d91ff931be1ee83e31ff130dea9886a49047192c30885ff0ca6489c4118653031e064471a9033200a080c9ca48238ca630dc4114c4387de41ba61bc0bb00b6083c01c8ff507de4002411c64b0c2217fc329860d1b76203c7d48cb907de32ac411852509ae53b4297960f1e96063c63d8c9d05ce310a411cdbb0ca6192c2ff86110c1a49bc63084e923ee208c63d81fd2c1e31bc25284bb0a5a30dc0b4818f031600b46218c51019205149d68120a3ef194c28d91f6904736ec329864b0bfe18449378c611046062c8fbc2af21c5208e2e88c5123ee108c99585df190a06dc99c84bb0a5a30dc0c880c5028a208c64e53399e760eaa8fbc5011c72137a7d4c64b0c2217fc329926f07fa3b549c78dbb0ba258348fb84a5097612d429685251bd2063c0c8818b004238cc81685011cde030c2ef81451f5203bc7ee8702a3ef192c30885ff0ca649bc76a9613075610d4b0a8f2f23ee0ec41b1835f089600642f38261267147de0538043007e37a46b791f7275d) (q (ReplayFast.packedGroup 6 0x1c043d395649897598c669834519ce4684b368ceb08aa312a88dccdb0f07598cb0f470b850a07ea37fc6b929d90d16b318cd323425a3c2c5870b2236336c2d38cf319e2457466a81732cda1bfc3f2834519c659ac66f863d065e182a1a2d66319a61c2cb47911b19b6457466a8173234259b437f87e523d245fc67885a719e607e42d4858b0182005c00781f32a7e0d1417a91892a8a1284093860b0c0e5a242e891070d5214bc99b4345868a1aa435d860b08da1e0c04d809d0e01457606d80dd2a89446eb118c1b2d1e162cb318cd3002e0b9c88d8ce3010205ec0b98cef19aa11b486f8cdd232e460436f9682a237598c66982e719c64684b47858b0e1633ac949939919ba45740d9911b19b1588eabd968f0e16598c66995ef19ae05b467592930b163384107820d19be4dcc66c470b8e16306cb318cd32c46338c173957baaf6336ab11c70b183611440f9962301360a54b178cf2ac470164b11470b8e16021422880172d051c2e06080892cc61c2c669568f802e5a3c1ea5693804a4a4cb06848719d210d49975691a3424812b47d66319a64684060845108da33bc675817b252645c25fdcbfb19e55a361fe8cf0ad1759ac66d568988da119c67784eb19d15a0e02983d707992fee5fd8cf0a60758f49818c1aacff1ad4337566da52633aaab2d5650789598e0f98110aa8b16842d4866ea343005413691a12a8a33cc0fd966319a6035c06c8b28acc7021c060810904da00548d081fb19e2162cb318ce701161c4c3d38ceb07c60f0ab31d1a12cc655146795663802e598aaa2d1a104ea59c299bccef266e33a294dc1fb1653167c59451a199b609f413b8ce319ba0c0c66d81f304da09f419d8ce28e8b05c4901450d8b2609fc0fa87450f821e0c2864ecf802a07ccb0e858b1d9e07dc66d4ecf9d9e09fc22c929303624572767c17b02da05e46778cd719c611b493c4a6184e257bc66b80ad08de05b42028a610b160f3c7ba848306a20d746748cef19ca4a3c928879327ce33c2530c271015a06cc0fa873d22c61e545308cef08ae4cd2530c46f0e76501c1e68ce919ca0d44aa28cf08fc7029c02647a184f629823aeccf110820d941ae8ce519d61124b0783ef115907ce3ae8c1b03e60f5c3f1967f19cd1d760f98ceb0fc6339c04b83fb07e24a6a19fc4050e7507ceb368cdb19d607cc22b968319dd07ce67592932cda336c0b4875d19ae1e84671818d0312064466991a119de14dc0f98ced22e2042413f87130fae1f9c26884cf1d9e25f433d833e83e707cc60d87e319ce1014b3fc097011e59fa3d0c1f318361d743d08cd6ad0b1014b3fc3cd2ce7004c02d47a1868e59220f9cceb252607ccb368cdb02d22fd43d0827d04e2431ab23c7c109091d76675929303e659b466d81690eba060c60d8ce304fa1e82949c0ab015e59ca0f9c58b0fc6339c67581f3183657bc66b9293080610146788ce519da14e43f18ce72ad233acb368cdb02d20254674960f06aa12143dd87b90f6e1e5c3d587ed2a8a105c13b827119b2174466e8cdf0376096412052938fc6339c04b83d283e7162c3f18ce702d2025c0f99647079e0d7494941f3acda07cc66d5647ac8e33b4b3f8cf0ac8f1f8c673816908024a4e672802524091f8eb368cdb2c8e334c0c68ce304fa33ac0c08cd7015e4a4c60d83e508aa1b142cd8cf319d6591c669818119ae02bc22a818719aa05a4b368cdb031a338c13e87ed0f6e063c67785372526306c1f28485086a480c31c86fd0fc6025c04a858b0c6a1aa428984e909d633a4902933d004a3392949d64719a64a4cab652a587b23a9a949cceb08aa591c66981692cda336c0c08cd7015e0634671827d0dfa1f8c8cd9199031e33bc04b809507ae480c31c92a519da3b3c1e192930d52162c31a8cf2a54b0f5c2038cf1254a3392b23cceb2d0a335c057845502d25a24b23919b233259541e15647acda336c1388cdf19d65a1466b8455015e0004b235689acda594466d5685acda336c0c19680ac8f591c60d567facda336cb428cef07fe014c36f91af230e417cb3f8ce2ad0f4a7c1235685acda336cb41c18f0322334cb40c2e719c559e61fe9678acdb59b4b385675815a02a4b39ccd72bde306ab36d68119c659b46698181068e335ab36d6812cea33bcb3991872cda335c0bf91a127795a06b3991872cff05a40c6818919a6468408456738dbe59cc6789671012e02a4638805319ca0ffc1f5967d99da34a4673567b87fa02acb3cc457240959de38987a7078559d60c881852cda335ab39d57b183559c6b358cdeacdf0d1c671566d99c659ac1a38cdeacd7080c670529b99da34a46724bfb8136469c148828719ba336c66f81b7253602a49ab8bfb07fa33aa286c27f08a211b4233860b19de33ac67483fd01565894286848aacd302ac90256638b4e595e23783d4865b0cb48635653817a48b2b1ac45306aa105aaf8c2052c7e337aaf7c75d2af7081c670475d99e202e466d96350eba33b438e957b19ce1014b3190fb24b23374009801d19b257bc0db95f0aaf71d74676965719de1c74672963519b633c405c859707ba0d4c23083c10f4a46648b187bb232e3374147957b19a648b42358ceb19d2591c66f80b12c8719049c7557b99b633c42cb875d19da1c7467283dd06a6595c677846107821e948b1919719ba58d41738ce119c6) (ReplayFast.packedGroup 6 0xa2c0258cdb0456337c04881f321be3374b2f81b523e90d160258cdb0456337c0e0809d0eba306c8c2801d004a008c2f88ce486534a1418f90c080971d7460d81f3065233640d981c1013a0244145804b0dbe46043a3822b19be47d466e81f52cc6334c86f936302e63352025c32919b21d7460d80230382027402543298456337c145966319a607043ae8c1b065205ec0b68cef19ae487c36286df0dd246043e0834519ce58c49408cf2868b0704b318cd302da335c90f817b19de05cc66a80930eba306c1a286ab0d9633948da96928d9701141ae801b036207d42c592688d570704b318cd302da335c90f817b19de1d7460d83f107f61aac67246c58382598c669816d19ae487c0bd8cef013a1d7460d881300a63394b1e83fb19ce1aaea038cec865308ac66f966319a61d749cd8c1a8457598c66981c1017a335c0b68ceb013a024c3ae8c1b0fda461436f802500a608ac67283e52cf90a2eb318cd319c655e4b38966319a6338cabc966319a6338c0bc875d1836070404e87ed0dbe0a2c6728329003a008c2f8ccd903720704048875d18360d140fd858b00362a141ae8ce919ce1b2c6784329acc6334c67181790eba306c0e0809d23090a2e3ae8c1b004a070404e875d0096306a13fc5432bcd08ae1fd8052838308ac67381c104fe11b4b0a8cee84ff1d7460d81c12cc6334c0bc8ce3051607cc0bd8cef1e962fea0e0cceb051609fc0e08cdb04e21d7460d96750652339401283f124090ca6145822b19ce09fc0e08cdb04e259d41ae832923350cc61eb873a86530cc4145822b19ce09fc0e08cdb2cea0f442c583292c56338a198c75d183609fc1eb915c8653070488d428b99d60a2c67781c119b6598cb0f8ce308b23d2c679428b88ae33aa115cceb04fe070466d82710eba306cb3a83e508aa594436241c184fe0a5c3ae8c1b03820a4c6798ceb04565864673422b865207041498cf304fe33ac1488ce30516337413696750eba306c67883fd045607e466c8f7506610ca60e0829319e609fc675863f08b20a2c66e829119c609b4b3a875d18360d140f983d7045633640dc963f19ce33c41948cef2342162c0868cd302f21aaa194c75d18360d140be96790fda00743db8ce08457008c12581b5009e1b7c37387470ec245ac115905f065217c43f64331837209fc3ae8c1b03820a2c66e829319e609b404c834519d2174c1988c7119ca011400d835d06c6339c2f483eb0b2207e457e41c199d609fc14b81f319e2026c767925119ce586c0e081fa9d9f1d7460d8cf104fe59d41a281f3219a339c2d3846d08ce33cc6778ce903ee04347679218a19b162c228875d18360ff413f864103e6586c679847108d633bc674920b23321eecb2288150a6206b466b505f84de58da767c17b19a51e0e01283f12c1909fe66f8cf12d1609fc0f985930b2e33cc673850d85124a6213fd05f19e607cc13f8cdb0a1a026c143878319c509fe13f905f19e607cc90d8ecf19ce07f466c966d21993b3e228834508da0f2c1e48ceb19de480c00e8ecf0035480e3ae8c1b19d60ff431d92932c961b9c37488010f821734245868f0a6214cc2728cec84ff09fcb4550cd8eba306c1f5802308a2484a13fd05f19e61d7460d81f304fe143490e8cdd2cda465c8c086df2406339c23190cca4071d7460d96670eba014c60d450d84fe1d7460d84512cda4334673846d08ce33ac6778ce90c760ff4b12850d02ee05f40db8cd519c63374187926703663362866c3eb0d89417e3ae8c1b03e60a24675809b25261144237846b08e2339c6748cef24161e948cc9163193e008c66c81fd19b6417c8cb962919c5338600d835d06ca339467483ef271d298613a919a8ebb5924675957b068a07ccb0e82712cea33c4af78cd702da1d74673845507c64d723aed28f2bde335c0b68cf12cea1d7467684052c420d1c6718ce12c5a08346798a6119b11d76af78cd702da09c467886412cea0fe49018cef0eba0164866845919e63d2cb3750cd84e24332947d5ef19ae05b4b1395ef19ae14e4676853719de14c4b3a8cf119b206cc9478ce7280e11b420283cd09be4a6e1b384c0a51f11542cb9356a2fb11541ec92a2838333cc2358ce908e233bcb2a8357252611440e08cdd04de58548be525199be1904b3a846f08ce33cc67481fb0372070466c91fd19b948661fe827508a2516c9029251003a0d7400d51a1acd611b466f83d506ba3394012836519d2468467683fb2c1a46d63208cf0a343501cb468ce52ad200946748cf12cd6337c320960ca2bb59d492f4d398abe161a198c1f32a3a337436f87a90136486c149829119be33cc67196750c7a117c69c83312369312e0b8928e868b0d14673961719d659b46258cdb068a339cb318cd32342457466b816d266d45761a28ce71896336cb1e915d19e654fc67789b319be57bc60d965127f14576675834519ce312c66d859b2cda598c66991a122ba05b466b95ef2605312e625828519be59d4b318cd30522338c0bc91a1018245c2625cc4b19aa037406d8015253633acaf88c1b068a4864673529ba53633caaf8c3452be2339aaf3c4692bcd54fea9f8cdb2cc6334c0bd834519ce59ac66f8ce12cea081c0ff9623183633640119690ac47081c67883eb183554feb36953eaacb177c723553facc6334c0bd834519ce468499bd65122bb)))) (q (q (ReplayFast.packedGroup 6 0x692ad0c46b2679367e2dd854f1b3d3a76ad486691d39567634085090d611f1e19287c706951de60cd81170ef155ee0c5813c8ef30c943bc84c6a31f389c8c7874295170e647ec4a8395062a2a98ac5c726293436ad08d21028a3432399c6c30e66075a0f1c50903c555e6235842a8a83045c2a054a3830639ea081c0170026040a277c62318a5078e08b84ee83b7076c0f1801aa37f442c9ca4ee983860b24aa24bff8b92484246dc8db10de03a444e497d81be4ca23f4cf6510223e722a0cbff237d131e1929582888725f43f4867506ee11ec26383b50a82052c2214ead9d5a3aa431e8ee89d5b190431d8eac94b7108c225453d94b6066c49a427d8a7a4f1213cc27d04f23d1247bd4a311ed556647c819b10d950d684c81fb05264c225e2d435178954fe99584fa95730cbc55c47118cce19b4b4342fbab060bec94a8711232d54d606b91b8990705ac641465982d61962a8ec461078553ee05795589f530f8c7d454dd8152014a912c459244951be00a946ea2e7116c8b95499886e58d2a4bc3fd2c994a9622a92a4a92311b4923508b803e422a9bcc145292134b60aa8d2c8d5b4de435651478146451aa37c00f2a69327e0548c9ea8b72b944754eb18a463ac294dc35d25354e869d093bea8af1cec2254e139c260862a11c0b51a394f5e05a93d697eb13dc5fa513f808244fa641c0a11905500e07d80ff00863e429fcc24d2b394fce01f835f088a0eba881c4f721d5413e14785df1b41361e051910300c51d6e3ad8d8707d20f841ed8cae8eb71d6c82783f507da32e2827d04f07f632aa3adc75b20a14f8e331866b19e14ec607b80f326514e6e1cc8446a62b19c441f8dc10fe6195498a4f018b8e3c029ccc33d1fe14c6e98d8665229921463ba82ea8a7b214429e45218cfa4b9a239c52108e53c06780946ea6db1a249c081ff26b14da6207926908194d8e0cd8d9ca6bb135c25f40d9819a036425f535b8e76111a9abc5c3227542d6344855d270242d46f753378f023fec408909aa6070a4c10c4fbf816e10623adc75b20dd3e56411893897670eac1d8803f089526965d98117134935567ca8d55049a3efa97ed2fd17ce17ec5f652fd8bde17d45f2437397d62fc42f68bee857706cc12880290e7a0dcc37687350d8e48dc0ea82bb01c624fa859c4230279095e03090b304ad4b3e30f8c52a547157c7d8811ea533108cad784a101fa010c01d844ca527179c2f0928f851e18d2572cae511614a16ae386529c37508c4704e1182c206a267bc4bb1c3533d67088cf519ed49dea9e8118a4e707bcada526d847a072a080c0430976442c0805251852207ea0dbc1b72761487e33282dd0d41486e26b86a48f8f1f1c17552198cfe472e33891caa42719dc894914b29321e1c29a834aa41711542434f1b80560e0c78d8064a4071b2c334955ca3eb059c18c9456a3cb1b8c2f345a58b4a2ca40e182c89633101c1d54acf959e2b641bc8b18a36b0a540c886b926d9000622a8000a34305b40cf51698d16147431486baa18b0e642c444efa18a0bf6425877b0fb613bc17e4cd388d2334a09fc139027e062c27d4e1b808651fc1d84e1180ba33d470882511c35457602e824d1a65446e08c83cca19b004400a80fca1830a4484446d181221b42857c01500324c8c3ac83b0a06f10f421d90369f1b21a446a80e9112d3c4e05c93129e0b133c3e787d30f3a1cb41df8089010a067a743c68b0d7d39ee93b86be9a2339ec688824f1d0d3bf62ba805126d20e1a767cfcb22d246da382c0c50e0939d613e96689bd3088c967477f8bae1dfc17d4d45819e04ea69dcd2108763b42696c0cf02fe04ea679c03b00f133c608c83d099df171c9084cedaac206a475a4723aa4619ba196c32d27e61c8c2e385c117a11c8e9f9872317b9192623e86488e4715c49f994fa8afb15f42e3872299d7006411f8245051e4f8a674c56d0d95339e2e190ae99cb0c3c27a4ce38c1e1af230ec2a70c39289e513892b1ca24c1497e4ce1a3ca273a66fc6131ce933761d284c099b71574a014cd98c1a192a66bc0b70431335613583171c56112a669c35f086520ee33884c5107532ee00b801301f531c614994dc968b57345a24c1b88d249b2330c6611a8a34b41258d3a97f714245c24afb95f623aa5fac18b292d2bfe0c5814095f7238426488ce8eb7361c1f88cba85431bac36f875b241e422c23e82a095f309dc9cc4a6181d24d6c25949918bd64c22409c70701dd0db66ec836c8f63088c68047619cc20cbc41986b30f1a17ac4c8457d8b8e15f23aec1910a591b2e21185e68d8b0a5493946ab815a298220ac32f2a29076601a81d8800b115c052843909d6048438f91830f621bc420a800500c919863308f8d049e3c4a330c251049a3c122f8c1891df90d160578660865b2be457f8afb16150a2e316863508d6179a115c0a7000107061f58de88097012c66d966b0eba0704115404b809609c45fa832c8383012c0e080bd19be09bc66e827519e609c466d808b0eba306c14596610dbd0a2e0e080bd19be0a2c673804b04e2336cb27965e8517012c1378cdd04ea33cc13890b119b508ae05f81c08097012cb318cd32c5e33ac6798457045633bc66d92812d0108aeb0b8ce70eba306c22b845919de33cc2d391a083e70c640d4404b83820d1436286df0e8e598c669817319aa) (q (ReplayFast.packedGroup 6 0x12f2b73c4e126d12bbe2668aeeadcb281449c84710a8e15140c984c529055b8e28d8546a1472a5c2c086690cc6428ab70c3eb07c630eab6fc4c9163d5b76308933cadb7595c32548f590d2066c47a56d9a772017aad4c3a91ca13eb61d18fad2b512e1e5c3852cadaf4d14325511da23a5432b6ac67122595b4e2208652ada34ffcae656cf91e6132446956cd9702279c8d256cb8ada178aa3ed47d0bc95616771958527e15b2624c95aead8f4c940e98872a7ff023c9ff56c58c2e16aab61c39f081e00d4261478981f21e22b60c35d1b6d5afe296818b0a014c5e5d984469f7f3efc3294e439c8612fa962d5070695476e2a292850a95428e89f84c0a107011498b4d9d9162171c4714d018a5e151a570ce1d0a951e2607a801a8ef747143c491da8b6b18ac314809a866b033c07e42fd866a16d4284811705f91d3619a85b50a12212c6ce9361226a1dec0ce874d213529e633f867114f1209e56f850915c10bee19a82bd0cf61a5c9628829104e1dec3b882fb25d10bae19a82bd0cf642ac851948d1052209c419908302e21dec3b8878d08ca340417591db015a2be2b04c29d2c111886310862301355af61968ff08def008c37b56bb8c424d042338c5295070c9454156b98a46509c0c493f0ad6f149c73d56b5a80e16ba390d2430a324192278c72109e15ace1118f1c9eef3ddc35e56b1a14212fab57c0df19ba006a89bd13706755ab6048829329550dc61b886c0ad4f56d43184ff789ea5a9a6a6d6ad1a93353421c84371a9135367fb843d1a995ab66a7900908763fe2b55c26f1e895a9eb5386bead532cfc0a0851f0d7d47be35f91ef0d795a9e1568b3ead4b55dc1d745f19cf617c435f56a3842e084cb50c0bb00b54c0ea9e911a928f0a24981488b9116251aa7bd31f0a3e53dab4fc0b700f9222e074888aa5c314647384cfb8a322bd467d84fe838b07144ea52438c1e1464b4596952486199497090df15e91dfe111877e8caf195c36b428d848e391c14686bc825315940945283807e4a0aa23c5c3243113b6af785af08da446a152d53105490476209837d09224c8426293d50f921f0c405912329fe511c276411b823604748bb569d8d164c748b486bf052a38b2a47c8392356131a554c015291d20963328aa92c622092b4dc62510895a662b2861f0bd14e46345939095c70df45715057a0c6415c736c4eb1cd95a5e2af84230bce08f4b4b849f074e3f62b4bc4230abe179c184955c80db01b4225479188461b2c3c884feaa97127caa5801aad2b1464334866309f6176cb4556938dc619bab48c2c7057e03eab47c4d72d1b14642a24df38c3e37cab45c5190d755a2619b86270d791e2e9db878b0c895a0e2a18844ad03187cad5873b18a5264610e8990acfb49f487f93f0acf3187c98e567782fe05540d25675861e04f2b38c3530705399687b8e64acdf0f7c76a566da222135c9d5566181925982b35c455077d599e3dd91992969598e274842aacc313a4090565f8cda1302b2ac1e91bb13d9e8268f670b2e40d2558c3251562426a96cc9cf0ede4b62b28c0810099593e0b8819eac9b1a3c270564b873a3f62a3dc5650c3e51eab24c5bd23954c2e339930aac8712648534fa98cde0c44acb45b39f5233342d99072a72f0dcc826520f8bc2179c14795968e230a343884fa9a72e3ea465f506ba4fa4654a13503b8eea3fea705c66509b2382a2e9d04d2076174c7ce4ee1aa1a12e489f4e3b8ac606e42c14d0f8872483a115c9c3198a42048358ee1045638ea67eccfd1a1d341e6838149028e368a683c04b028a347a589c44718192c1e5898bd9160e2fb267ecd070296051467e4a4394862912b1fd63f1a9e02c469e563f814602947dd4eb79aa6052c75b4aef97922bbc5aa563d88065402691c24b1a4558de1ae840301260f32621c3dd188558d6830907707b24232aefc43d00560f641a9917d2bbe0e12b17c0b12c5d58c62798469155158be0578ea4ac5b59dc0844b2b8a6e2caa231c4630785182e22c82750c7e182a69dcd3b1dc158ae339867516c1475e2298439090a475c0335629a1421302b13c66f093f128424f801aac4b0c94562497d8cd225f2b11c6bd0a5d4fde1af8399261210b29cac4590c7e122a9b8c54b030a151291dd3f7272a161a722c67d2475382655a937117bd29ee5b98a6114f52f2e5e58bf114fa39645ba4e01897603fa11ac56d046a178a6ffcdff02e605b40bc8e449bff37fc0b581751c1137fe7008dfeac4342642f1561f809e422c010804aa42f11ac90b4f0f826e128406f4cc381620fbcb214c4ba54a330c4164b2b88a602bc625928a861b06241868ff4815302a413a846323092c565668b1506f62caa4a2c32f064a2512695cf031a5609347874aeb8a122baa855d0a321565202832c05f05593e968328fa50ba6415a707c17102f6383aadbc0352b6d587601c83b2ac334074aa38f5a9e273c4c81c489b90da03a444d4f138172044c78996190d8a587427e86690bc558760c1961d0a3255bab0ec319067936ae6d5804aac372fac5f885b717c1586621384ff0a023d2c33485e89e2702e4789842709fe14047a586690bc1585e35e89b30d7d4bf6137919a86e74bf41b95615814e027c68d560d8ca6112c05b95ccabe3474c47555ef8cce19ac2d655cd88964f6c22355c7863e25e2adac093012e) (ReplayFast.packedGroup 6 0x36606c810e91e315044784921924216f4ab3497b8c5616b24b5c1eb19b523be47780e29243266c2dc8992923f247c5368a36923f132451a4387801a1e6c1c348ef8b86238a071c0e311d1225e5ca85b9171d22562f78bd491270e742c4488d81f6006c1c6962881c7507c07148818b721252423c9e7170100167f58fe91fde397c0028d46900b19a4335866301be063c0c686be892b0cbcb0940e3892a18640718691873a14a433f899d1dbe0384338883f12d62242071c0e30d211fee1798e128d23210c4724495892a4e242ad86530882147c740924e82630b1c19c81310625140e25085230266140a2e5cc230b2e345467f8c251c81125630c84950b961fec34888ec8ff745ec1ce86ad85d219a496f8e508d23038c3fd8495063a1ab42e584950632038c50286190d1e19c436a88dd168a1a44513892b001e091403d912910960cf4179832f0d5e351c7c78593049a093c7a68fb703fa3c52369cb7b0a122e0a356c5cb092a038c30c8fb116b23944862839927360c6434786712c9a103c204820b220e1944a8485eb0a0a211c35645cb892a172c071831d100a1b4c5c548058b7222044b288968b97038c2e5834f1009210e2dc88e2900b038c32686d4892b038c24a87fb8ca6192c14b96e48b9724342dc8906892b23b430c84950daa13142e5839d274d172e36a80e30ce244a442587fb0b72172c2fd94808ff719c419788f522591b4e44a8ae512011a46a908a328c9b2d142dc96ce8c03180451d462f858e3c3a2e5d1d3177112563478afb01c635d21e4c21b043218bc149864c81c7038c1e4831909290f2630c80e30b961a4426a83c88d23038c18e86190b96493c0718fbd11da0c6426286910ce21a9c41c876f11221fec86b8f0901c23c5c25f848f0da615cc55c96cc8ff72a844b289b88d9f0e7c1c695228caf146c22045cb81c6156c30c924f098a0f26a8f8ae10c2e0f24421455b8d1e2bec92740e3a5da038a24ad31f22660644aa940e381c625ec177c671123d038e17780e3092a493c18a84c50ce244a43c3951525891256177834f8ce21b5426291290f0e46ea177c0e3062a19c4894878710960bbc14b8a3d2ac2105489642efa9ea0d241a7832503362aca167c0410035038e97680e30ce244a43c38653052e53d452840e381c64e04073c1cd25b1038e071861522660c8c3da40e38c32195c07186712252212c07381cfabfe4a14a0040e78cfe4b9c33880e7136e474c4d640e7949619c4353878101ce298c3d893c5141a141402f82ad1485039e33f92e70ce2474c52840e381c625c407189651241038e32b861901c6286c4468aec81c7195c44982b50b1618e430c83d70ce228b42e587fd0ff620046d791290d4e24fc8c384c50ee61dbc07080e301ce0b3c78b849505de06cc0e792e9065e27ea24acf172bfe50049b892f1249a454433286692d890bbe15a86710d4e1dbc167867f22521dcc41c88050c320f5c24a8bdb16662eac363841305de156c9a885d4892b231448088f311de14243678495218528b615a867f125f19c4353876f059e15cc9d290bc911b44cc98f81912ab612641e485268caf19c432b8a5f125e2234899832314365362446c67114821a9c3c686d5065e1314962909c8caf297c42b8a5f112619c444691330646286c32b929106fa44bc51652918ce214f489646578cae29b62648a44911b297c44a8a6d1126297c52593f5111929b652f8a6d099219c48948787148a131452891bb865e4b12536ca6d0aea195a50dd133263e0644a7b9552912718649768893072e4a4450d844f09aa46f420583c9220e3b8c24c91bb0076522429695a491274bb433888930cfe4b9c26291db14be427652091d3146d297e338883f223e273c15a909c9127297c1b788930cae131426491db12dd4276b63893e94bf186422791bd081e131492748938cfe287c97384c50992476c4494a1b872e4a447cb96ea8c3318642de930d14362b9a3bfc2bd0efd286e4588a1b06360c7484e4a1b94be4c3450d4ae5856a19c4a934a5faa7e2b94338883f15da447c3348a5f139d54fe30c85b9261a2b943388af7056a549e97d93a5891e2bb2851c3a321454c362e086198c32239284ecae50c3242749d2924f0b8219c41f983f910d2231c9868880a74b0e8caf6509d8c32171c2e08b8a962b03a484e494d86ee2c524a5c94b0b7a25329c1c6632a7d2b5656a85bd15b14a06b648f168c33186445851d3907242a49e2832f0a6a44b26ced1d3249d360e28c8d828c3318642e488e89b070c3435f46198c322a046ce4cab9b064e0c9d28caa93c7549c64a83eb200118665728d9d2702278c32586191b4207a454b930f07524bb4347811f2702192c30b83212312248cb69808f02620c4c94086c50a8d278e6ce938103d23674572855d0ea2493c26692ed0d1e4c3c1b7811f13c625bc5229703163d13b6345861522664c7c28f84ed052253dc19d57038ce24c341fc8daeae03542449156ffaaee0eb2b7ec0ff00952b96572924e965f0ddc5974ab5a5ee2ad2b7dc4cb11a554fe33485192a7e5a2a33ec67d14915be604982b0adef595c64686baadeb0a2410c56f387261602b78d30908f2189421556efaa1a03f2b74c55d26b20d746f753a7add25bbc25e50a3a74e162407990a2addf126c24e8922addb127c27d56eba20e1022b74c5850cd2))) (q (ReplayFast.packedGroup 6 0x220655c888119f1388e371860d2a25303e83f95611c452656292833d11de33e45378ff1181e4094790857513294fe645b8b96a7eb0f6481353eb87c60f7481053a9a2663fca875d38721d54e9e04a8fb31c254e96a2d8fec99032dbc9508a9c94c7545c64045779572125496f95b10a9e15dc1928a62a73718b44778cf9272b0dcc7f953878b92171c4814cef957233bc67c537b91de23aa9a8d267043133b6492833d1fda0cbc6764871867a06a420a82fd1a06217c438886b25ee21625efc33d03523bf44fb8ab917be3b129a2c6732346171440f8acf0fea15ea98ec8ef261b22a415e88ef082a221c4548905122219cc95052f195724b7c87a49e79fe2279c7f752eb95062ae424a92df0a9e468a846c0992df1328e8468ca2977b0afca918ceb17794b7e24a85bb1571468e33991a2879f0f3c9a28f75013251f23e6ca572b4618343e652c59fce0f8c7f552bdaa4a178295ac01716113afe20a8ebe9f67025404782b08fdf0cf40d484151d8a5584aac8efd0fde23d275fc525293e4112750c2b12bb5392685c821097bf3a843208ebe961f0f4c5878e4897ab10a4b644bbd8cd62c14a914b538d0644a44258b339f662e72543cbe10bde2f624fdc9fb0b7a170c5ea4847950e211c2e18b9293cf279c5434847950e170c4234b2d847e0a2a584c42929e52c1621085e6912b17b444a4afd880e086257bd2bd09f926564ca8be093cf2bdc36985b713ce2e4a369c6d317312bde57b85b717012bde3698bc294df29bc5d14889940e2fb45628b7325ee2fc243ac9172b86229a17ec85510ea21f443d82fd11112bce57b8afd160a1fbc5844ab5882e0232547caf315e1272e5478b2d13964bdc5994aaba56a203a4fbcab513ed27be5558bb913de4bac5de4b2f965e2d7a593cb5306ee2c9a5ebc37906f627124e0c9c116092ad65ef8b5f156a2f5a5d4c9f90b8a281a4cac9951752150455b4af395e60ec25bfc4bb16fd423681e83f1204532d62758cc4995f3b9c1f28ed895e332d457883ff07e60fe465743dfa11a4b141ef83f1205945b68b693bea11b408464d83e5203d37967ba93451ce5378e99e9292999f583c6f28de2996b2bc465a83f507da333265accb507f64172664c4471eea16ca658c0170761090e04c824303952bc66588af107de0fc46674af199920fdc8464ad196162b4423f8af0917322e4456847f11654b1664e83d9194146463469178992f464464b48c9919223e423e88c29c931cec724524da49a31e2948c73b0b65232623d84811191401eb349205013e353a45ec73b1b6e17a245bc8b70b26165c80348b79ea216447ae48a1917222dc45e85f51141400e54285e69c9349ac2f4464990da21bc324885c91432284ae188bc992f400c7248c96a49b3d4491ac3e51ea90a2e14585e2851f0a3c11f50618dc6178a658d06120b20ff465851bb80860ec2898c5a724d5312e1268c4a9c533fbc71482e71eb12cee5b7837716753ed669489e295e70d744074aeb802e004c07e4adf9f6a09dc7be47b384b21eca413c82715be2bac5794cab8042007c02545b3995616ca875d0eb173d278e4f19130a3234dec64a83e119214576049805aa2a306cc15d95e0a2674e1c5735131993240541f29004950f2a1c5c25115890649ac42250eb8b8a2e4286bd19524fa1afa861c5bf11fd1dfe4728879114615542f6877ea1532a6411189d6961b088c4ef4ad988f62cf2543d4b1174127065868ad9150e4bdc4e04bc7a00e3d742cb901c96cb2d943f78b7095db278c5764aaf907242a4a178bbf155e542c5e3465b8cea207c3fa837b0aee196c36b4e198a964dc470c4e939d22464474941e183c24ea27fbc49d1fed07861d18a93089e00f4b1481e100ee024c2199114a15f5004204937122a12f6e24c8bdb06be140284ec2930d7915e60e685788ab715742ad508785860b042c38393074e006a80cc19329193ff6572866e9fd3146498e4fbf87463b8a6cfcfbf21c52f6e24c953327e1229626488a4979f43ac02f4b1797ae2f3c9ce8bda95af2d9458b8d9f15ad226e44d88d89f6f4dc40d24f8f8da234c278ad63906253c3e057913090af044493e81810a8d05460a88856954727a49cf8aa29e1b0e8c2c44efda95a219a76fc3d106ce12f2740c0b1272939d604f93f895df02bc5774001814e00023accd8f0eb12b963338ae49c8f0624b3a4e41850e43426d7c01728dd363e2b096f29b0719c4b15471186161c421c8c49b072134560118e74854302941504cff88a6517266dc0231df930960649234982f11c46c747df82ee1f7a5d5c1b3182d2e561f5958a97070a5c8ae4b7b802242ba5acc0ad2cb50d160b8834495df11547864aed9ffa40141ec901495cb19b46c18af495c3391c2d748bf86f60de445f4a9f8cca4faa546c0972b0929b6336849d093653941714a6386f60de4546404780e6011a52fc4410ca129063478aee947b19b41c882c10f123374a914a3b89c2406251bc63f208128ce28c89a31437528c35f4a0dabea102a477c0e3243118660fb8213042e072c14180590561038e47780e30d2218622adc68b2c4d038e071855a93c32dc454f939f13c125ee345897a81c72834071867f25ce131454088792a0e57f2506c0e30b7a23923d8cb6d16ea27743d88a9a93f72f7c2dc8be8936f1464b4e49ad84ca421a4cec39d0a51) (q (ReplayFast.packedGroup 6 0x1fc12e82450aee18b497584250756110c4fb88b113de2d7424089cb06ee4082212c315063a0c6c08281cd03d2097417081dd03ce01fc2bb92eb2c520ebcabe90a1084a1dfe19e89e68aef0c6c18a824511de0cf418e8d95116233e452090a12c522a341d7957d027e1094704425d863604140f481e703ba0b8418a833d04ba1374b148577208a196e1e7856b161d13761d7957d150a15ac5e9425d83d2079c0ee82e1062a0cf46ca85651162105426e96292afa2a142f384ef04b90416450810505c619ac843877f020a0b8c15988a1147a196c3168667062a23bc19e8b1d0d3e1f2258eca8319f24b7ca298ea08cb70c54477831b1b2a4e044588d831112384c67c883f0b8a32043f99319178a196a3bfc10505c60b0433588a106360c7418a8bbd0efe2c746738b2d0bc6543c7244b1d914204141718a3d062a376419e8d951162132c350477fa37a00e422746a189ce2c72265ccf91572132c7808a62820b2de475f862d11de1dfc4508315067a0c6c18e903d219a2bac70d84df23762624676945d17ca1a84082866515ed3afe3bf88a1062a0c7426f8e1b25322f9619e8ebe8eff2de418a831b01f203d45f2841511ce1dfc4744be597ca5a8a750ca831572196c5314be5a1322f92677ccf90f912f96371906105260a2a5bccd9527020c54458833d09ca57c46778fec963b24947f648a197ca2f54458831d062a2f946ca955511422db41d58b1c87bf0f7c1e983d10132024c00c8ea091432f946ca88a10c5a0c5419e902f27522f94352902f063a2f946ca8315067a2dfc824801916f1412618e8b7f205e03e45f28d95062a0cf4734870b22ba0f4a817c315082922865f288a117ab506c17148a191622f94aaa88a107560c5418e8d95082a2c7619e8bd51639378e8178de320420f8480f4de387b60fb48164bd5802e0f4426f8e1b205d2c7626f8e1b01fa00d465148a1862a0c7418d8be52aaa365420a833d17f2228458e80191fbe2de61e88e68963b03d407c86e3161e2cb43c4809101322f5402d8de307bd2a365bc93cd151a503a520cb1d1111137649284dd07562904598902297cb0c5427295f117c9411645883ab1cd13fce19e96bc9e43082c7904915922a0cbc48c4005998e388472f80c90009351e5b8951b0425339e5e68b711d420a4c1084ca999f22ceca6c916117dd323e6478eaf1c42563c6a34beb91d2238c67388ec97cb0cf420a8fec96c70cf420a90eb208d2cd62928a91a93e38a24e6cb35139a2a4497b8b38957b2d8c55e4b6ba09a40d41f58ca896c727fc5f292f717d522564fb9129109622547f94b17a686491a586cb6f161a2a7244ac895162d2d7654c8b6316ba42144eb4b6596d6517ca3049e186f62dba3d8cb6522521a9c42587810f6250b44f04f618b2616447b0503daaaa33e41b984e7124a41227ccc4151cd339a49f5901f07de40b2734d03327ea410272bcd61208210f48134d3983d234e2709cab717c227e49888b608953207c1da86d70fea12a26b1c56b19d733ac5824c4389c251ba559c32515652f4e949809916592f3604880930c692efe2b592bc96e30a241584b45979a2d124a3c9470c6a5be47094acd8ce62b32428c8811fd9213634186af10a221325b5cb7516d62dc25add07107fa4d9465e4ae38b82171c5ad493d977e24f4571905d07c2414a5dfd635188641641f1905095c70fb41ed907295972b8c5654bad994e41041f2903296db2ae45318a83092a4b7c339837b2bad20c6196904c8f930cb49cb469389ba24942928a6f208912ce55c8cf914c6132c2e3837b09661f243e587f51062395c3494b31aa2a2cc45b04b3b91de33e459d4b6596ca2db256bcab717ba2f84a858bd29337266c55d854117592b3eae48b72899733e42658a62959b19d460290a916b92666160870a888718b41d58673103e202c221913315e6358c81494ff28d210ec56785b71599110e339883f0fe64d14a45855113322efc56b844316691c2e10d870b042d15de2bb8a8297b323bc1b9948117d52cee55b8bd9057a39a2593d0b90b5d2c761d5909520423e6459d9515166242a2520c3ab1482408c81e8b1d165e120459355178bce0a3c2f04b3186ee0dec598551586f20dec58d4a4194824c562e49218a6234bdc5ec4e69956e4a844fc4c819902277a568d09515a12c762e393150cb64c4458e4e0994de14947348ddd1abe05244bc442587224ad4a798425281d370626288478cfe19c46e091290b8e211c2e4884b1c113ede7db854aa34b23bc67c834d9b062e8c8948683234a53643c385050bd619442a3829703260d32a06c8eb11d2238c9ab88ec922b2454485940d12092cce477912910962e8c5cf8683166553de5d194d98d06454aa58c32f11d94e56477862d272927ee4fd961aa53b24444548915110e421448c4f9ba93e3e6a89ec415067a44f27cdd1a525390bf620a833d03521494a4f82fd1d863e6c11188f6a53b558497788fca27b06a4292949f1d8644f4ab04bf983522fe24eccb67212e27624f3c52513cd303e55c84950a9e468c2db8d96979b193494e96ce934f2f3489789a684fb303c48c886f04fa23ea3f7c7ef2946242ca56c5b71229528e2e18896a8fb1054a3e4bf98ce63bf45fc547d867a06a4a17546f95f63fb2a2ec095011e3a82a17cefd1d5d41fe766890c9e433e747e3824d1ac1) (ReplayFast.packedGroup 6 0xcf4350444380fe0c6c18a8d950f9a4dea082c97500b501fe03f8315067a110c86a81050cb64e6a082c31d00fe0414221805921aa0c6c18a865b0af607a4a06457ba1aa23bc67c833d042e086c0fc90b90af60ac232dc44300fe4354b2a940c80b301642038fb68c93340c4374443820a01fc18d831d062a110caaa8d950d3e1a943328407082a1b8a254c6a509b2365418e82e1219a1aba221c315067a0c6c25484430c9223bc316837319f2304c1ef4649888612a418a833d2caa105432d87550c92073448a8a05168a3fb23aac44309c11abe203870a8cb70c7422183152caa2bac082804307664a6425484150efd110e254810506de01fc18a833d073a1fc49ca810500fe0e74221831d062a51f425487ef039a1922221c105095201fc1cf82db01ea12e422144a9895240bc18a833d188512a6082807f062a0cf418d831d073a12a44778cf917f21a9c4d3878116a62a8c5f644a98636041403f838d0aca1b3c25482e114da12fc30cc4c5249e23aa254c2e30c321e22082c07f062a0cf418d831d0a52196c86a8d950d3e1a9433284c509b2041435781cd082a2fe437191bd0416113c5ef87b1103e12a41be89cd0fea505459046e3867a2fe49d391290d4e212c3c086e322791abe18d807f0a52041418a865b0d4a136434f86670cca0c7486a8d95067a0b8c57590cd0e1646f402b844f01fa10544f395a5277256ba082c65b00fe1a9426c869f0cc6199c332831d21aa0c6c6ca8529062a0cf43578059020a07340ee8201165a02540888c0f17f21a9c3c08b350dc72bdc08995831145041608282e3219a351a357c9470bc642e49a882168cb714a4a0643df91de33e497191290d4e2af4425878124fe0f7a324c64905c513761978ab2820b04142f190b90425110e346969287bf23bc50588ef17de4e7c5644105aa1e0ac203fc8b1020a0c5419e831b063a0f7c0e681dd03d2079c221865b048a137420a8acd00fe54041d583b106be1a941b78415067a131435791bd08951abe3168b6b16ca12a4471407f862a0c74082807f082a0cf47348693890624b41e9465b862a0cf41ef831b03ba041432d81e903ce0b642218f9909df342434983aa88870f7c0f482e1020a01fc18a844309ba135c9fe935c89bb18b4477833d19dd110e03f83df05c2041418a831b03ba079cb14950105b207a418e84dd21424d7434684ef0dc6278c8de92592ada023c06f90b308950f7e22183df17a913be9078b2d083a108c27743df80fe110c1ef9555063a486c2bbcaeb23750f7e2218bd500fe110c0828315067a0c6c18e84b3082a0f7c2bb91a9006a151c07e805b01a656bca7645779eea39a21efc415067a0f7a259c4d7243e12f2221c105062a0cf4221939b1bb212cc082831b062a0eac32482e31ac646ea259c10500fe0c6c32482e301f215dcb51870b128e4264b654443820a0c5419e831b088612cc477862d06e633e460990290f9229ac1228f9f161a54ac1bb86af206a1d5459b94eb16791abe1ec90428967110c082831b062a34e432482e309660f3c00c865a8c930c6c18a866b05822cb4048950f1a8e588410944b3867a03842598e688887041418a833d088603e407a864911de18b467c87c91ca2161a324c44301ea03e4082831b2d4642648308bcd00b6251a2bec5eb195115ee172929c8aef12ec8d4854a820b04146ca937a8887597c171425d94da1302094c3ab025222c2082d655020a0c546ca825c884b340c647425d882a0cf427193a482530cf409484e328b6408a094cb31117e2cbcb7d8bfe820b01fc2b28d95062a0cf418d831d1162041453684bf098213141b78129039a077416c866f0cf2097421295490e764fccabe841d084613bc93085e316524b1422144ef812a1b4468044438ba2162c5d68f210fd110962b284ef24c2179a094c10514da12fc26284c1062a36544588565067a0c6c18e82e30cce0b041618a3d241e4c04542873b007204a410d8623052e3ecc8688849082a43ac6818648820b0b8407c831506360b6c08281f72d4504162b290a1020a178c85c823f22720244a81410596525a8a03fc315067a0c6c18e8105039a0b840ee81e903ce01fc12284251b2a110c2bb8acd0afa15ec3d894e1095115f619e8acd0c5a22522bdc577103e44a43d887f510960dec34f89c1226619e4a0a86af1605110eb1490a106de12fc2628415067a06a4a17833d17f2207c3fa857b24ae153c5f188f7155e2bca212c31b020a07a403f831503ba091447781cd067a22c467c8443159a2224709881f0b8a10943fa92d313c1110e18d810503d201fc18a81dd03ce0b840e6962906de23bc5c884258ce643d45839493167501fe03f810505b2079c0f481dd06360c5422184250afa3424349c3b10cc633aa2bec8b1039a15dc32d833d1cd115de5418ab914c60dec9784425862a0c6c08281dd00fe110c0f381e905c20cf418e90a12c5210547f984cb0352149434f8663084a545c413885b088a3774761814b1abd1096292865b293e1092265c4232da239c2221c1e903ba0c5419e831b1b2a159445895170846110c49284cb108e1a4a221c5250e760c540f488b105b2079c0ee82e1039a0cf4b1490a106de12fc33784c50cf209742128dc114dd109681f903107c6412a12ecab90afa33e203fc10503ce07a40ee82e1039a0c5419e831b063a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c01f8887048a43ac25943c9862a0cf402c82f1079222c21a6c31b00b20bc445883150aca0d341d58ceb1766138c39d880e88ef48f45ee44438cfe22c49c391ca884b0d74a03892d07990f7e25f880f0cca19b48a7911a879f1304332849b2d760f342d943c9882a138ca2d8ca287171cec2838c52869b138c57842fd88da24b2171ca8717b90b6625f827d8cca539a0dfc05905e20c5413e82dd09ca06fa13ec05905e20c5449284e716c622c20dfcf172be22f920dbd26b0c95041666f8a5e80ff165c0db405980fe0c5419e831b063a110c02c810505b209f40df865307360e2c32582af00ee5734235952312720b8c21194e504160bf486a86a50d3e131433c841517f23e6a17ec64b08d624e42ed85eb07160e6c18a833d063a105417e85311c32131442b868d0e4623ac06e86b3084a406445542fd872e5b9a0dfc10500b2110c03f831b063a06fc623865b06990776913844a837f01fc02c82d904fa0414221831506360c741c881bf0d3e311cb6b83c9069a0abc8e881dd29ca1054458833d086a129490d81a901820f3c3338e3907220bf4b5783df0a56112a1efc64b2b9a2d6c235949f099624e21e7cddf1ac211dc76242fda1fe49f4b3e8d03293e21a443385bb209506fe082807f00b20b6413e83a50722110c18d831d0d1a29b4a91866f05c606fc2b7864b0bb6583216cc1e90b0619ac171427d80fe0bf418d831d020a4c0402c8443062a09f491882d921aa1a9434f84070cca0d34a7281dd2a922efca79813f10e10b6613e8d83020a48c403f844306360c5416c961d0c9600641af8bbf0bd60f7a16cc10500b2110c1a681dd05b10d364cc82e284fb110c03f82fd0f620164346831d0dc60d34082838d0d9e29b4171866f097e07742b784c50c96176c13e8505066b0ab4a4f42fd820a110c03f8c4705fa0eac99181e90e150bf603f8443020a311c1e4831b063a4c0402c8315067a0cd47ef957d14da1c2c89c81e72a9253cc09f91e5079e486c0d4841505fa340c42c43cf820a01fc2218335188e3f7c385957d05b30b648c8433583d20ba419a434d820a0dbc221831519f21fc412ed65511dd041602c844300fe0c6c18e831504ba0d34082869f0cce0b8c32584a929090d36329844f055e46f48e8807700221c2a082c10500fe14a402c844306360c7418a83cf0c320d3470c8652869b0cf420a8d8303523fc42bd88210e4a0d32254d5692cae11bc00c8369257a24e21e7c97500f90d3643788fb1196221c6cd87ea84bb01fc294805908860c7418a825d0d3e199433384c105c651943498b6d079e1f2419e834c879f082c329434d9fe20d3416d8fe4869b0d3464d83eb203d0d361fb83dd19390b6e56588ae84bb04142218315067a22c420a825d05b6111c7ba8de285b722c420a833d05b64e6212ec315063a0c6c22181051162097422791bd199109764588415067a097416dcfe516622b8c2e0894c84bb105419e9027098a22c49088b30820b097402cc443062a0cf418e82e1020a0b6c254834d1126376449588ef0d5e1c2c67c805928dd0d3618e810500860c6c03f82e105b625d403b84a908860c5419e834d219a1abc3858653080601641029139082a3fb446e83cf09674b547ce434d863a041403f82db09520dbc2218315067a1b8c3f8834d0806194c1028ff1079f06a4a2a88f51d5d0d36221810505b612a425c82e1042e1c2c34681c285b7041402182e1088601fc18e83350aee12ec352807f08860b84082804305b60cd6495897500b61c2a16dc105063a15dc082804305b6110c03f80f509720cd402d82af0c9e388ca904335820a12ec458804305c2110c03f831b063a25d438580771fbe5604407410585c2110c03f8315067a0c6c18e8589096643341e78531020a0f5c86a86530c961c2c70c8a73040a44e42f58057080a113c19a91a50d1a1744b77932b011a52c4326844f067a13141a68feb0d6651546a48b388c9b409c79190411ac23e7401880a525aa475a082c07f0c9a00d4082464d85c20c7425990cd08861c2a1e7c31d09664334170807f08860c5418d83cf0e1646f42c4833d0c9a1a9434f84050cf2192c2ff85eb03f610547f88bf91fd61a84779915317311a860d48efd1d72345c7468ebb0b2e577a326c33d082a310a2bdc64d1ae90f3e575833d09be1a9420a88b10af60f3c6f144b385c201fc221831d01f21a8437184b311621a344ba96a300b61c2c00c81c307a212dc3ad46a185c201fc2c4831b063a0c543aa877f0f621a823bfc07f05c225d407c844300b61c2c00c83d10af91d5607c807f05c225d407a82db08861d54325877f0f631364352477f8d1a1844a368409096e388a3aad6a300b642648f28f750afb16cc45844439b2a01fc18d831508861ec42be81e9263915f618a807f08861ec46ca831b27024c72221c77f1b2a110c03f831b063a0c540218aeb219a1ebc4ba83b30eaa360cae6864b11de10442be477f9b2a01fc18a831b0a521dfc3d8931c8f93194c8e8844e8f630c6c18a860d14ae1d54327926705820b8a3bfc4431b2a01fc294831b063a0c54866931d0eab183452b91390c9d110e2218d9500fe0c5419e831d1f7a33644778cf90dc62fe44d394cf29b11b8e32984d51c311a86477833d19f22fe44ca96c90822533c654465b83d2079c1d583b106be58322bdc8ef19f2) (ReplayFast.packedGroup 6 0x37440b34887814a475a43ac13717b520962af85e72dba4c22142c217050a43422f0c8250bc121c61d4801a90df543491d48698ce257ea42cc6651fed12c607484b12319213e8b4861f0d164b3cb45933c908f045c52a4831a3c235da15dc1b305764d3a3fac23d061227b23f9c4b52a251fc66ec80e28fdf05ec9d047eba61239cc11f809926791fa628387cd8b66102c45842cda33e0b323e4caa903851ed672896268f63187c98447af8f221792152c6b70d720a92166d0ef05991e46313862501351e26111877fa5424be4957475b807a26b23aad29f05191c8e391895e8e6f19ac4be4723892225b20f0cfbf03c11b8e7ec80e289cf187cae09679287608cc27346cf988e085210fc21f0d811ace00880768d5f2d1c9b44341852a0d02178cadd0c6103d64f188b080b30bc407a80588d4311ac35d4693a73e2a9232dc48108fa2542326c5e70bc2189c93040f581ea521c4754623ade20d7c23c4619a4e2392a030c9df163601844b445efa4fa39ea2bdcd051b16012a2bbc1fb24a24272294c543143513be61183eb18390bc607a82f111d5139e28f833a888747b422144cba176456c35e44b386763dda254c1830d7d11de19289ba888746e435f4429827a06240c586be884b148ca97425d919222e207ac25d01e90f7e6ec88ee879f36ac6d443c986ee0dec4a94341a3860d0427e42fd803610a48f240f585fa03d46dd88ee871751e45a443738caa468a17ec31501ea23bc17e834d8d16187c2b285ad0c3e1a2cb3c90c10d790b7e26382df21350cb64528a9485fb19fc17e95d123950bf633f94a323950b9633f95ba85b31464b4a92e10f2248fa0f4c68b0c3e0b0207ac0f500b20bc418a82d903d237644778cf912560cf412288a9110e244415e8223180a4a8207ad41f01e90b6602c831505b20bc467c8ab901ea23bc66c8495140a255a16cc0f5283e0b9402c82f11746016417882e5062a03d498688a9120a221c66c82d912150b9607a88ef19b20b9483f890685cb03d44778cd9140a19c4b0594d722a50b8e33891d285b3153c339868322521a9c8a987730f0e1e047fd8ab105b10b7e10e811324050b662c991a285af105430687b48587108cb0641d58a124d8a094cdeb187d03e662f938d07e259ba07ac05905e20b0c4778b9f058603d402c82f1062a03e4094899d06360754477837319f20b7c16b829d26be510a094c2c311de016417880f503d203e418a8cf91ada2a041ce81d505b204a416fc9df0d060b7633a915285b317bc5018e3f16dd03e602c82f105860c5416c831b11de33e40ea82d72886214c3c688bb069216fc14e80f885b31ebc07a42d791de2f644ff832f29990b0eb2a80f481f327fc2fa80f884fb19cca7540f9a73a213c36c8645110d03d607a805905e20c5413e831b05862f745f8867301f10b0e67c82c317c2532c50542c381f219cc56b8ab713f25824429427d863603d4502805905e20b5c13e82c3171e16e489d42d780b20bc407a82c3140a5922161c2d70586242216bca0504f90b0e3389357058503e667c80f905ae44a441f86a70d021dcc3c3884b0fe61e048a99443140e2b147fd8ab10b26403216bcbe729d227fa161c9f529d22f4213ec9fb2395079ea148ae081eb0c6c07a41d591de282c5648bf12a56580207ac0f500b20bc418a81d500b20bc44778cf90ce62cca0eac8ef05c652ec5ee89f917c204a6a66948081eb0c6c09480f503ce131402c831507160bc413e85eb03a909f62b282d70b5a16bc33284010981079e02c82f1071604a418a8415058617ac0f3827c8587159416182d7a172178a161d3ab0b590b062b285e3217216b20eac415249e09f2094c12900b20bc42f58d8329620752094c3150aca178c10e805905e204a213ec27d17c2282ca658bf084fb53643398b9083cf19fc338915323962e4c2e1887483ab2faca7b4129867a52c447588a311d204a45f58a370f0906fe474944711c504a647185c311d103d602c82f101ea0cb4165838b02524d2c107820d040e0c5419e81bf0072540420a805b20663c8c6088d611f8e3d945e681b305764d3c41841bf867a10547918c111bbe35847e38f65204e00bc12881b303aa1cdc3778f93225904a602c82f101ea04a4458832d062a0cf420a9501175904a6458805905e203d41968315067a1054653902707e2410207ac31d00b20bc40df80f5041e083410381e7025200e402d80b905ca151cb5a854a8253016407a820d07160c5417881bf041e081c0f388ef19f2090c094827d0981090e9a5844e83cf0c6c2b282dd062a079c336866705820b0caf786232b2e090c01c9002848715946f780131612016cb1494ed2891079e18a934b03ce00e4277805b05b202e425a854729da4ad452d83ae83cf15940f38a9f0981079e458833d09c61054a2d90471f86357478f938704a22ea207ac31d01e903e64fc94bb08ed03d618d834d037e079c221805905e222c417e80f5062a0cf467c83c881eb016416f82d701f203d425d84b9101e0d7418a93290f12551412183cc85fb22c40df81e70b660e2c94d82fd07990e2e16e8058869b0d340df81e70886016417888b1062a0cf467c838b07930f7c21290eb17590e2e16b84bb09720e2c407434d83ce016445882dd079d079e18d83c9069a0c5402c82f10886138c02c82f11162105419e8a8f0022)) (q (ReplayFast.packedGroup 6 0x14149e78a012662251a082c1a1034604120eac68f01ce23bc0df81b900b20bcc6dd864b0ca6184c30882af013638b418c819105dd06e602c81bf11de039c347857103aa0bec2e385b9259636ec18c88b103720bcc263856514ae183416f82c124c242e43328217080a1dda263c525067a22043698fee86e7480402941d58d1e2bec347857111de07540df8dbb098e064c02c82f301ce138433f83730c1a194414b9482898f1a3c57d868f0ae223bc0ea81bf0b8e36ec2dc805905e618e421a85d101ce138433f90111d6a1a5c05788330f1a0dcc306865120360a5c22c84870f7e1f94303828106910dce18c833d10a1075602c81d50d1e01641798a3a820b058c225841d020901ce039944e85f7016446942ef882a3fc20dfc571037d0baea84954a85bf2c9c2f141e398361a820eac68f11ba56b448f40e780b2039a0cad0330b363d92073c1e3062e0754477921901ce06542e182df2b6607bc4f489d50eca1dc42b992e885bf16e42e185e083ab4864073894c832b486407381e311de17440ea83170b8628242dc85c3032a259449341d5a432170c07385b903aa23ba133c1d325b107562e8893b032a29f20dccf9709aa0dca073c8ef1b7623bc66c81e3243216e447785d101ce099c16f81d503720bac48685b90b860652175c99f12fe52cc4c341d594ea24dc5298761098a476c0ea8a5c85bf108c16bc3172c190b0e90395cc84cf48642dc85c705de2c0a0f1d21911de099c0f1834d0ae2528a0f1c2672432170c47785d101ce19cc17d81e305860b5c16f89a5291d0b7e2e1867311e10b5e2dc85c3032a2b1a161c565114e131c48b41e385f6099c0f192190b72170c47780e717d22aec3ec82eb05be108c262877d2502447c8c68b6684cf23bc6dd82d701ce48642e38571116223bc6dd82fb03c616e4347888104ce06e41618541175e1de45e145418b7219cc2a0921317490b0e55f8aa714f22ab20dcd1db037213149c58761113d099e13382c285f7078c90c85c311de039c17d8976898f0b7c36a937685f716e42e185d1098e0bec3a6860d14ae194410e82970f0a25023a6c99f12fe250c3a6898685f716e48ed8cd9098a267c17d8942898f16e421195a312e5078e90c85c311de039c498867f03c636ec5388a13098e56cc3be81ef2075078e07392190b8624c452688ef0ae2211c2dc885303c6183452b8651043a290c14b878526c2285a0f1c68f110229d45298a1103c62972429c5b911de476c3258cd9098a17ac8558a74908f16e42e18423108e29c42638a7d18a61b563c085eb0da9211e21195a31491131e50982df108e131a133c423221e112c01f807104ce0984327920323ca04cc66f47d98b8616e4339899b17d117864b289fc8af34a9c34a457386464e422b6c78f251506e61cb81b886e7108c24c8397055a55740c58b8681cf15c402c80e68373135445240e781ce06e42e18b210b72254407141b98ada28ac073c19901ce06e2171d42b033106e61b981b905c625320dcc8ef06e6170c0cc81cd1bea17442bc8a71144624ec0ca857314fa1354ad982d12d8606e40f6457991de336447785d1126e06544a3456d8af206621b9c199039a0dca0ccc05903310d3e370805083330f7c0cc88ef069e19c45c089710336534c5c9912f2a860c9414b8aa1062e4ac44f295fd171d0d3e3ec834f0bc2214a162c2c50ad917861ef81990cfe23bc3388b930bc22e3c90c85bd17160b449c894bd13c9178615a92430c1e178497291c1202e131407084bf1685214e1ef8199148d1f660cc83df12e1178633485e08f8f104410e85e68dab214ca4044e789324e0c7fe42e58cfa1a52168cdf309cd066636a82e503321b5402c9219129a28b447783df0b8625343ec82b50cfe1a3c168896510d2287c0cd8bcb159e2774ad98df303de1f1c54d48699236259a3ecc67f0b86262c50f892f16a91b5690c819907be0b8c36a85b911de25946dd8cd90d1e19c45e1899f140244bc18b88808dab0ad43389129107e25943b987871096447c4e781d1065e53d48869481225a02b47ed42e38b7223bc02c82e30daa4bb452446d580b22942171c6390ba21b5417181951265066645f819905cb48642e18b2083330b9402c92190cfe15cc49785c7116213542e188ef0b16174449d819514fa4e442a5832303265b520cac67129a60cbc8638195033221a48a5827508ca4b6a2b9c5c30cfe23bc3388a4d05a215cc5ba82b5272256cc19181ef241915ce50f886c85a3170c33886d5225220fc3b987871096447c3ec857312ce53d49e28ec929020b44a69827508ca4f0a2b9c37d1d7a129c6a88573139d254e33895bb0caa4b32172c05907be1a3c17285c314ca248433f8a1f159e24be15a892e917f22fc90c495192a233646dd8b3892a316e44778cd900b228c4a0f864b138e17ac0e98ce0917f23bc66c82ef0b7223bc4a38951062e192c30788be92a316e447786710c96183c329849512c5251e02c8dbb14e9234e4a38878917f259450041cb8472072a1bbc8c511a60ddc45a42db917e0b6a4a6c5c31499251ead688908adb15b4936456b8ad62c12496ce0b2299245602c8ee892230e44b5745a580b21692485c2892d59232602c92b88543007c1504745815e1d1245cc35519fd22ae1fb8cda86e70dcc8e548a59f2242ba450d53d1391225654296ec9113) (q (ReplayFast.packedGroup 6 0x141c7ab84f928b228de0a38e54945b28048454a2b9eaa115c5008a230f761ee48d787ab0dda28ac7a480b7017622d46974a2b94023d54139826f1e9a3d145158d2f145a3d3c845963718f128b69f4907d09d213ac0a18e471ca928ae50080b329ba31e2512d5d51e9d288e5008f55013a121421c8d2f016e287c7a4404f9eaa3d6422b8a01009e34bc05b80b51e92287c7458f55068a1eda380ca01143e3d52027cf551eb2115c500809d009e385c0bd87ed0e021edc3f38485086a10e47a990c9142713a4288404f9eaa3d6422b8a01013a024c0488a131d1602e4b298c791e92007c02786e90f82287eb228f5a942f31e400f8f5508ae2804ae94a139eaa3d6422b834514023d5404e86df0f6e121421e84391e9e3d4c39d84032b0e31e2500cf5501260f5c5008f5707da0f847a791fb1ea128166dc8a0392163d4a500cf55012628047ad83ef1a523d3a500cf551ea20f8c7ad49459caa246e87f8e1687ff0ffc7ad490b8286051c72a80cf278d23469608e2704920934778904f1e8922d68458c788eb323440cd885e8bdb1a1c42290890d791486a3b811e892b251c0d643b5839a1fc2151c68909c5053eada86d1287e48b406f40cb863e0164540941f03ca519c0a78dd928661624786866306de0e9c18b9501076a03fc065869f0d3a131429082a3067a1254573889b1b2e375c6ef83e31bb5125619e805901fe17b43ac88b5092a16fc54148b59bc2375c31e913307d637141078c328eb33e342df888a8bdb0cf407f85ed116a105482645ed867a37f43ac8ddf0bea17b45b289451496298456142a3923615dc04882a329551d6619e84951bbd1486316890b1235032e18f8f0d01fe1624a808dd9049215c4271945b0a4241dc7a08df911d6280c44d8f8d113200b43ac81b51b02075c0608357019514861b7824901c62e5cae38a010b7e28121dac1e50b122a04a33836f2866198c786831f283e01646ec80ff1c36137c34e9445076a3e3429088da876b37e407183b494234d5424f4a09891e14049b74a07a34e5024b114a0594f643a2501c89b11b63e34722889894030c5cae38a2515b64b0c54449ff91de0c9456042fd826e0bf2457caab15e1222e44588ae93f7082435248cd919a245c23f88fc93f313dcaa849f78cd219ac06f49f589763e123b0c6730ec11c564a3871503511a8625a83b0879f1a841e749ef8022567a4f6c059149d1a3634689ed07d60f8c63249ed9daa0ff463045fd8bfa105a4f3c63b090d2786274852493bb39cc864910493ab073493949cda61e501c9b649cb83ca0f7a4e0c32f1c291ff62b295a30e76518a295c3e52c3d0db6332836d0d3910c67a18f3118ea3ce464f8f1086db19948889343093612643368669096a13646f7911b0b560a4c1b684310c661a7c10186528863251c458956f0b650db69a18def0352113c21585e7063e0c6485c42efa8e20bbc218842b0126025c36a42ef8ca60db417781bf138214aca38970105561ff445dc05906411ff61b682ef037e270429594712982248a346ccaf18cd195e4f188ba86db160c995864a85df195c2c1947105de0db232bd4710cd2157c9dc84fc86db13f4250892285df13dcb18836d0c964cac131904f138216041af804500b2195c0b482ef13924f3452b92850eb613a431c85710642248c104814302ce0304a8680f30d1a3cec34783d70b9e1ff48bf8121082a397a177c64b2656160427b963106da098c827835f1382160402289c904120bba4e4d1890625195e2348440837f194c32585ff08d64cac2c08583267a011432b84f7037e151a32bc65709fa077c24f49c19b7651c421693b908d61b024d6c45b2335269e2db8384831b1a1c93e818d284d269666c88ee933f4ec4260499d808a0e744bf499ba06e35646ad4999837626644bf839b007a1124827864a93333ec42af9410932b5b6c205498b80b20bca4c3c319037608fc933909f176125fe0dd805903d925f61cc811e92ef074c77b4973a6060f322f7c43d219e45f20c6c18d0bdd25c605192fc92db114c21b881c92c70f649054957816245649048249086a37424a8d1870f3a11848fb93bc929b009402695d5014e3a524a4caa921dd251e0c18185284d046608c96f69287558c47049418a86477c27e493ba24e4304422493387fa0f8c64e4931801e32c2294c6870a524c82497c091011e0ceca5f4927850e449a48dc6870966025c28f82f0921b0f4c1e880932ce523c630983d091bb120c93586ba887f165c21f48d3802a003c0f648bf9ea211847ac48b59136227c2fa8f8c914f3ab47738eef0c7e3aaa178c2f1108922962bd8c2307b2196e6838e4d1a0e342c6c845419292196c4c543b5876a15045b9488183b609aa436c09129f921a6ab482ac90a724aca538d8f00350a2e2af828a90a300f493a484796b654a2419c55f0ea1205e60c86428fb3093c7c4477da7c654042c046adab521ab23bcd0c311691d8633a867714711d36542844a8dab337c32546d380e202fa350c04b1b5609446de461399764a6a1c8ccbb07211076049841d2b9917861d585b28ae7205c322454196ae2b6ca188968898f2b445e48ad916150beeb6f8b1085bf18842d642c18c42178a0eac095012e18da0dcc1b9063e039a0dfc0bd287d06e60df88ef01ce06e40ea85b923b6192c9658dbb19b213142f586111c5a) (ReplayFast.packedGroup 6 0xd6c9608149049209446dc8ef101a2010489f88c906a215c49b5456d811e02440498d311a5e3d5421e926f1e9202e463c8a0106824b02279c4e909e50d06027866b0cce19b40488249049a0d02279d3e91ea50d067d48f44864f31e4167ca0123f10a8602c80d113e9013e04382a10126013c04883271d1649bc7a482cf18f213cc7ab8a011eaa422c96086e90492094412687c11de23d148768da11eba177c2f782f788a63d4a150c093009e02441938e8b24de3d241678c790a0a28047aa809d180210d421c843d1ea63d3c1af93cd13f2174472a82a11eba116413a863f21161b7c3d487ed0c12181c0ba9222854310d40278f5508723d4c21e8f4f06be27e472a93cd0ba25644b18809301220c9c745926f1e920b3c63c87e126563d14337826f049a1ad417b822f0e8e0a8217bc2f505ee0d047a64327859e31e400f84f31eae013c5008f550a721f8c37086e50dd21bb439787c1190639542b68f4f0c1610d421c83268c1728047aa809d011e4ebc03284851b72114c501456d859e31e42798f57003e28043f186e90f821b843768f550a72013c047843d20fa25b49d78a04891b242c6dc42cf89e63d5c0278a011eaa027404780b3017234bc74585390c163d3c21e82cf0286052c0a38db91caa242c6a28f5309d2114c2b693e8859f02cc6978f550c163d3c21e84f31eae02e4745853901763d24500809d20fa1bd43e082cf0919182e30596371ea1182e0598d2f01723a2c05d8f4909e63d5c0278f55013a182c7a78745086a10e47a9835f2b2227e42748e55028e05ac37e8121018203248f68e168dfb115438f91830f821bf414d94fa8e8b3d5422a80b91d1613cc7ab804f14022bbc3dd87b923321eac3768db3016634bc05c8e8b275e36e404e808f00ca1d140a1814709d21c066a28e548c1702e474580b31a5e3d5421e8aef0f764664a9b44f3809e3d5404e84f31ea211543058d2f0e0202ec05c8f491d161eb47a7843d005625c47a68f5b0c82258c3dd87b923321eac376917d0e8a22dc27486fe92e302e474580bb1e9228047aa809d04e605bc16792088f5b1c0420380bb1e9228047aa8f5b0c82194c57347018c1634bc7aa84f31ea211540278093012231e40918e8b24de3d242f7860b18f234bc5008a2d086a013c3058d2f1eaa10e47a9843d1e9e4f34049809109e63d440918e8b24de3d2450087bb0e0211fc92392b115fa2b9a380cf5509e63d4422a8a01143d048e6978c79003e3d5422a8a01013a064c2fc80bf0dde1c6439687ad0f760a5c84586df0e023d3c0918485190610d421c88b59caa0c9eaca8f5282473d5422a809d180214c488084e90e8a10e47a984f71caa051c0b581230fda0c9c8634745813a023c9d7806522e62812380d08b0ca31b7c3ce92a48c17280405980b518f23a2c8fc8f55009e13cc7a880b51d1602dc7a484551402027404986df0dd21ea43e08651091614c47ad83471e9a1d7435486b91eba22dc3054651816e3d24283c2cf1ea913ce2798087810e34ba279c093009e3d6ca038f4f14023d5404e843d09e63d2405d8c790ca217f47ae85072ad251b47a986b5271e18e486545fd88b2279a283cf4f1eaa10f402e8f5b009e280404e85070bfa3d4c2248453090a14c49ff92f50c3e038c59146518bf21eea2fec44f2c6113ce02794071e9e3d5421e805d01263d6c50082970c8217f42028c79017e17bc2a190dd0f0611647a98f5d2ad213cc28345fd8906446c57385a30ca117be5008f55013a3d6c845864123b1013e0278f551eb214dc74580b9017a0862027cf59009e3d440438d2f0bfa3a2c05c85ef142e3d4a2f7c0b918f2007c2f78f5508ae28049a680bd1e9202e463c8f5508ae280404e8093011e10d421e87e11e9e3d141af826f085a1744380919d23e647a499a81771c2e439472a4701849a09bc116916b03623bc4aa48a2d12e205dc0bd8e5501aa385a2fecf5508ae280404e81710bfa1d148cd85f918f202ec1678f488bfb17bc7aa8457140217f463c80bb1e9209cc1378f4d1e8a1c043dd87b923321bb445a94b51ea522d67aa809d0122177c3f08e271de206ec6d0956504920c3c51b80688fc310d421e921706be3d3a2fec1711eaa115c500809d012617e43dd87e1090a10d421c843d1ea63d3c509933c8bf3280451645ef9eaa115c500809d1eba28ac7a480bd1d1617bc7a983570872121459587bb0f7228f43d585fc8bdf3d745158f49017631e405e8e8b14023d5445a85ef147620522f7ca2b1e9202f474581711eaa115c500809d012617dc2fc85ef1e9e28f43dd87e1090a144c21a84e9267928f650091992a3922d67458f5514020d1436f88b494573d5422b8a01013a09d474087b70fda43f4512c17b12890b3e3208f5a810f02dc0598218809f3d547ac8457009e28ac7a98365010e34bc05980b718f23d2413a826f0e023d747a287bb242e46bc2228a24810f3d647aa84571402021c37786f5235e1f043808f49017622d2043cf59009e28ac7a98365010e31e405d80b91e923a2c13a826f1eba3d1490b85df086a441c71393af1de236e4ad281bb059d021e7aa8457147a3d2405e8086947b28043808a3b8f7628b68d7908a810f28ac7a980871eaa115c500809d01263a2c51686df0dca1ba43ee872f0f8212142458435087a43247a784e90a2617e4ab48d291eba)))) (q (q (ReplayFast.packedGroup 6 0x575421b83550c1517e625d8f4f1eaa0f642fc460b9f061b822fcc04f115a15b621e8d2f00764ecc67945118a4a527c7ac44f381c62e5a246d2951ca90e1e1f38f5a86ff23941bec84311d5034e07f80fb01a612f21a0c75b042d0ca62358f52864f09e4b3d4311a4f20862186d2651c2d0afe18c81a4854349947454283851211ac916425f819a27d211fd0a50d4a2e7a0dec0a524ba01920a9c3ef1eb5051e9178e168273116422b8f5d13663d62091cf5906ca113c4fc40319eb6013c21a807b0492048c105928700623bc47a2837d06fe06d439941239eb63d24109864112ae097cb55403184164a1c7788f45006215d40da838681af3d6c7a482130c82255c243827304de1ee47a68f4522fe06ec12f92bb2231034621e8f1a81673d447ae88b722ca18ec0a94087809e043c007805b080a3d447aa8455015e3d6c1eb801500d23d3c72a8db9018a05140b58f590a6e040c6978087232a3d32043d3df022a3d247a2828304b657a418c823e80d3101c01c96a3041653f2033c05901fd013e04380d11eb2013c7458f550a6e115c500809d00ce12143dc87b70dda02cc0328029003e0d147788c7904163d2414c80688167035c6dc804f1d1602cc0478143028e1c02033cf55087a019c7a740d79eaa03447ac804f1d1614dc22b8a01013a009c0a581031e9e019ca6a806480cf02cc7aa8093086a10e499e8f52809f03447ac804f0126023c0488d31017a34bc7a480d71b72048c38c8067049209341a08f451caa05dc0e3823f0292031495d406782461bbc0478091012634c469780b918f2007c0598f55013a20b468780671e9e3d4c21a933c8247023c04880931a6234bc05c85f918f1035e05980d11eb234b472a8177009e035c0de808f0122024c6988d2f017231e400f80bd1e923d540688f5908ae280484590070dc209cc13a826f0dda3d347ae8f450e220c2c11f85df0492343c7a940d7811e02440498d311a5e02e463c801f017a3d247aa80d11eb2115c500809d1de2422c80382510dc209d413786ed1eba3d1468780670fc23d4a059c0d1009e19b427484fd0166050c027830d1e9a035c69780b7016a3d241a38e8a81af013c059814301b6023c09c8311061a3d3413c80d11eb205f406b8c7901723a2c0a582bf1b71035e7aa80d11eb2115c500801f2cd102ce0278a01016634bc0918e8b017231e415080d71c2e0ca4acc83271ca90ca65168718864f02f47a480b918f228041a091e281af035c91742a181a23d640bb8a2482473d540688f5908ae027429b81710a221f9c398819e820710f4a6a907c8167013c05b80b51e923a2c05995350bdd02ce7aa80d11eb202d474585370166027470b91a10e5a46bc19340d1809e28047aa809d02063a2c2b680d11e9e0a8463c894d0dbe1b8437292390dda1cbc0918e55091a41f40cf8d2f0a6202dc8808f4909d20d1c0908f4d01920ca2246c48d010d048e0688f4f1402040c1508c79129a1b7c3c78123009e3d5404780db0276505c279448d81a23d3c5008103054231e44a686df0f1e048c745804f1eaa023c0a3848d1caa3d4c06d813b0c1313a49f442a18246040c745804f011e02cc69782a1028e052c72a8db91fea0afe01a9690854303447a78f55016634bc21e80bb1e92048c02781031d1615b4500907d0dd61bd491c87c1244a3d741509535061a1bfc70b96611ca90a8605d8f4902061822091c14301a23d3c7aa812318f20d6c0434123828603447a781031d1628047aa80bb01663d24697843d20fa1bd43e092251eba46d42f740d1809e040c745856d1eaa02740918c79017602cc01c8f491a5e03447ab94071ea2115415f860b054236e40b380270682018c37583470fda3d3413a91b51eb9182e0818e8b024631e401c80b31a5e03447ab82bf080e280442d46099d1617be1a38f4c857f013c0478143028e052c72a8db9109212eca1240d1824631e40598d2f01763d2402781031d1615b45008f55013a023c29c80d10286051c2468e551ea60d047fa8453110e0bd41888003252e3d12068c12318f202cc697804f02063a2c2b68f551f961cc43e082bf01a20d741af8f511ea610e457742bf9eaa040c745804f0ada3f2c39586ed0a72048c63c80b31a5e02ec7a4809d17e6019415f843906be3d4a2b6c16f02da3d34194d5351c2d03460598d2f009e199c3368029004e3bc46dc80d1174d048e0818e8b1eaa023c024856d1c2e05b40918f570a720c9c37286e90e5e1f04a0c83291ea6123466b8d2e891b052c24643299eaa114c51142cf8cb23952091c04f0092040c74594071ea2048c05b8f490ada385c0b68f5508aa027416791af25fa3d140e3866d0bde3d343558f5d0e22305c06d83288bdf01240818e8b280e3d4409180b71e923d5422a8b590dbe0c9a2b6c04f01ae47b2081c56d1e9e024c048926f1e92023c6988d2f017231e402786670cda28047aa908b0dbe1d1c081843508723d4c1af89f9277239542e882bf23c605246dc80d10086006c89f81c71de245ac7a242bf809e02441248251049a3bc47a281bd008a462411f41039402422c37086ed003e013c333866d013a02449608e2700ca092412683411de2050c7a28e55037a0114464823f029246241ca82bf020636e22b6c093012249bc7a4808f1a6234bc05c8c79009e199c3368a011eaa027421e856d1caa) (q (ReplayFast.packedGroup 6 0x33602180c9000214c402780c1019a033c70b8e5502e603f46978cf31eaa06bc08487130f82076402d8c7883b303247aa804f19e603647ab80010a6202ac1fd82f6835f0f5c2018c7901560dd207ec0cd1c2e033c72a80fd07ae100c63c9229211503f60668e17019e39540b980c101b23d5c000853102121c3c87b872d0dca320c74591a918f20ffc84540d983b2097c0d780d91e9e12ec1ae9457143903667aa81af03b2013c00080c901b231e407e84530d55097e000804f019233cc0ec825f09aa12ec9ad425f809e032440d831b01fd076602780010192036463c85311ea206bc7aa924d08aa02ac07e8f4f0976076421a848500561eea0ecc0fd1e9e02ac06480010a62013c68e8a1d1a5e0d7c8458f530dd210e4b2341af800213540afc0c900cd03f606480010a62097caea92011039036653384d500cd03260008531009e050c06c8d2f0076057c0ad8e8b1caa05ac0d78f4f1eaa02bc0cf872d235e575463c85271eae076430580fd1ea2385c1a9845501920c72293c00101b234bc0af895c835f0364697815f1d16056c72a816b028600042988f55015e067c39691af035e149c63c924d23f1149e7aa81af1ea2115406c8d2f02be3a2c0008531028602bc02780691eae15241f083bf0bf106be06c8d2f0076013c0d7832989c231e20d7c0d91a5e057c745815b1caa05ac000853102863d54057819f0e5a46bc0d791f885ef10d422282f7090906be7aa810387fa3d6a06cc001028614c406c8f4f020631e40d78e8b1eaa0ca4246c09f211612343728f590e5e593a288cf451cea3d22194c54b0a8e501c92641af820603647a781430002055472a81af18f214c47aa8f5b02e6007c04f83fd05f2422c21a84390dbe1ba47a992390f825664274933d2b4211447ae863b0915040e06c8f4f0286000402780691eae040c7aa85111d1605548d48e5507ae100c7ad8f5108aa042c70b81730192350c87c962d04da4d9c45b83291c39144600080d91e9e013c0349506877f05b48d083bf0e511386201805a81b30364081c0a51ea903660a180010a62013c06c8f5709c207645338f551ea20f5c22a810289c3050c63c835b1ea903f653384d501f9036626284e11c2e14442938c7901b203f2293ce55000214c41fa908b0dca1cbc641810b1d15144648d84e182861384378907d1ea913860a180010a6243dc3979295234239540aa8e8a85f3422c04f82f8835b09b404d416580a231e2000c0011eae3d5447085391d1605947ac8185009e06b21dfc79d230e0efc004810886eb10d42228f5308a60dd2246c0af003e422c37086e50dda1cbc03291eb190610d445a41af8216385a0d3c0af06e505960008f571eaa14cc47040fd819a00d47c040b388da2fd40c58f530c12149a015d25f18f100067aa851107ae0594027802b1d1600047a780fd18f207647a88f5b00b20d4c07f95710286033470b81af1eb2138434792f501663d2c18c81a6863b02bc8d081030e6234bc3e08031090906be057853712a21ca48d040fd835e03f212fc04f086a10f46798d2e835f00047a795d50dca1cbc36f91871d1602bc0a1835b1a5e056c72a816b033e14dc7ac91f1252a385a000ce8b0002385c02c825e800314442008f51080e000463c41a7882a3d3207ec16500cd00ae7aa851107ae0594027802b1e9e010c203840118f23d440d3924101fa06bc7ac80c11c2e39949de41a79eaa31e40558f510286057c0aa8d2f1caa007c84586df0dc248e4376806523d610d47a9831d13ea097c0608e1702e6254409095931eb100ae28883d702ca013c0d38c7903b23d447ad805906a6115407f814302be34bc015843d20fa06f437e86ef22fa1e5c4d341a7809e575436f91870dd6069c0c0817f091a385a375c14302be0d6c69745118a22059470d8f568a23059426f42138c96208c97a847125e624e20b2cf5504263d5c0b2859d116614447a886eb06ba3d541098f5702ca14cc4208f588dd71bac63c8f5504263d5c0b285111ea23d3c7c8856d0dff575437487c112da1aaa375c165009e299a2cec3f91eb514461098f571eaa0f8445881659eb6084c7ab8f55009e05942ce839d0dd6100c28886ff0e0214e42998e8b1eb206140d6470191e623ec2e189a511d11bfe1bf8f5a8a23434c35185110d5e21a2375cf5b04263d5446088e108fe23a435288eb06fe4f2407145f9a3e2385a2dcc8c5119616e4463459d9eae3d547a78f91081243247a98437118615b629c85331d1644247ac41659eb6084c3bb83971f5a5b0c8508f4f081e0164069937510f215b4778820b03763d247a2824d02ca34ba2b6c57511c5084e7aa84a5097612dc7a7856d086a167463c844f0bf21c5c10945f9809e12947aa84b709763d3c2fc856d086a167463c81d91eb63d4437e917d09b21baca4286b48dfb0d4c3cf91990f2a1eec9f38ef104163d24058864112c51ad635a95cf12091bae851943713111ad62dc94ac8b3b182c05580252baa1b8437487950f8259c41c183891ea20d441aa8f531eb655a42fe85751eba3bc42ce85a3227d17e635a84350bf11ad67aa84bb1e9e182c252804f14ce31e401295d50dc21e54b3883831ea20d54355c73b1ea5182e02783d907e23d440ec8c788adb12ec7a78f55009e15b446045f989763d3c7aa84a5009e17e47a881d90e7631e47a983f1004a) (ReplayFast.packedGroup 6 0xf0c31d86411eba3d24235842d041637621e1cf551ea2115400480431eae0d041ad835f020602940008db9004e013c600848b0a1a1eec3dc8e8b23321c1c3e9919d078659ac07684d10b1622dc2c685950016038c2358c270d8a42f42e88f451e9a0adc13c8230847f12947ab853108fe08fa1becf551ea211540218f5706820d6c05280011b72009c0278065037a1bbc37a91990f82121457785331d163d641e18c1b1eb6190445b82891e910d6e1f083311ea10d060218f571eaa02940008db9004e3d4c21c80650dde1c1c077859d001200046dc80271eaa3d5c7a98439068231e401c84a500ba4d9c7a8835d08064f2a1a0c3fb05f1010e7aa80a5000236e4013835b18f2010c7a991d523d5010e1ad8c79098a00247aa80a5000236e4013805d07fe3d44926852b05f21b7c37086e9230e48e48b387c101de0df4745840f00863d649de830c80870004052805d07fe3d4429586e90f8211541af854300862fd41a0440f9d1610d41ff8f5106be1314027847f081e3d64b028f5b08d2491c9dc81850f2251ec97a93f886fb3d540008db900120dbc1be848d1eb214c45fa82d326f239521adc4e100133d547a781531eaa3d3c1ad8c79000236e42888f57001212942f98f51080a021c26f45f3a0fa1bbc2f7d1992549149e0008db901a3030c0628944801341f43778707014a009c068800901dd144683e86ef0e0e029425591b700120342081cf55014a00046dc802702063d5c2888f4f07da12ac83e80d10dde0024409451182063d5c31c8f55000236e401385111ea610e4229859d03791446288835d02063d5c31c8f55000236e401383310a4e3d642998457037a4ce421a8c79219200e420193ba8a4f144419881031eae3d542938e8b0a72123463c854988061cea293c51106620d740278c1b0a2a31e4201951f1ee914560008db9004e422c17c8435219227e41a0c4e906823952288c1031eae18e47aa80a5000236e4013805d1ea20f8422a81bd086a10e47a9835f0a1a3a2c28889f92c6256449dc8e55097e13a428a8c79068214aa28ac35f1e260bbcb0e45119eaa3d4422a8f5707c218e47ac853309161edc4a8830c8a1b11540008db9004e0f840de84391ea610d4052853929f61ef4397819f190605c472a89f91eb1040e08186391eaa02940008db9004e01742868f51080a1cec7a9843908a6019437a87c10912144438e94071d1614dc7ac4511880a1cec22488c08a1b18e47aa80011b72009c22a850d1e9e10f41ec81bc8a1b040c270c04f00d1040e31c8f55014a00046dc802718f20d6c7a7810321160be436f86e9086a10e491c87c11ea60ffc7a88455091614c42078f5917ea564472a84e926f20d04745440f902a25441868e8a87ff100439d41039eaa040c63c43f3ab421faa1bec0011b72052c29b848c86eb00046dc804f018605ec8b893bf04da1c34a1f86ed275e3a2a1a0c0011b72052406286df0dc248e43768121000236e40a4804f02ee05d47ac8f4d08d24c4c93c85108653254448d431d85120a542f78f488637030c28a93bc84bf4d4ca1c91b68217194c1058582810f013c043810b03b700e4270410b810e0d742988f55000236e463c80210156042c1e6809708a23d6c1fe92b703b1042e7aa8c79015600046dc80210a62013c1eb8401009a3d6c36f86e50dd2461c39787c102160764228845901365bd47ae41d9809e122cb22863b1e9214347ae410b8a6200046dc80d91eb21524a9c81811c2d03660008db9031e06140c58e171d1639540a291a0810f14c47aa80011b723d3c06c808702d2042c63c95d501561b9439781d908ae3d642a1818b1d1639540a2819e83b33d6c7aa8c792baa1ba43e0853107e22074b228435087a3d241a08d2e8217025c0279684810f03647a785311eaa021c2a18f5908ae012463c840509c64bcc4864049809e0fc4aea80ab02121ba47a987c12ad2207424584351eb60124a5c408781b23d3c7aa80011b723a2c0438c792baa1b7c8c381112782385a043c001080a1cec0ec8e17021643fc236808683b33d3c7aa8f53086e114c0578531000236e4027816d1b8e34bc589814323423e84395873104da1eac3e0809b2932122423785f31eb9057e93e8e16821710147014109abaa48044b640fd88da55a49f284f72b6614ba06cc0011b723d3c7ab84ab119d012631d86211eb9007e20786fe8003000406c801f1c2e042c2a5401f803e3d3c06c8f57009203361f98f5a819300d402c80fa8093012472a80d91eae03240008531252a1c4c3eb84cf094a019a024c01f01b203240668d2d106a3e4402440cd819a03642a48000819b007c06c80c9180e4fbc25e8049862a03fa012c0250fc5007e7aa801f02be12947a880d91eae0f8422a80010a6222c426790d5073a1f3c7ad879d06fa0f0a021c4692aa24cfc21a8d2f014a121200fc043009e0ca47aa80fd1a5e007c02480cd06ba03647ab80010a620fec84586e90f82042421a84391ea6119c86494b903b24ce431c81db1eba18ec7ad41db86ba14c40278f5b2c8a3d245b881db042d0766027845708b23d647ae851b0c420f52084c0d91eae0fec84586e90f821b9439786e10dda027c06480010a62121422b845908a63d647ae8f53282e234472a8f49190604e474540fd81b23d5c7aa80fd18f202ac1fd837303b103f6021804f09c1))) (q (ReplayFast.packedGroup 6 0x11147a784ab005e3d541f684c3086a040c72a80c5009e30040408077028646dc0c387030e121d1c91c879b07120e0c2b8800b01e225fc7a28837225903c6000805d1a5e01f422284c31e9e013c6dc81031caa031421a8f55010201dc0a18f57236e00bc1f684ab0e121e6c1c48ef10aea3d6a040c0011b723d5c255802f07da00cc01e8c791de25754370879522ce0e2407881d310ed01f623480011b72040c72a80c500ba34bc7ab804f02463d3c092807d00f637440a1801318f246dc382842b0e0602042749248824b00046dc81231e9e11a40818e5500ba34bc7ab804f049206b40098033007a10ac9dc8c791de213a42e883f50cb23a2c60d826d04663d140da822d0e9646bc09241ad80ba34bc027831f00f1061e0008db91eae040c72a80c502d63b3c7aa412380ba34bc02792ab063e3472044c05d1a5e3d5c0008db9009e061c04484ab0245061e02e8d2f000236e4027802f02473d3c22283172555022617a80011b72040c72a80c500ba34bc02781331d16022438c91af0e0e048c0778f4f02865792091c0011b72040c72a80c500ba34bc7ab91b70286048c63c8125abaa3d52091c317237902260c2804f1836048c27482f5000236e40818e55018a3d5c0938125011205cc0ba81431c2e3d347a582871eba3d2487381ab1eaa31e4298863f2671048e17a84690206395402e8d2f1eae00046dc804f267e3d3c01784ab02663a2c60d8123220e10bc7a88f55086a04f69d187930f3a54da099c0c5028a4eb43ab41238ba200046dc8f5700ba34bc234933f1e9e12ac017831505ea040c72a80c5009e09b411d8f45024603bc38187471fba04cc1178f4d036206d41248f4b1de24c24a09412380ba34bc0278143024601e40099550824700046dc81031caa0514745805d1a5e050c21081230cd64624a878033007a0842091c23b06260c5c1438851237a0842081c05d1a5e013c0818f5909ee062c0918143282e04f40a7c00f062e01da091cf551eae017469781031eb211a427b933f1e9e0fb40008db9095600bc0c5804f0136048c70b80c3236e1c0c38487470f3a1e6ca9b8f5121924f9421a8383001604ccabd81571d1614e478741338ba209b417a823b04623d12091c1031eb203548f641039eaa01746978f57082200046dc8533003e053c10b81571d1605c409180af033e1cb439487310e1e1f4c3e095391c2e061c06a81ad1e9e11141ad88150206013c04d8133085906b6057853302e2067c39887c10e5a1f4c3948411009e0fb440a8103035a0d1210bc14f00ba34bc2088f55003e3d5c0008db9181a11147a784c30956217a0a7c05d1a5e10447aa801f1eae14cc22b80011b72050c6068435088a3d3c01784ab07da053c24287bb0f2e1f4c1c480e709a5053e7aa8f5700ba34bc0a18411003e30342228f4f07da00046dc802f086a46f42998457022602bc0588e8b1e92085c12d91d11c2e3d1477881b50fde125c278401f98f202ac00f41338066374400d831d0469048e29a80011b720d441af83651e9e3d4425583db1e0901760008db900ba0604745405d800236e402e80db9caa0524004405d882201740998f5909ee31e47ab80db1ea20fa4234809f1eaa00240a193d921ba0b2c70b40db882201740998f59030a013c63c80010246395427b80090286429c09d80db029d048e1b280011b720524198851480bb0b042a48f4f08ce01740008db91eaa002421e81430292395410b8e170246029422b837485833d5c7a88f5507c23d447ab80011b723d5400480a50286052472a82171c2e0b2caf38f590a660b02165c455000236e4027853105823d6427b8c1b2af609b46a18179060a3d32160c0c308aa05ec4a8962d06361edc3e7848b2a9a134210bd3d90a8a43620ecc0011b7206060a58008826731e404f801e81a311b41b284330ba2432421a80011b72013c39d8c8d07ae034406c818b030a064439587290e6239547458f4d22fe1f040a287571fba0bd47aa8f451c56121422c8f5c81a3159404d852f0582469c52c401f9eae3d4c0008db918f200847aa83fb0a66115c02693390dbe1b943ce87d5020603447a79353003e3d42081c7dd0f3a115c2998f5308ce11ac7a88f5d0c76118c2cc85f52cd613442fb86950a1e0d6487e912081a33d5c7aa853318f20fec22b80011b72008402686e90f82121421a86df230e54e470b86e50faa013c99e84e91e2e034404d826d21fa395406a810307564c8caa483df09a1040e63c8f571eaa0fec0008db90042013436f91872a72385c06886e90f8214cc22b840d03b23d6a068c0011b7206040c382cf1d15010e12882750c7a361a004c0011b7203440048f55000236e401380431eae0d041af835b020631e417c908b086a1b848b380ef094a04cc10b8045081a0eb2099c0011b72009c7aa800900863d5c1a0835b020631e484586e122ce03b416580ef094a1b7c91c91e304920be421a835f08ce52e48648217245615fc10c84e9000236e4027950f013605a4491933b02663952081c00906821524081423f86be4eec86441039eaa00240218f5706820d6c0008db9004e0df421a810301de1c0c38492390fae08fc7ac8533099d08fe1af80011b7227e4ac893b91caa13a49bc933b1d1605d47898f4c82073d540818043068200241af837d086a129411f8f5b2c3a00046dc8f57094e) (q (ReplayFast.packedGroup 6 0x3d3c303835d0806387a034cf5707ae0fb41f08f4f17ee3d42024c01f009e1bcc0c891a725fd00260048f5900923d44034807d1e9d01a67ac804f001201247a88069246a31e2004cf59116201d400480011b7201d47a7802f07ae007c7a980491ea20d5c22d853109b63d540578437090a1eec8cc87971eb645f41c2858b0ae2111c2dc407587ae007c7a980491ea20d5c22d80011b72013c2038f5518f23d6c0578021009a00ac36f87190f3a0f0445b8f4b1e9a05bc5ac96591e8a50240c58e550f0a1d5a004c0491e9e007c7a98f55086e02bc1eb8f511eb6102c0048e55031601744b187bb0f7246643d5917d27d222dc274944080bb013c320863b1e9243847ae4009803e3d4c7aa8437015e00046dc802f06ae116c02780c5028a00246979667198617f402e8f491eba3bc41448f4b2cca15d47a68793268e045436185d11e8a06c412d824080bb007c7a98cc304163d22024c01f1ea600046dc94071e9e00bc1aa8f55015e114c21b804907ae101463c8f5b021257549b585310dbe1ba42ba92390f1e1f0477884170166330c2e88e551e921ecc062816b0eae461480582251e890126000940708da0f341b380490982021a024c48325e61392018d6bf0a49007e0008db900623a2c00f81811a5d007e0248f5500623a2c03c8f590a6e115c02e8f51015e10d400f80750e76121420281a718f101e602e8f5100623a2c7aa80af003e00046dc873b00f20f5c20295691caa31e432c84e9220e034429895b30a4901e60c580fc80bb00c474580491eaa10d40008db900ba3d3c60080891caa03140b5814501b603c40408079009e09b404d81911e9a0a0413c82731eba3d242ef825b0d660902078c0011b7200c474580891caa05140b580c5010201e40248f55086a01747a7804f18024dd418c80db04da026c0c88f4d050209e47ae85df2175036e1ec845506a602bc01787ed233648248bb87030f264664076838522fa0744879408982ba013c04084f7282e053cabd408180923d5402e8f4f07b211540188e8b015e10d47ac8537090a17bc3dd407980923d5402e8f4f07b211540188e8b015e10d40008db908d2106c7ac808102e214dc0cf8485028605143db8e5512a251d470b404980623a2c02e8f4f000236e40278f55015e012404b845108ce11a42358f511eb202047ae83d902e214dc0cf8143028a303403c8e5518f2003caea8c45034e04ec36f881509d21f742fa8512809301247aa80311d16007c0008db900ea02247a890c90e764cbc27484051caa196463c4089811231e4606831f1ba102267aa805d1e9e1944aea404980623a2c7aa80af00ba3d3c0008db9009e3d6422b81710a6e02040cf8143028a303403c8e5518f2004c1f895d508561b7c27487dd0a261aa402483291ea101267aa805d1e9e000477180870092062409a84dd1e99020602e8f4f003e1cb48d795d518f2020419f8f50810301747a785ef0e5901d602e8f4f07ae0f6439d8f50806301747a7804f1eaa00c463c80ab2baa1b7c91c807501023d4423383650112026c60d943f02d2060c7ac8e551e9a115c87e828104f20ccc7ae85df024e035e274843281133d5401880811ea2119c9328e1700ba3d3c63c95d5235e02547aa8c790156013c1888f4d02f2086409c921d2cb23d12040c30d08aa007c03a805d1e9e00c463c95d50dbe461c8d780ab009e4ef47ac854317ea306c72a826d02e6466a03ac0011b7203040618146806301d4697805d1e9e007c027803300b60f5c2028f511eb60d4c22a80310dfa149c1e088b708d61b140408f4d230e02247a480b10c8209cc3b18249266646f472a814302ea035a044c04f050626cc70b93bd1eb102061a980011b7200bc3c987b727ce0e1477885b70416258c0588f488063007c02780751a5e00cc02d84051ea2115402e8f4f06a60f5c0008db9086a4f5c72a80c5006205dc0b9815f1eb101d60008db900ea036a03ec3dd1eb501d600f8c0b1c2e09fc7ac817b000236e4061805d1e9e00bc0278f55014a01d422b8f5108ce1ceca1f83d7080a09b48ab816480eb0f6422a93bd0e261e9c753405d803e00046dc805d1a5e0ffc7a88f55001202940a581491d16395438e8c79249a587c36f8c0b1c2e254413f8f5880bb00fc027844500f20c7c955401f80020174697801f006601f403a8f4f088a100c11f40758102050c0818e5500ea3d640bb80011b7203147ab91b70e06461ca9c8e171eaa3b3c150408180ba34bc00f803300ea3d640818e551eae00046dc804f00f211147aa8f4f07da14cc25584cf000236e406287d10f9e459c8c391b72a72051470b90e71d1501f602e8d2f003e00cc7ab80011b72013c7a8807d00f210d42228f55027a3d3a03ec0751eb23d5c7a888bf000236e40818e55018a0174697814304be3d3c2228f550a661f7c2748f5b2b4222dc2d788e4803f01d47ac8411003e3d5203ac07d00ba34bc0008db91eae11147a784ab005e3d541f684350112040c72a80c500ea3bc404091b70e121e6c7ad8575071102060008db91de23d5c7a784ab09863d6c2c486a50aea2d8454c80e3022e443c5a7407580fa0174697808100ea00046dc81031caa013c8e880f1028a498c74540f19e920174697807d1eaa3d6c320808100ea00046dc8f57088a3d3c25584c30ca6259a040c0011b723d5c02e8d2f00fa) (ReplayFast.packedGroup 6 0x3d6c0048f57000e3a2c24284870a663d640c2805c809f00cc1eb80011b72009463c8021069e00046dc80091eae12ac0128c79003e3d4c1aa803300420f5c7ad88ab1de2001c745804f0f2a459c1c18435087634bca6d814302ae01d48db400980660f5c0008db9004a31e40108009000e3a2c00f8f53009e10047aa8f5b1e9e02acaea8109086e0d549b586df0dd215d43c787c11de252649f48cc30bfa17442748f491eba1ecc3a7846f0d8a3d647a6850b064d01261f888b080673d547ad802518f200ae1fe88b0804b002402781db004a3d5c7aa8009003e3d4c0008db91e9e00bc1aa83ed086e12ac1c18d3f0f261e64274878f0faa52642e88f5b01c6134c298856c804b3d5400480071d16007c202871d26963d3c6a6844902a622b2004c0071d1649940158009000236e470b80c3003e3d4c7a8835708b6001c7458033296a012438687ab0dda45cc20b84e90ba200947ac84eb1caa01a40a181571a5e009c03280a300d61b1c7a48249036208848af8f4480d3001c745817f07ae04ec00790fa804b3d4400f8f531c2e002401980490e1a1bb48bf94b5004a01e4034407d88e21ae4aa04079828601f403c8e5480fb050c0038e8b000236e40ab89b31a5e3d2401380a300c901e60038e8b030a013ca048f45000236e4061916f1ffe0bd47a68295255900967a8801f1ea60d5c22d8e17001200cc01283c480d3001c7458185009e06ac2a18f5507c23d5a024c01f1ea63d4470b800900660d5c22d83c5000236e4061804f277a57647ac8f4d1e960092019c0011b72030c00f8f5306ae116c027879f0f461eac87b8417277a4a54aec85d11eb239547a68f4b25fe33946b3830f0d6e1d52015ce171ea2007c7a980011b7231e4010924d005652d2004ce1700123d52015c7a30f4e43dc3749651277d002621a80011b72030c00f8f531ea20d5c0038e8b009e10e421b8d2f1e9e00fca1192ab27ae050c72a8173001202ac0588c791e921c7412d82651eae3d1477890f9036a3eba004c173000236e40618f51000e3a2c00f8f5300121c34387917f135a048413684eb1eb2061469884711eba09d413d8f4904b63d12004c17300024efc6dc4007809e001c0b88f5503b202bc29b8d2f00563d3c01984351a3a050c0cf872d00fa0764697802b1e9e013c0198435007e01ec004835d075e2a04a804033800e3d5429b80af003e3d4c22e8171000236e4019919b1f421c3c0a181451caa01240348e168093013c0ec8d2f00563d3c01f8077062e3022019c1d91a5e00ac7a78009000e3d5429b80af003e3d4c22e81710066385c03c807d2d823d7413a827b1e923d1402493dd0c72050c24494b7033d01f600481d91a5e3d4403e934b249901f600f8f5306ae4664b358f5480f30764697802b1e9e00fc0038f550a6e02bc0b88505003e3d4c0008db9009e1cb43dd819f21b6050c0a2829b00ee39547a4825b04ca0354a3a889526aa13ea019c1d91a5e00ac7a780071eaa14dc0578171180200cc7a480690e1e1cb40cf814327ba09e48634069800236e406193bd000d012613681d91a5e013c13d8f4504b60ac2019c0011b72030c0038f550a6e02bc00f8f5308ba141c24487bb0e1e4ef2015c1d91a5e001c7aa8537003e3d4c22e8171086e042463c815306de02bc24287bd0e5e067c0a18b128013001c7aa8537015e007c7a9845d000236e41eb802b1ea200247a7802f06aa10dc084848518f21eec202879726923d5a004c02b1ea20f5c0ec8d2f000e3d5429b8171000236e4027840318f200240d7803280570f5c0ec8d2f000e3d5429b80af02e2007c7a9804f06ae01247a7802b1eae59ac3d191990e5e1eec03c8fca8093007c7a98357000e3d5429b80af08ba10dc24287bb233259aa015c3d703b234bc0038f550a6e02bc0b8804f080e00ac39687bb00f2067a019c1431a39009645b8f5a801300843f191b12831001e00f8f53000e114c7aa400780123d5c00383d71eb200947a78bf700d100960048f57019a001e0038f5d00923d340b780091eae3d640008db9009e009463c8021014e1f8c03e86e504f21cbca0480d90a723d52012c0011b723d640038f5d009e01247a68025010209e4a04818b1caa0514062818f1c2e05bc0048f571eaa14e476783bf1e9e00cc7a840819eb2001c7ae847100923d340048f57000236e40278081028a39540c5809b05120d1c7a4408182de1fb43948fcb1ea9001e00381d91a5d01a61c38f50800f00247ac800700d23d5203ed1570fc5001e0038f4f00923d3414080091eae3d540b7804f015e14e47bc8fa10f8201e60a182f71a3900ce2018bf6800f00247ab80cd00123d5c0248f4d000e00960578f54800f007c7a9816f0502009463c8355000236e4255802f233647a43838797233a0e0c21a843b1a5e00cc6068dd1028609241a391b71e92001c94387a11e8900961fa80a722ae009203ac0c51ca901260048f571eb2007c7a980011b72013c7aa81d9015e14e46978f4b1eba012463c802102120fec3f193391e9e1b7c374863f007e1d1c3e08f4905ee01ec943875b04923d1477881b50f4101260048f571eaa013c7ac81d91a5e3d2c7ae8069015e14e40248f51003e3d4c1ab8f5b0c7645948cc87bb29f501260278f4b1eba064400f8f5308da012404d91a704da0a1c7a28f491d0218fc3df88b90fca))))) (q (q (q (ReplayFast.packedGroup 6 0x44ac7714127813256d4097837081a31464004884500b20bcc2a286c12d16199457a90df261223bcab484e301a204bc1b8809927ee102a068d5b511b603449fb8dcf1b7e370c6e58c4b1b910026002851908d6002470e863105b2157c078854501720494b4784db1e75049602c87fa81e31464a1f86c5247e2bd2004c46b009e189c3328af500120c7c18b91df002e032c216400988d60244027866515ea146456e86272ad2198c3338293052a02540028c270bd6104409290bf281e002409781a48013044c4778b9700b200140c982f30b0a23bc0e680f1001215542ea9625101a202c3c693b71ec6277a092c0590a32056419094c1024a21449418586824b146422783a7112a077c8ba41218b7a1704573411f89b223ac09088e9134a20ec08f84d906fd048e0368bce8243131402c88910242170c08f88e282434a9c34c411f873a1b8a08bc28f0fd500ee30687fc804b113424c8ee300765572002c025000a151c28b96e32da5045608a845d08ca41b208ad06908be41ea084cdf11bda0ff461c410587d622c2081c9a11306104c4ad40f191de292c4ff91ad158101f65da8582804b00940028546804b03c402c892b004a192c329941f08e20a2414b9411020618dc9c0930f29e225ac0e6838f00fa062c0c889c911de246444e877b1151040e32589750a3e2742012c025000a152a012c1030c9611c4329802501e2135c03581051271040e329864b08e203c408181058a3e1102081c92b0ca60aaca08864b08e2016490a811f1272062c0c89381261e07f4a03832124660c4a03ed4ed21c5009600280251346274c2a380f11b3d0096002854b0a8e03c401294ef0c96084c2ff8471010218da012c025023e25f4290807921890096012938101e201f408180cb294e01da03ec025000a151c0789381089611a449c4025800a151c07895eb0896113c20c835f22065b8c036865321c6098ca96832111de33e41708648800b0414329807d03fa082432585ff0a86001407888ef02120c640d08e1d1c6e3e2c237861700490426082865300fa07ac07887b3283e016405e864b0bfe001419095b5287e1b149fd89c90b020e3c54b84e2800b0014082d2850a89001608285810e3a150c26d8653017a17fc325807d01e24a249da92f525e649940ea8939068606dc0d2846b13c6050c18c815915060012082c07d0cc6399c34f407d81e24e0403e8653017a0414ada81a5128e24e2082c07d0b063cdc26d85890e3a4e049f183190a5203f619e88b1082a022203ec98b0c964e0407885830b12158c07e807d0a8a1c7438540fd8ca616241b785eb017a4e040c980f101fa075449c81a508e211ac18c811f02b215140e783df098a2e5c5048ba30d020cac36b8a9481fb160c331961681e3194c1558109017a03c42af80590b02529c325810507261b54b068321030605fc07e41098abe03c47d885470ca601641558581294e192c15783931b76208c36a8f4b2546062cb06832101fb177c4e440f18ca606fc73986110882568c73986110abe16049348dd90bce09644c3820b0eb607f493381cd0c1e087414b8059276a03c486a81cf26d2131407f800101fa236c439889f1cc220a43a9825281fb012c6ea8dad1b9a10fc6e540f18c22157c2c0926913c6183c9b88dd9130e07342af85810ae218e4078868f09ae46fc445804b1baa36146d640f19bb2157c2c0804509c62a5c8c487f281b7025c0478095030a50fc9e840d9816e085206ac8b72c3101b618c803d81aa0c5418b803d084601b4b4b897f133201d43b480f0807b036c16b836b01aa0c5c18a80d900ea440c20d810901fa232401e8045089d04260dd941081e30e0422340db862e0c5402f960c81b30364a60885281b30c5c06a81df282203641b5960c81b3363c06a81eb2312214c09b80d881ab0c5c06a96970b06529c334866b0cc6158ca0887b5026e530406cc5010626106c07840d581b20354036c423240633a42f282fd026a01b466f40d581b60352081c0b72159036e06c83150836017c27b80db01fb017c333831301e30644b6940db81b20c5402f84f70632107c20d8411062e036c97696d303220c4c4e488ef0cd6194c078839b007237bc1e682030d3e195a078c64b089e29cc77185eb052e239c3b086dd0baa53fc32a89c1120d036e18a805f083624e429196d281b30c5c06a8423282207240e3841b01b20dac07880db0a365b4a078d67f0c95036e18b831901aa108c20f80d906d61414a0880150022106c10e86530c9624e42f580db062a4a7c47786790d1252243b0881f1fa2202c5f78f1d17c1036e14b81c9062e445c10e852d062e0c642828011011e01dc18a8def089e23bc33c868916f636647e88a0b14fe0b545f040d9862a017a06ac44b062e0c6416140d191b65bf2066c3ef186902ce9a58a6702cd02265d68933205a0fac6504087909e3f6201dc03b019e056c07d40818aba1604694936c80f3194c1058581290a0da44ca40758032004c0f6406b8d1250749874069a856376202ece1d009f1464b4582950d7d00965cb8cf90011007e00f8024809b3df4848859b20e500ce7bf859720e9007eaa38bc6801351547f84007831627dc00d4001800e3a2c0008435009e3d3c7aa801f1ea610e46978163284500060128c7900660f5c0008db900423d54055804d0dd21f0400f8f5308a6) (q (ReplayFast.packedGroup 6 0xc1c1d490b70f69040e9c4825b152e0f34131825f116218e46dd815f152e09549c4842d000a5a7c0de864b0bfe040c4f184290416042cb2e85890ac617740988870837b0f7c071820b13c6401480a8dd51aa6496c80784551d6e10e40de426384aa4e240e4425f9316096e12a869d04b6097c2c185890976192c356861b0ca6110411d880484bf399c97a425b84aa4bd46dd80590642096c1d48e39216e504473385830ca60abc3258e510262274212dd2f51cce16220afcdbb00b2428c0af832084ab1a2c331917b152e160cb6b8255116105be43a816e84b3073402c9143147d0956329820b0412278a129c51d140d093e4ed875c847f082434f423b8312062ca134235ad0e2aa41234233aa62194c118c1ab088108be15b8788845b19fc2bc42258abe3f647d8933c8447077c2af8fd90c9a0e641f94221849a094477f421f9a662e0c1278f0684330fdc458406382da030c9e091710e1a1bb414c8062842f16ec4584213a38a228a0ecc1d911610846a38812281ab55a406a41fd81ce0c6407381fd04220c7c4dc421191de17440fe86710cfe52943538ecd0ee64cda0fec26703db016444841038aa6040c4a7895b131a11ec80441e38bc655e42f341e18d72192a0edc73b08910766407950115e1073e30983cc839349e4b0b41c180b600e426041bf84d650a410a41af959e572c5b441ad8d6a242447f85c3172d06ae28f84a913a5069e4e8809b0d7a0a1c327419b8512249a0c3c9472add060634396b682fb21540cd887c814b05f405580a5183d05f6632809f1a3d05de0bb8453255105de76a845b1db905d602288c8826b09bc0da91fe81a704d40ab95b480830e8c0f08e9d0082034a0b9c1d3112105c6968842c82df36bc190416b907e447c41589cf076a1a520b2c83f07be447ca63415f87220e8c091844681a7034c261415da64a0f5c16d4139a252212c3c3883f0eea0cbc403834b053e04e20adc72712ed04d60bf81348247048cb6c415386c21a820a7c0092d5105268c487f4828f24c480141458b52245209ec51f054904e615a9481278a450c8868465024f05c49b9401f803e4312078c6850bea03c2084c6892dd21612078c32f0ae5034684b89910c89032612a87c7107900be0e98551056e088c8e282ff0ff21dac3b2802f0772202c8d594051df6175c2ec8c150146052421d828108be05d48c54079ad664be45bb40679bee0fc46f3405d86f2171c4a9404f8d121a7c3a4930f26da10041ae90b4803f0e64a3b807880131464004868b1d0e007c02793f0803f1464004967911de007c18b80090d1628ca00fc0d1019210d402e8067003e01640048fe90c561464b4691690a6203c4758809b134634c405c88db09c6374c6188dcf07ae32acaee40f180ba22ea068c01f1315032600491690a3259e467d8e870d16013e0c4804e80cf1464ad2805900125a347f489f500ba2b9407d80ff006a12643f4405d936e002200fc00922d21a2cb4684db13460174572911b1fd218ac033809b017234c428c8e8701925a3c1919679263e007c97a805901e24e0c67d866f0b62437c27c81ff04d60344439804b137e04a408489c70872070461d40f180125a3428c931f1fd259e4b4784db22d218ac033809b0192268c345805d1a6202e4572911b003e28cc02c85692982131418b8853048222c42d98d0924a6420c594848f01e2049633083cf264a171444d40f190fe220c43b87f7110903461e7889b111e48f2064c0bd1345019e4a396e2801300244d1404f860a39ea012c025239e263a012c5bb0b7e264a004c519001200940d1815515ea13fc332804f03c60172012c519001256940128a1b2d1a19944a040258012016428c95a528061464012866509f655a4004801f00b2569406482f301fe27d426a805f95da22c2012c00900b21464ad2968d009e5a2cada80ff13ea1c8427380250c61007eb47806680131464004801f1602509c93c8652803f002492188ef0a3201645cb801f030603c4b4580d10cca13ec02f956906760a441799547000103c600f818300b2002430d829513a249e405c87fa81a3060c02c924311de1464b45866509f62bd402f90df24f6124c19d809905e6069409a831f1aaa27aa00fc009003e194a004c0d10012146435f866509f655a409385190d821afc33284fb08d603c41368af502fe31c487f942700b213a409a82f31c5258fc3548531024a3894710845702fa4722092d63f0a6255d40bd846129a1002606885190d7e199457a90ff0d8213ec6139569284e01640048127013a068c05c82f301ea0f5ca0081251b9e36fc6e18c311afe374c6e5845704de05ec37d412591b6039c99240d18012049c28c80d10122024c0d1854501720494b4784db222a0bc445882d90bc103460c1851902721b1414a846b01a20cea09cc1832d16199457a81590349049e05e801f0926060c15f40d1a816069200fc0bd0a321afc3608665051213ec23580f0801314640028009017a007c18b84930d820a2418f95b501e1007e5b8821e8013001428c800909fe13ec0bf86650d7e39ec027968b21be04bc23c96a68013146400488450d825a2c3328af521be4c244778b972ad20164179812701a202e4a1f8291003d034628c80090d82060cb45866515ea049c068813582ae3e3a068c51900121b04b45866515ea437c984812701a2) (ReplayFast.packedGroup 6 0x23bc0908ce30c1e04f435d412193961a3c47782d1035a4862072c1210422039402c868b0cf208740028a4d2c92239210ec12101ca09543458679239601646dd8a648243039410f40eba422048447240e584b20874108800900b21a1ca22868b0cf2237c47284911aa20ad490c91c11072155c2ac858f01d603943b886cc84ab1a1c4778059149e1a1c477821100124dbc3458b9700b2511415a8254843b1a1c5a582650422098c002800900b21a1ca22868b0cf223bc13683df039a03443718623043a20fc40f911f077227642de89cf149909b61088263000a1a1c33c86630d16099c34a882b00b2511441f400d8f820032133cfb115aa04842e48b6681a31a54414882f0ea61b646c489ab01a22932132c2630cc650ca131c2110012016434394450d1619e41318b9726de28fca358b6084c723bc33c91cb0d161a1c6dd81ae84bf1d9c3e284ad28e6273a108c2590422016434394451af1096e7ec88ee84b31a1c4754255a5f62e7210fc68713d908463438afa84170bec59141eb8f9215da0eac9a9138a12c448e41b789ca131caf8901081ab035473941959a66087c6918d3c83170f543e6404d806601320c4c0592dfd04c6235804e82075b3c97340dfa28a1afa027c059114210ca025d3070135007e29f959c800f0164002941f000e02ec12f801f0205001e0258005000e4ffc8714007809e012c0c8818f031624ac002892d003e289c29282ef001e005c24f951101fe001c925944c809f025c0278f95009501ee472806d832a3d9a025c65301be0a9c495941f0d1e00142b88639009e07ec025806d07ae007c09881891bb2160c2c48401080e192c0db932b1386082c03d81d513b64d0c08881eb20e640cc65f8f6f1c1e3454799420b80da096ca1341eb8b9e1ffc3dd81eb18c2205465c41eb8b9e200c3748d852c2a1ce469341898ca6507c036801f02620f5c02580df0d1e15c431c820904161a7c3318581080232448028d851a9501b602c941f031207ac03688532a120c820f5c65304c6082434f86630b0206240f5892b0422194c13180df0312097c002825904aa137a131c65301be062402c80051bb2137c8328f0d04a906de4239079197a36146b841898ca60abc00280df09be0ba402d825f009e06dc13a404b8ca6013c06f82af000a012c0c49343092a01ea0c4c65301be012c027941f000a082434f92f50cca198c2c082630312007c17781a92686261c27d88251271062632980df0096082434f8665055e00140c484fd02b250820c4c65301be082434f8663000a06243a884de84c7060ca7c41898ca6082497a820b283e1a3c00285710c7204c40c4833d082a09b20c4c65301be012c00281f281bf27ec79b404b8096194c12d825f29f2062419e82a727c20edc157892b04c60ba454b90a12312006c02d88b101be12ec2d942638096096c131425fa83e001412f932084b7013ca0f8005125a007c8ca8103125a194c4ed94f9067a0624513807b00b2194c104869f24960c6407f407b9bb224e2025c92b0ca60abca0f80050c72099410493b5041e376479b85890cd2158413f90c509b20e8403d82ef0c96006c27d942707ae1a3c2b8804b27f6099a025c3d7284e1a3c2b880cf00960c64133404ba84e0a04a4f94270d1e096c143804b1b0a30f2143c05905070cbc44f4281a93e21846fd8eed029635f213fc65304ca08242c48f37041e509c1db800509be0e8c177827b855a09d613a88b084f33db44724275a93e211a136c3b704e90996136826484eb0224413825a84db1a7c3318583039a509c02c80050ea20bbc1568891293e44d447642658d3e198c329807d0cca509c49582a7009e07ec1578059283e001413283d7003e01ec17784fb04da0c6407f8a9121fe154c430426d8ca61a7c33185830416509c34780050ae218e4133c415293e096a132c6a504c7001426f425f8176137a12dcd5f194a36148254259a83e0cf4177953a84ab2a5c15693f105de56fc8ee94c4806700cc2c985911ed50846a608894837b39e472785371ced049e0c590e281c7038c522867d25ce1334300964b1441038e33880e3107e20ac17240ada9024f14232832f056a1e343b786db06920d2c4e7910d015a049a0cacf61032905be27a816682bf0d34163855a8207233c6dd88e700b2224430e8dbb2712530c990815f09be25d4081415f856a19d499084c50d0e057c0e685890b060dbc2a68b1505a621ec431822f0632228a0afc059111e3c9c4484061927e197c7a3403d9b7623bc5cb803d02be0dbc2c481cd01760164a228dbb11de3c9c527403d81760164a228dbb11de00145a08259147e277c5b78583056a155497d88210cd2198c117936f0e4a2a7418c8211007a14044b4806129c5057e05d8059288a36ec47781bd056a05bc58a8979063227ac0af8b9c837b01646dd88ef149d05be15a8b151b7623bc331858312f2073418c89cf0eca46ac4f586931739057e2aa822f1549042e0c583128207289c281809a8177194c12a8a9701763ef41ce88932dee521205dc10b02060014325861504b622c427288af0176299a085c255152e042c07b80f31ca2160c77085808217098c0af81310216059a098c75b016e4aac2c4410b800a36ec0af825b27122a5c216810306322164a50410380b236ec0af8a9704aa4e24216810309321404771816f0642))) (q (ReplayFast.packedGroup 6 0x4ec06681d500ce083c09242118d0e1afc3e690390a8d075602c80ff10e652bc43f8ccf17ae07520fec46f12e5079618c85f082bb3c941288d64829f0024343823b029e0c6409d407180e24c82065cc4f09d632b2038c0710196083497a40cda64a057444d88990b8a202473690628197136c065911522d20332065c07104d201c4004868709ae252426d88b1019616cc022c3ab008a24c43a640cb83ca01c603882a900e2032c28e8547063e56d2065c19b0d0e026c0e489d2804b0094458407180121a1c038826b0196082c2a28add09ae07f4b4d8317046907f6038868704d6032c10586bf03fa4c4c4e9420b8012147c12940cb80e200245699321041602e42a380cb089e4c84004807115a6082c05c8547019650dc05c85470a0a135c56988b101260924004868700b20c5c18f842903be03fc45287230d0e10a4262809d011e0244835833b1bfe39a44af88df079212b43e19123077a0844229821f068e09cc768864122b1087e7e783e31f9108467e683471d95032e02a84d70196244c58c40cb8196112c20c84210761082e99084d715a6024c038826b0012082c10e821107561b4c66a9682843b1a1c0ef911b06160854858912684232b4c2be411d90d6219c42f811d10b907f604d91a7293901c699084db00e2135c9a5820b075622c40fe85b322d24452105c0090d0e2a040f5821483fb22c49a583ab0b66033618b81de80cf019c96b80cd1875019e0338c3e83c74c9444d815d113217147d241df8d0e01644b94071a6420c5c18f807103be251c0d241df89ae136c9a580090d0e08540f5893b13a616d20ddc4a30cdd06e60b38aff09ea4d7449841af908a147489381912612469c181927a82b7074c0ad4149a63605220ccc33d00f7105403d416583fa238a0a4c8eb11de07f41cb8fd911c5045e4778b9c821b11b4018405d8e82043424e84c080830044009856e806f36740b28041006e066402c805d269629a40d781e503be428469a88ef0abe3f640dc80090a96078c08b956d16fe05220dcc04100ba059492c8a6911de3f649a58d3500b206640d7892303ca0c842a5854716fe49f431794ec822f157c08b404180ba01640cc81af00820ea40dc41af99762a4a020c1af03320164190805d02ca0104477855f04161a3c4c581bb03c659f431789228377157c10881bb21425ac410e81110291087645880971f690846b148ee30376078a105c1990d1e262c02e805911de157cacd81b9116212ec64b820b0ef901060cc805900ba20cc02084c507461b8c908420b879a168c2338e7283330174477868f03323f6449583a9072a1394a8c41998d1e262c0d7805d11de06640b2805903720e541d4820b2afe5464079831904224c249339261217221b2108c55f11620a3c6db847903c611ac004812d05d6491c44489e28417584402e41b984b601720d7c9cb00b90666851805c82cb0f7c02ec8e31162017447181b91181057e15c88c8827b38eca1a40c78cee031a094c5bf1161045e0f1811704724982090c47d1161040e1bd88b0818f031c05640eba782324c9d740e78b2e13ca071c59711c902b689486a7109602b2063c6730d4e1dbc894884b0ee61a042a78d5129024b741978ec9225a201c06386050c064f0a068c67729d604e2064c555045d021e09496e1270901f633990f100b2292c8e6805925ba292a002c8ef027a01f4081800500b2021c6dd80c8810f01f4002813d01ce040c33f80871b76493c07584c916be25844aa829d062e275a043c13d00fa040c00280591b76021c064c0e7148a2d045dd8985176e03a42de9392810f1a3c04380c9124239640d740c9845a021e0738a39141e14f4264948c80fb0f7c0e6924f024201f411e813d01ca157c57486cb03be066203ec68f000a36ec02c855f01ca040c043930908f218946ec807d0b0251c40e6836f062e462433f866f2c4e123cb788225124a1a5c41487c5095a099c06840879bb2073402c81031b760324002868f124a19fc61580872c92038a064c67f027a08dc34780050abe19c41ef81cd0b023ec41b792e72a9e082c06488648207039408188ef0c3e39cc0af873b2209057e3d8861f270251dc98781bb13ba0e840af9304820700140fe8102827b0c6400281fd027a040e33f8102827b0f7c92781cd0243001402c832d1e12247a075c68f01d655ac2de8bba81d71a3c26481af2431021e6158a4c800b001418f8121027a486404388ef069a225c477834d010e00243f88223071603aa09ec67f0242472c47785bd069a2392090c3190009021e0729531010e23ba002c0e7000a238a043c60f0462193a002c08711de016409e80e50abe001400481650cfe293409086bf0a0a0e2c34b882904222d445be825e84230e2c34b88290fb61f141088411088e0dbc9ea8b4884230ef45a4412191de04f40028ae7010e048402c832104220394b44855f10de107434783390606026c2b593091bca1ae42a380b91316226c9be416591de048402c8321042205940d64211ab7a0c0c9c841ad8012237a0b2c8ef027a001402c8671262a06b40b28a18835b124490c86e30b7a252c1b784b1144104f6545808782420b8c477813d243201640028a4d0abe06640e686710dc616f4043836f136228c40648936827b039c4778199039a016433889af126a28bc12b8297053a4ac4526412181ca) (q (ReplayFast.packedGroup 6 0x31520b2d1ad09d63cb41f18f34820310d4003805919ee0dbc6dd88b10d0e4bb411686cf01b207341668249063e09a415980cd020213bc448886b0ff2219a080cc6710623482066cefd11ee1fe444840c9800a36ec93d92ed0d0e453488a88b100e208b4064820f041a4d2c02d8011001e004c1468881167e02cc06640e5820205f2064c00525da1a1c8a691150f9901e66dd8687000e4bb402c911d13ea51fc4ca407180e2001434384732da501c60028dbb00e201e411d852309fd02ee0e1857680f31a1c02c88a102e101c6329800500e21a1c239822d08821a74b5c84de80e3507c03880050d0e11cc02c865325ea08fcb698321040610940398a1080e336ec0028687283e132a002c0051b76045a01ec1d3238a1dac3b2880b23560adc03c4005831201c402c803d1b32507c976821f045a18e4002822303561a1415b822f1e1244a435395b9257e1dcc3c0819d032e0bb484d905f2abe1d7a002c005038a4e7a038c059007a3664a0f8234807b0624a0f92ed043e15542e8805901760394a22803d02ca0874038403d81764bb410f855500b20adc34280c9034e00f2064d2ed043e0164a2280e50191069ea2281af045e129c85e4189a83e0164976821f03aa069c33b82b512ca001405d803d26fe062211ac1d52c0e0592119cea51cfe3a6c76d91fd1da508c677f8d27049a3c2a117d1c102c901f602c876100fa23dc6d28bb8845b00240ae422588f622c2096c12d11bd00160028b90836f00140db4223800a11da10fc005172d08760028a7684230014263420b800a173a0fec005173d078e0028b2283bb001449441d5800a28520dcc0050b9906be00289de835700144f941a7800a26ea0c4c005153905ae00289ea82cb00144da415d800a23aa0a9d50911bd00de24c88de800b001401b81650d2200160b280050cf607b4338816a800b0014476414f859219ba09dcee311bd04964cf866e822b13ec46f4109a7e2237a066c10102fa02fa038c2bd0efd01be37c845b0229019e89486a71e121e1c3c08ab080134c8426d88b100de04942d9806f2642033426d884106d21604038932109b6135c066800900de049408484830a3a210402c947f09da077c45880670e7601d410a821d22625a6418c81e28213066c066851f0a3a026c05b812500de4c842a184db1162135c038868700b216cc2418841002e0da4a3f814f02ce4bd42768203041256cc08481d4824b033428e851f024a066cb2e412582764c8426d92f5041a4d2c0378009019a150c45884d700e20164241873b108235b410384ed0032005c1b4947f2b66053c4bd8167048204944398ccf138d04ee99084db116201bc9a592f5041a040403888788203040409d83ef07b235cc79982511fad04ee10f815d07c635ac1288f2a8203040409d83dd1f9a3ca41288d6882773f8479f82511af504066b78fd304a23cba05fc0bf1daa3b9c1ee8eca817f02fc76883e31d8d02fe1f783d91db101be99084db0012135c03780bf0d0e00fc18c8188817f01bc004932109b6016408084d7221603342a1814f02cd01be99080cd09b6135c00494070a8601c4037813b06c64c041d580bf2bee4bd205fc00711621a1c05f413ba6020eac00388b10d0e0eb401c80bf817e4bd40a982032dd101be99080cd0a86002426d807109ae501cab983ab000e22c4afc8152801301c403780910276069c9ed844b034e04ec03780cd00e20024343805919a65a24190413b8276069e99084db1162111c227873b269616ca09dc6872642033403780910416135c26d851d0a3e002402c8319027600fc99f87af034e55dc1d841a780de024499084d7019a1474343851f034e01c42a19573280e0dbc0cd8009098a237c34380592bf207ac10a8891114607348e2876b0eda202c3e593d511b2235443b8de911ad04ee99080cd0a86016418c806f09ae136c0048687089610641af8627035606bc0dc406fa642135c26d80cd0a86147428f80090d0e016404d813b00de452418c844b08320d7c0d581670372464c27a855f0cdd06ae8dd89f50abe543209dd32100b2135c09d84db019a147c28e809b00e21a1c11981aa83ab03fc45881d50b66019c88d9325113621cc44c82b30b8a381444841ab916206ac0ea9291088d075607f836f280e021c992889b10e62e3444841aba69601540ee844e82774c8406684db1162135c0388009000e04eca0392f5139a054c9a5820d1bb210620a9c05901fe021c44d8f8d10e6223c2df881882774c8406684db116201c4227930f237a120c2d940cd82764c8434388450d7e136c4588059019a16cc23781fd0602446a066c0cd02764bd410685888277033497a93210d0e001c42285eb0d7e136c26b80710012151c0c98e4114361c7409d815303fe4e040f54153a1060c04364413b800e22c402c8319072603fc85a877d010e226c7c688730b7e1e2a066c68704664bd456e88450d0e1afc99084db1162135c038800900b2033467b85470356390438e80d903fe44c40f58b7b010e45a4ad3969d048221cc698812481b3420c10a81531191033634380cd0a8e0c6450d40cda642211426d88b100e21a1c02c80cd237a16cc46e8db70b4e004c03a80d900ed033699084d700b203fc97a88450bd62b7434386bf09b622c4038800911be084446e873b1b6e07f4ad384490032005c03a83390482) (ReplayFast.packedGroup 6 0x30740828c22829f01640638890828300dc25f413782324052098c4e305461a7a097c309017d04ae01b8114824f02bc060405187ae0142091c3d9116104761f188b082370f84458411987ca22c2085c3f51161041e1fc88b082030f9c45840f987de22c2077c3dd116103b624088b081cb171445840e389d214ba066c4e9094503262748140818b13f446f40c189fe237a05fc50111bd02be21188de8157109c46f40a78256237a052c52311bd023609b88de811704bc46f40898942237a043c0031eed02160048186808700a402140838012125203fc00305e101f67c3871480f315c416d4077846201dc69b824b1a8101de11087d880eb299c26040539f82396c2758fc480170de445840038016000a020c0f9116100b6204893d1161002ea0f800b00331a1c0ae400b8ca601fc18c93890ca6072415792ed0032002c9ed80770026062a00cd3890c964bb4016400b80ea262c32980190cd64ed46dd8059045a0acc18c92ed00160dbc02088b12a02014a020c059045a36ec18c800b1c020dbc00c86530cd64ed426282af0c964e24976866d01760acc26c840100822744093852311be4c9c03e807900b2224408e8b150b96235203cc0591122047443c8b151c0a2d0a005c019058e110c32982090cd64ed415792ed0cda02ec159831900821f346dd822d0c964bb431c86b909060f5c26c807913a2049c291807d001602140be400b8f9a55a402c80a50016587c3738801010e020c32d857b0f061862043cf8d0372369a042c05911ea3bf4041817319f9020e02c87610e464bea029c68d1dfa05f40b980cc803336ec00c94112712194c157844100820ce408540199256194c97682af0232014c00c807f841e01d634f815c8033006400887cd1fbe0ecc038c11f0819014e0088dbb063201dc02c8019009f048c22540418d761afc19c89d0805b4da445788b0804755f48bc400d94ce130426f400b98b631041738c5c800b3aac0718e888007507c04380050d0e1a74262805925da001c038804f1b7601d426581eb045a24bc46f8639042a137c24a819b07ae17b430d8131030201e40b4823b00a65bdc4ca802d018248c421a80890286008c072807f001a000c0578c5b03663162001c0030016482424387bb0f721c1c3ff87ab156a089c6458c2f18d6082c0e880ec804718e41168005000e01c446f804f1b7624bc02c92ed0d0e01d434e84c509be07ac10a819b0bda01e430d81810476014cb7b8995005a48c421a8089028605a409883d7092a132c01180ab0081008e041808b0016000c02886df0f3a008c04280a707823b9c2cb8e948047008c4e1808d02ed020e76a8e6f20ce029c275808c80a70014343805924ee55dc205402d800a08b40388687009e4bb40f58059000e36ec03a8215033617b430d8181047605a434e84df00f204c41eb892f092a063426588df0c725bdc4ca84a3005a19bc164801103620ecc21a800d0106010402986e5011639bc6128e328117003404180530dbe4604011808b08b64204b208f70808310d400286870d3a06341168071009e4bb40f58059000e36ec03a8215033617b430d818102d2137c09883d7099618e402084550045010621a83d70c7201047b78ef51ed2525c22991d8808310d41eb86390082114c05f4041a412121c13b87bb1f563bfc8d79496805b0014343869d25da5bdc027822d09be01c40f58059000e36ec03a8215033617b44ca861b030208ec0b4807902620f5c49784950996237c31c80410ade0ecc0d8843501920036072807f001a31846428c7b015e09dc904400d801a33146438c6318fa165c0578af8801b0d5c0778c5b189a31a461680af018a00b4006848681df0d5c077859718ce322c62b8c3f114602bc13b811b005a31da077d5890f4a46648b187bb2c6607d203fcc8918fe330462a8c3b18e6333465c8357018a00b403f40e581ca330422d8cb881cb11542298cb6819318e41168005000e01c446f804f1b7624bc02c92ed0d0e01d434e84c509be07ac10a819b0bda01e430d818104765bdc4ca8041076610d404481430ade06c40b4813107ae12540c684cb0106008c4e18177011a11542298f69017f38c437c82e703c240aa046c76100a61b94397853b033d020e04180ab014e368c7738ed5020e3a52011c023011a0dcc243408d9e7e3c0c77c8f2f04ee2e52011c0230e72481437386e910021f04243889115be082c0e9887881130dbc1eb849527b602246118c1d19fa196c22a80ab23b21ce2044c0590ec225bc6d282d30eb101d64a4807511a60b242b781ba810f001434395f30d3d013e03880050d0e08b402791ef128e44dc73d404f800a1a1c34f92ed000a1a1c8a69115116201c4116804f284e44040438c37011a0222043c00525da1a1c8a68071045a013ca5f823b284e440488a8086811b0c9445140879162507c2d980bf041e08349a580b301c9013e00286870d3a0014343914d000e4bb402c8dbb019238e402796a51fbe55f4020814e809f00140c692ed0d0e453488a927b019230dc71c80bb1b761d54003805919ee22c419184a500e2237c30e93890676013c11d819102020aac10483210d1a211c043814311462244046822b09d6394c70381bd0dee315a046c165005a05c40468e6f07fa3142046c0c509d603bc04690671f4e1c0c114834482e30f8c1f58cc109d6)))) (q (q (ReplayFast.packedGroup 6 0x3b44ac420b811215a2102c46d0cda446a081ca6302062ae20f0c46d07aa49a424d84bc82bb078482d4087810e05720efc1df02b9066e0cd815c800f001c0ae41db84760572042c08502b9075e85a815c810302040ae406b80d605720e2c36d02b9020e041815c833b17b40ae403b8076057203ec07d02b901fe03f815c831f251c0ae417ba22a05720b5d06b02b9059e496815c82af4db40ae414d829a05720a5d11102b904de514815c825f53c40ae410fa9360572086d2d102b9042e71c815c820321140ae40c5a84e0572055d32102b9029e7b9815c813f444c0ae409d89b60572046c69d02b9022e34d815c81131a240ae407989ae0572032cf7d1c7a0b9c820406397f62e8202fc74902b9014601482510e7a46cc39a875f03ae03943a1402180b2470444840098a8e0454004873b2059002682080ef020a408438e8ca08003057400490d5000206a418c8020800300840ae80010012435497a80a70116018a010c15d25ea085a000c15d0002002486a92f5014e0312000c15d1d660144010800921aa4bd43ae852d1fd6063c0008e2480a3057497a89db1fd6025c0888e25004200061a382e71f76081400040178132005400b808d01120b1c4e48f15015604ba010c15d0012435497a8021049e3fac20a831903523acc197956080430574004805f0816435497a80a7024e325402c901300c6054c4fa810f1b9e3894010817b22da0142031c15d001243540d489431d65017e0ae800921aa4bd4053869f0cca1a24ab4811502ba002497a90d50219009e1388c6c8013002480880272002040480a4027804e017c4868c9480bf009c0049011021654047fc402782ba1a8c004c059043a373c01395c500be3fe40048027202a03bc10c9001192a4d2c534806303b601e2031c15d0776161202fc009004e08746e7871d192a00840ae871d192a050c97a81c529220d7402f8d4f1e7a055c0ce405f82ba027c6bb91c70dc209243768065086a0eac72e8007050a086a004c15d004e087402f80090262018c2a384832002027409b934b186e059c637831904210276013805f0262151c241900104163fe2031c027043a05ac6e7405f89be009e0ae821d09ae06b410f80270276017c053934b010a3acc4a184c102ce08ec8fa402782ba06b410f900109ae08746e792f5026e029c9a58039186e1c74b508d4f013a4ffc7598fbb004e052c809810908c243fc0318e24814f06f4053421d82ba087411092f3043d08860ae805928fe4bcc1e8821c843f057439d84d70906445419a9012843b40040ae805925ea405409b80ef14ce3fe425d80ff0632105493d8fea833b06740604217867a084620a8fea841703bc80a40af97ee02ba104d5011dbd0806a64815c81c756d40c280e283fb59b40ae4117a3f61cec1e6801306ce43ec08b811483f72d240688a3483eb15ec61180ef03d734346c941e3a5ea0572062d44b0189062e0c5815c835b4bcc0ae41ab8356240c10b8908835703943bc4121938e089409089f0834f3cac79f81231e65045e39d83cd0196005c0d640cb822e06ac06581e10432069c62a41e1a0aa13ac73540cb805603e406541ab835600ac07c8cb28357332c10c905a822f045c82b804903550776076864283ab022c05f40f5aa0203d20e2c137038a40120e8c317063205f20dec1bd11d9072671a81191c790716015900082ab05540d441c397022e2413e8b84837b142447041bb9cf6037c946871a824f1a940ae40af8e7604aa053c9e12025012e09380af014e012a0dcc0af0895019e33b806681bb0374066413f827e02fa0dbd32b017d06c6260812501e6479c0a295ee81bf1c6c06f89e0826f04dc082811d192904de09b8c98835f02fc9dc80c4835b05fcac641ab9cee423c2759080834f33042758cca833f3b9476e84eb1c9906760ce9008832f022c0604195819e563203cc07906ed06366ea818d1b9254046e5811d1b9d063607c8dce82d70164ae2411799a232d462b40e781ce3b54773810518c9039e0738119023a319a073cc6100563b62019c39d186e024c1068dd92256081c05c809107525a849a583a3072a24aca2895f7270200cc00d826b0cc64acc31880f302ce04b407391110bda065c93d8661137a3e747b285d300da2042073c21f022e363420981e280670e7461b8091041a376404993810c624accafb866307525a849a5945104d6081c019866102d602442f68198806700cc1ce8c37012602441d1839501ce157c6ec943304024984b74828b0bce598c0d640e780660e7461b80b90a960e7461b8033222202e4047809107525a849a584b50976039c10f855d15025ba410082072d0e19bc7fa81950aa60772073c12903f900ce1ce8c3701220ea4b50934b07460164073818d0afe158c2af8033048e09ac190419da02613ac73140e7986e024c8fd84e52be206dc1088207041a41bc7bd96e91bb2039a019c39d186e024c0c6855f225602440c58631075215fc71c90b723f602e404e96a10746157c9a58317048207ec019811d00ee271c0be81210465065e1ce8c37012602440c5950107461a7cafb82070abe18c412e803380662392043d4272936021c04a871a831b38e4a198059072a0ea433791890641062e1ca839d2169062644280e510fd061e610810500ed06066528105206105ce0468bc082e33bf4072955882cb) (q (ReplayFast.packedGroup 6 0x5840154033829204240d780bf030a11a49228c1b034a027c09b94a90cce072a000c0330001015e0ab800080a7081c000404b81160002024c20f0001011e1068000808b07fc0004043a65a00fe00491a903b100ae0d480e30299008e0448c0280231424592400980d6017c0448059001206a4ada822d029604dc2a18117041600441d58931004615942d585b10bd607bc01581b908960d7c066866f05660084141884d113d00ae941803f04c2051a011c05f00121b440d4822d005602240a5813700d60044498871d2b6a150c08b820b0086194c9108023007e4ca2011c0450045010e000808900be00240d4814b00d604dc00883ab2b6a150c08b8203017a16c40d286690ace036c98b4023845a01640118317037d008e120802305060082015c1830685008e692887300410046000808900be00240d481372b6a150c08b820b00b2052c0358761045a1b442c580d30afa081c107820d207202e42d89233287e1594b1c8313082a0042004c31f001100460088013802603e4077902c8027408408e901e80233d946b08f2322a23f1a007c011001e03e40248ca6801f328410c90408013017c0448023026e150c0218009001e05640604011a042326c0159026801f00040048023045a0c6419e80470086068402f88570a86022409b814b00b201ac2c5934b040e083c10690fb089200440078013048a37bc33481150192331c02b905702ba0474025897308a210540298f5f1aae3c64051937280af0cf4081899b1a4a271a004c001004608b418c833d008e010c02f8543011204dc0a5806b0e76082c2be81e72696081c107820d21f616bc2d8801308d619a406b80570206002409180f92065015e116833d0096015c08e80091f463ca47e6824b1379015e19e8661137a409a025c33d00ee26f480f40478002017c0448023026e150c02181a30342052c2b28621027a011c2d5820703f21cec70e85e9032e0f2c06580dd1f51011e2b280590112188409e85ab217249dc45e40438112008c0a5806b026e08b402f83ab0e3a0c640b1945701f9008e023805f2686022426f80230086034c025815523520352025c1c50981010e9a18b17030a02143e6871b03be1cec10281d48047017c023807d09be015c9a190bf096a008c0c2871b02b202fa011c05f2686011c03e84df096a015c85f80730286022408a804b0002017c9a18f870e3a34a4035957d217e3f7c93280890b160874319922123ce16bc99480230406007401f81bd0862010c0809093209633447f1907902f202a2021c0811ae23f54021907a810304740828cca80e7017c023934300060c64922807300be137c9a180590112034c4b9857d01720714006407d808e017c9a1807d0006491404080d3089d020602f934300fa000c9228319008e137c02b8059011255dc25a816327a501f602f8319008e137c02b93431f0e0164035808900fa0214041818f063e132c0ce81df016a02f40dd85eb04161f3406c80372aae0dbc2cf85a5224a02fc2088081030e1982040c88310fe0624404407d808e017c18c84df00ae4d0c7c380890c66491403e80d3010200dc0d840d381a64d2c06ac0d50af9020602c84491142035a03ec05f2686011c18c80738e3a34a407e4057808e4d0c7c38cd90aca0c7c18c81e90002016404489730b5611d410380fc8097063c03e80c4808f0c7c02f811f26863e1c03584c503260204097924500ae03d4023804b00b21d8409340578002017c93280890ca6058c039844b1c220564101844f07fe1cdc2d840478002017c02c811f06324d0c922814f00d61d847c384c50112064c868863301ea4bbc0a98057244216b4200840503fe07dc0a2801b091e011c0708f4703f5015e02c86a70ede4ca41cd80570816168410a81cd0281054e0de8152825f017c18c805900d6047c3b084c50112064c097414f8002016404485672aee0f1c5064127837a4bba040c05900d6017c08f8761098a02240c98319024e0204097c18f1cf6141497788e0824f0164035805f023e1d840c98653052e30a2040c059023e1d84262858b010203d602c8126810303d48a0406b8002017c035812f010101ae044814f029601ac6c781d6829f000402f8081a68602020a0c213112104f6044856505bd04a60a081550211049e52288f901a223f2080c1c91891037e314846d0201031611680df018903fe0b281ea81ab1cec69480c18196030204ed04b00563292000c1ad11ca078c47680ff000e01640008a4d013a17ac2fd8b9b027a035204ec2b5065e36d467089d510990006093800101fe078c003809d170a17d4094832f1fe2087c80e412781fe001c47481270cee53aa093c05901fe049c08f8681000e293451a85f5065e0b7207fc0ff029e238a0c6c18d01da23820c6c00311d104e604884b2826312cc0dd81b8800303b400040ff83c623b207ac76101ea233409c889081eb29345d0876101590276098812700f2016407a95c500b2049c03c80f501fe02740c640f5844603d411040f193ca2e4c0788b8e8447088c1108127013a04c4486822d186e0004a828fe7023a3fc2111c22d06321052110c319044104c60938079013a04c2110c001045a0cf4093809d082a3f9407c8ff081eb049c03c809d026203d20fdc1fb1699087e4ed92c8843b541439f421b812e563210bce7b012e01fa108c541044a) (ReplayFast.packedGroup 6 0x23408f934b0216113a007c665011a12dc8fa810b006e052c004849b2cc6250c035400b8cca023408f934b096e47d4b21810b00ba19a402385850092002402c814b0132014c1a194e7089e194c47881f5004a0062004c665011a12dc08f814b021619a400190d7001600249a5804700a601242c285b1003647d40079643012604340fa805b004a007422382111c7a3b9c7be90731af63f846fb9081018605b405088f503e2009a00dc6690cca002c00480530b62042c046811f008e16149a590d7000612dc0a580010632076c19c81f5004a113c00cc21100c9003e33486650016014c2d88047029600dc00080c50e360cdc03f809b058a0154850400b8cca023408f866d02f6037c88d40098cca023408f810b0af90006007801900b2002c004816712e600049ac8045031635b2000c00f045a006c0d4801900b2002c004816712e6000c01680e7008e37640008030805b003c116894300370c7c0f6800d9146019c43c400980b20024448400b8132025c19d810e801300cc016800f00b20064abb802f00720ebc00580090b1619dc001822d21ae02ac9a580472d4230dc0258053096a12ec047927b2d0215a400687550376006c488812d008205c413581891a2233d41738d24805f003c00c802d0016012cad58009000608b407388a311c201b403b86bd0bd600bc03d95591206243c18f803d110901ee0768816805f039c001822d02e20c7c0c48021005e0394b01890080ef003ca6f819d06761ae40ed810880db003c005802d009656ac00180090066006411688e11146039c1b78677037602540ce85eb004201b40b8831f031200bc0768646805f240c017890e80db077448184af121d00ce005802d00661f34025c00f01be077a019c00b001e0164004858b005a19dc116801900924d2c02380532b660034a7381250eaa00cc020c26b0cc205f46908e971d5645447424033801e0064005805900a656cc01694e70eaa0034092804726960124004858b000608b4020817101f23a5468f8ea91d0600cc74f4041801e006402c802d0016014c00695b3008e4d2c02480090b16000c11681250eaa05c47478e991cfa3a8c68c8033a32e09bc0da8050801b19aca9e8dee801700b4007800300b200640bd80ab001600340198041006215f418f808500924d2c023804b096e03cc07b96930592071c0d58003045a417433081208097003c00c84c102de0792020c00f000608b4019816b00b20064abb810b075e02ec841819b063e0ac493d81ab04ba0192019c00f000608b400c8033063e042c1d28041119202ec10a819b05623ecc05b8130801b003c016817b045a003401980410352010e4a180e68083003c001822d00324d2c61b8091011e04c2019c00f02f6090c2be400d801e02ac016817b045a016400c8033097612dc65d89ef006215f4adb800d006a02440479495033a06ec2ed80be8067003c0168059003200cc01b813b017655dcabe83af1fbe04fc84182c9033619bc995819c806700b4007822d0352002c0bd80190376023c0ed8033186e347407f88608067000c11681a90afa4d2c2bd8211004a4172005c00f005a05ec001822d00320dbc2be80852696113c00581bb011e076c0598a6703ea084401289431dcd002e00780ab06de00b40bd857d2696113c1168059003200dc09d800d006a0244047819d1cf6002c9f781b72b35002e1b7800f003208b4055802d02f615f401b800d01224d2c227804700920c7cacb800b10fe198407780768017002c4e381d30cc203e46954031801e05ec2be80ab000608b400c8217006200dc0528139001900c60078019042e08b40dd8191010d00b6100800e803f250c0204013806e1cec095846d0e7600c2007c33d005a14c40078009082a4d0c922803307a623b400f80130a1204240bf956f01f9007e00486830a624d0c1e98193025214244728fb92062046c00f4013813e40c4825871d01de4092007c00f002614140b3841511da1a0c358884b294a238a009c00f023e00b419e84151d81003e021802d0a62003c4f093ff006e004c61b800c8027010c025800f01fa016493b8840801f010c025833d00da19a433684b5096e50f424d8415001e4d2c0298def19e2004c6b08e571d8a38bc0758dde80db01b403d84150b16010c025802d067a022c024934b008e014c04185af0026014c61b80910126194c23a408b8116039a03dc043009601640168531067a1cec09589730126105403d8c37013a06f481f409d8a6206f404e407b801a003a036c04300960164036927707a101b6021802d067a01b4260807b01ce1054045c08b0a6e027e0c0904a811740b48208105194101ee025833d009230dc02980910126194c23a807a81073f1c0418f2280db012c0168531067a12ec3e68049001a011c9a580530122024c3298475082a01b40098fc7034e020e7b28d6118224542021c08d0cca022425f820903b201240298a670122024c3298635033100b6021802d11c1010e04088e08067047c0158043097900b603c80090a8a07840fe802d006600fa040c0790a9501f645388f526163bf2039c0cf111900160028ea480d727847768d3b0021017e330817c805700ac25f80438cca0232008c011163d00ce01584bf0cca04da015c38d001200ac1ea8c8d029a4d0a015c38d09720e7c021804700a6021405c96770066))) (q (ReplayFast.packedGroup 6 0x25c0e78009001e0014044814b014e0062004c001011e004400280a700120702000c0050112029c0048011003a130400b8c3701224d2c024801f1b62000418b817519ba016400783910026002c5e09189002a19bc2b282410036008c01280211cfe047474140258046004c002801d1b62002400884c10112000418b8175014e005c9a5804900b2003c1c88cdd178200548c4866f0aca30dc04882410036007c0058ea9023a3a92010c013000a00746d88009002213040448001062e05d405380172696012402c800f072233745e08015231219bc2b28c370122090400d843500160bd401086ef0e96389c09a8d128043007c0098005003a36c4004801109820224000831702ea029c00b934b00920164007839119ba2f0400a91890cde159461b80910482006c0058021022224440b980d702ee014c2c591992366578c749402380020024008801d19ba001404480a700b2003c1c884c123122f0400a8017002636c418b8175269601243378565186e0244120801b00a6162c0058e851d5634845fe91511d2d005e00f8009002200742608005011236c4000831702ea004c007814b014e002c0738efd002e05c40be81d31e7e3ccc08c8c768043007c0048011003a130400280891b62000418b817519ba029c02c800f0722004c005809901264d048468bc1186e4f6c00a80e70482006a00fc009002200742608005011236c4000831719ba02340538059001e0e4400991fb012642348c48c372a8a036200ec011000a029c04480090002130400f835d003a5ba41d491892a8900760028089011a029c00480110982007c8fd800f01be0d7405794070e76004c0a5800b00020bd4252957d075e563400e8023033e00840b88133037a39e2011c0050112052c053825c803f000418b801f00120014044805702bd007e00480110982007c0c58004803f002400884c10026003c00280890296029c00580012afa007c0738efd002e05c40e8825d03a63cfa00fc0050112002401c93ed000a014c919401b801e0014044814b014e05c402f4013800a0224009801b014e002400884c10076000c00780590296194c32580490c2e073c29690bf04f5006e00280a70076003c02c80010722013a009c011001e002400083170982481c9ed4011801e0014044808d00b212ec0089495006a1f340088005014e01640078cbb0e760f34420812b012e0652008c005014e0164044808d001e27bc65d84bb01c2052c004930f0022073c00d804914ce4d2c02995b70ca6024422780232b6615340d78013001e0014044814b014e000477e81d1002e05c44cb401b800a02240a5800f011a12ec00580a700b200440e7801e802f003c002808900b2052c0a84011800a029c0498a670021004e0128016802300140538059001e02240468cbb0976052c3e6873b01be21040658012800b002c040801b0092003c4a1801b000a011c9a5801107a6002c01580291d063aa476a8d1f00a6009a014c01b000a011c9a5801107a6002c00082f5023a346c73f8ea52c5e00a4128864100a63a445d58271036604d48c791471fb63a6c21a8ed32c763b6a015c01b000a011c9a5801107a6002c7738ed91d563a146908bfd02463b4461b805301223a5c32982bb1dde063431a4025808e4d2c00580251d063aa476a8d1f004f3a5413881b300a25902012c0472696002c08380f9023a346c7638ed71cfe3a940148251097619040298c231b0e09c47484017808e4d2c0058ee71db23aac7428d211c9e046c091845501623bac76884bb186e014c0f5808f2ada3a5c91b871b04e21bb470691e88023001400d8009012630dc03a400591ca047c055801b001212fc02484bd1c860044000800f004a0164a4a865301f6005c4f0831700a60384b1e836f02ce002c016807d261611ac77e8005033e190407840258022047c00484bf0036011c02480e1097a0dbc0b3800f001600040128027005e0c5c015807d005900be18a8000805b22445c7815b13d100ae00780090036011c0088025004e01240b3800b11ea229c4fe88910cba2e3a013c009023e12f41c684bf1c8602ac00086350c5a4a3c14982c513920c5403940258092194a008c01b0092194c004811f097a02ac4ed824f0036014cb1e92c904f2047c05589db25920524007824f001212fc721801b097a0164a4a810900a658f40b388e500220134031847f0385006e01280010632006c02c88f0804b00940048001023e12f425f838d26d2103404b965706320654325811f015602344ed8667001212f40008317062642344ce9254804b0094095956900e200940959569003500960078025023e1aba012c4830031006e00780198086002e00083190012002c25e84bf005600fa005c079035100260008665029607cc007800b006e19940a5800913c2023408f849d021619b43e6873b2236086c060400f86320002005c0010632003c332808d023e002c02994e7012a025c00480490ca618d401b814b13c219b488d849b0032598c03781690cd2042c02385852696009410881a700d63df47f0804d1301003e00580970cca023408f810b001200dc0a5866d22364d2c25b8059091e22440fa8677022606f4963400b8cca023408f800b00a6539a005c0490ca61994046811f269612dc8fa800b0032590c0858059039e07d433480470b0a009400740198cca) (q (ReplayFast.packedGroup 2 0x16471800700030014476800b0002001448b800900b2223c4488069065e243c8aa80ac8017016406888908013001447680591122034400280591122245c0638902800b02ac262805911220014004806101d22182002c1430009002600088ce800b01644488861063e0c640064001800a029c02c800f0002) (ReplayFast.packedGroup 0 0x2c80050002224400180c711d9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39307 : (runProg 6 (evenMask 217) (s39307,get4 s39307 0) p39307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h94 h96 h104 h107 h110 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u3 := (R (R (R (R Z4013 u12 12) u43 43) u76 76) u107 107)
  have u67 := (R (R (R (R Z4014 u12 12) u43 43) u76 76) u107 107)
  have u5 := (R (R (R (R Z4015 u12 12) u43 43) u76 76) u107 107)
  have u69 := (R (R (R (R Z4016 u12 12) u43 43) u76 76) u107 107)
  have u27 := (R (R (R (R (R Z4804 u12 12) u43 43) u76 76) u91 91) u107 107)
  have u32 := (R (R (R (R (R Z4829 u12 12) u43 43) u76 76) u96 96) u107 107)
  have good : Claims4 f s39307 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R (R Z7749 u28 28) u104 104),(R u1 Z5 1)⟩,⟨(R u84 Z999 84),Z5306,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1846,(R Z6409 u28 28),Z1846,Z1846⟩,⟨Z2840,Z7179,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4779 u12 12) u76 76),(R (R Z7835 u104 104) u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z5522,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,(R Z6816 u116 116),Z2047,Z2047⟩,⟨(R u57 Z3029 57),Z7405,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4890 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u94 Z1474 94),Z5700,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6922 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3390,Z7506,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),Z5032,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,(R (R Z5796 u43 43) u107 107),Z1732,Z1732⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7047,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3596,(R Z7630 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3839,(R Z7771 u104 104),(R u1 Z37 1)⟩,⟨Z1030,Z5358,Z1030,Z1030⟩,⟨Z1903,Z6717,Z1903,Z1903⟩,⟨Z2863,(R Z7248 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4814 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u20 20),(R (R Z5553 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),(R Z6851 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7435,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4928 u43 43) u107 107),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5722 u43 43) u107 107),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2441,(R Z6944 u116 116),Z2441,Z2441⟩,⟨Z3451,Z7536,Z3451,Z3451⟩⟩,⟨⟨Z788,Z5052,Z788,Z788⟩,⟨Z1754,(R (R Z5815 u43 43) u107 107),Z1754,Z1754⟩,⟨Z2655,Z7076,Z2655,Z2655⟩,⟨Z3645,Z7661,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R (R Z7789 u104 104) u116 116),(R u65 Z69 65)⟩,⟨(R Z1072 u69 69),Z5381,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6749,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2897,Z7294,Z2897,Z2897⟩⟩,⟨⟨Z387,(R (R (R (R Z4850 u12 12) u43 43) u76 76) u107 107),Z387,Z387⟩,⟨(R u121 Z1270 121),Z5582,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6869 u104 104),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7457,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4970 u43 43) u107 107),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1603 u96 96),(R (R Z5754 u43 43) u107 107),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6985,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3503,(R Z7562 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),Z5255,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u3 3),Z5845,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2674,Z7112,Z2674,Z2674⟩,⟨Z3696,Z7699,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z267,(R (R (R (R Z4742 u12 12) u43 43) u76 76) u107 107),(R Z7813 u116 116),Z267⟩,⟨(R u94 Z1110 94),Z5401,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1995 7),Z6786,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7356 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z440,(R (R (R (R Z4869 u12 12) u43 43) u76 76) u107 107),Z440,Z440⟩,⟨(R u94 Z1331 94),(R (R Z5673 u43 43) u107 107),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6891 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3352,(R Z7477 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z690 94),Z5015,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u65 Z1694 65),Z5777,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R Z7007 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z7598,Z3550,Z3550⟩⟩,⟨⟨Z897,Z5276,Z897,Z897⟩,⟨Z1823,Z5862,Z1823,Z1823⟩,⟨(R (R Z2766 u118 118) u125 125),Z7144,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3753,(R (R Z7725 u104 104) u116 116),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R (R Z7754 u28 28) u104 104),(R u1 Z16 1)⟩,⟨(R u84 Z1007 84),Z5311,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6509,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2849,Z7193,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4783 u12 12) u76 76),Z7839,(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z5530,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2054,(R Z6824 u104 104),Z2054,Z2054⟩,⟨(R u121 Z3046 121),Z7412,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R (R Z4895 u12 12) u76 76),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨(R u94 Z1481 94),Z5704,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2404,Z6926,Z2404,Z2404⟩,⟨Z3420,Z7513,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z745 71),Z5038,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1738,(R (R Z5801 u43 43) u107 107),Z1738,Z1738⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7059,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3616,Z7636,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z7775,(R u1 Z41 1)⟩,⟨Z1038,Z5363,Z1038,Z1038⟩,⟨Z1914,Z6732,Z1914,Z1914⟩,⟨Z2868,(R Z7254 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4824 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),Z5564,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2145,Z6855,Z2145,Z2145⟩,⟨Z3211,(R Z7439 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z626,Z4935,Z626,Z626⟩,⟨(R u32 Z1556 32),Z5736,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2450 u107 107),Z6953,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3469,(R Z7541 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5197,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1758,Z5826,Z1758,Z1758⟩,⟨Z2659,Z7083,Z2659,Z2659⟩,⟨Z3661,(R Z7668 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z7793,Z141⟩,⟨Z1076,(R (R Z5385 u43 43) u107 107),Z1076,Z1076⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6762 u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7300,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4856 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u91 91),Z5586,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2254,(R Z6874 u104 104),Z2254,Z2254⟩,⟨Z3321,Z7462,Z3321,Z3321⟩⟩,⟨⟨Z657,Z4995,Z657,Z657⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z5758 u43 43) u107 107),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6993 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3519,(R Z7578 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),Z5261,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z5850,Z1797,Z1797⟩,⟨Z2683,(R Z7129 u28 28),Z2683,Z2683⟩,⟨Z3712,Z7705,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4746 u12 12) u76 76),Z7820,(R Z271 u5 5)⟩,⟨(R u94 Z1119 94),Z5405,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2018 71),Z6793,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7367,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R (R (R (R Z4873 u12 12) u43 43) u76 76) u107 107),Z459,Z459⟩,⟨(R u27 Z1359 27),(R (R Z5678 u43 43) u107 107),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,⟨Z3359,(R Z7482 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z705,Z5019,Z705,Z705⟩,⟨(R u65 Z1701 65),Z5781,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z7011 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,Z7612,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5282 u43 43) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1827,Z5867,Z1827,Z1827⟩,⟨(R Z2771 u125 125),(R Z7153 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3759,(R Z7735 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R (R Z7759 u28 28) u104 104),(R u65 Z22 65)⟩,⟨(R u84 Z1017 84),Z5335,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,(R Z6593 u116 116),Z1871,Z1871⟩,⟨Z2854,Z7203,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4790 u12 12) u43 43) u76 76) u107 107),(R (R Z7848 u104 104) u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5537,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z6841 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3079,Z7416,Z3079,Z3079⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R Z4899 u12 12) u76 76),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1490,(R (R Z5708 u43 43) u107 107),Z1490,Z1490⟩,⟨(R Z2423 u43 43),Z6933,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,Z7519,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),Z5043,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,(R (R Z5805 u43 43) u107 107),Z1743,Z1743⟩,⟨Z2619,(R Z7063 u104 104),Z2619,Z2619⟩,⟨Z3627,(R Z7646 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,Z7779,(R u1 Z45 1)⟩,⟨(R Z1049 u5 5),Z5368,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R Z1922 u69 69),(R Z6738 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2874,Z7272,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4840 u12 12) u43 43) u76 76) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1232 u96 96),Z5570,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2161 u46 46),Z6859,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7447 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z637,(R (R Z4943 u43 43) u107 107),Z637,Z637⟩,⟨(R u32 Z1563 32),Z5741,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2454,Z6965,Z2454,Z2454⟩,⟨Z3475,Z7549,Z3475,Z3475⟩⟩,⟨⟨Z811,Z5203,Z811,Z811⟩,⟨Z1762,Z5833,Z1762,Z1762⟩,⟨(R Z2663 u116 116),Z7088,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3670,(R Z7676 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z3885,Z7799,(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1088,(R (R Z5389 u43 43) u107 107),Z1088,Z1088⟩,⟨Z1977,Z6772,Z1977,Z1977⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7314,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4861 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5661,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6881 u116 116),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3326,(R Z7466 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5005,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,Z5765,Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z6997 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,(R Z7590 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z873,Z5266,Z873,Z873⟩,⟨(R (R Z1815 u67 67) u107 107),Z5854,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2719,(R Z7133 u28 28),Z2719,Z2719⟩,⟨Z3726,Z7712,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4750 u12 12) u76 76),(R Z7824 u104 104),Z289⟩,⟨(R u7 Z1135 7),Z5409,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z6800,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7383 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4880 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1435 84),Z5691,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6899 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3376,(R Z7491 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5023 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1717,Z5785,Z1717,Z1717⟩,⟨Z2560,Z7019,Z2560,Z2560⟩,⟨Z3572,(R Z7618 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u27 Z932 27),Z5295,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1831,Z5872,Z1831,Z1831⟩,⟨Z2828,(R Z7161 u116 116),Z2828,Z2828⟩,⟨Z3776,(R (R Z7739 u28 28) u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3827,(R (R Z7764 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5353,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1898,(R (R Z6681 u104 104) u116 116),Z1898,Z1898⟩,⟨Z2858,Z7221,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4795 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u32 Z1184 32),Z5545,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2115 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7426,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z611,(R (R Z4903 u12 12) u76 76),Z611,Z611⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5714,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2430,Z6938,Z2430,Z2430⟩,⟨Z3445,Z7531,Z3445,Z3445⟩⟩,⟨⟨(R u32 Z772 32),Z5047,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1750,(R (R Z5810 u43 43) u107 107),Z1750,Z1750⟩,⟨Z2630,(R Z7072 u28 28),Z2630,Z2630⟩,⟨Z3637,(R Z7655 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,Z7784,(R u65 Z65 65)⟩,⟨Z1062,Z5376,Z1062,Z1062⟩,⟨Z1928,Z6742,Z1928,Z1928⟩,⟨Z2878,Z7280,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4846 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),Z5576,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,(R Z6864 u104 104),Z2171,Z2171⟩,⟨Z3257,Z7453,Z3257,Z3257⟩⟩,⟨⟨(R Z646 u69 69),Z4948,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1595,Z5746,Z1595,Z1595⟩,⟨Z2472,Z6976,Z2472,Z2472⟩,⟨Z3495,Z7554,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5226 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,Z5839,Z1768,Z1768⟩,⟨Z2668,(R Z7097 u28 28),Z2668,Z2668⟩,⟨Z3690,(R Z7691 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4737 u12 12) u76 76),(R Z7808 u104 104),(R u84 Z186 84)⟩,⟨Z1103,Z5396,Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z6779,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z7337,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4865 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u94 Z1319 94),Z5669,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2282,Z6887,Z2282,Z2282⟩,⟨Z3335,(R Z7472 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u94 Z681 94),Z5009,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u1 Z1674 1),Z5773,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2522 57),Z7003,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3534,(R Z7594 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z888 u20 20),Z5272,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1819,Z5858,Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),Z7139,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3733,(R Z7718 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R (R (R Z4775 u12 12) u43 43) u76 76) u107 107),(R Z7830 u116 116),(R Z295 u69 69)⟩,⟨(R u7 Z1143 7),Z5414,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,(R Z6808 u28 28),Z2038,Z2038⟩,⟨Z3018,(R Z7395 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z486,(R (R Z4886 u12 12) u76 76),Z486,Z486⟩,⟨Z1464,Z5695,Z1464,Z1464⟩,⟨Z2339,Z6906,Z2339,Z2339⟩,⟨Z3384,(R Z7496 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5027 u43 43) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R (R Z5790 u43 43) u107 107),Z1724,Z1724⟩,⟨(R Z2582 u54 54),Z7026,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3589,Z7622,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z950 84),Z5301,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1835,Z6313,Z1835,Z1835⟩,⟨Z2834,(R Z7168 u116 116),Z2834,Z2834⟩,⟨Z3783,(R (R Z7743 u28 28) u104 104),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,(R Z7750 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z1001 84),Z5308,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1848,Z6425,Z1848,Z1848⟩,⟨Z2842,Z7182,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4780 u12 12) u76 76),(R Z7836 u104 104),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R (R Z5523 u43 43) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2051,Z6818,Z2051,Z2051⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7406 u104 104),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z491,(R (R Z4891 u12 12) u76 76),Z491,Z491⟩,⟨(R u94 Z1475 94),Z5701,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2347 u125 125),Z6923,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3412,(R Z7507 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z739 71),Z5034,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,(R (R Z5797 u43 43) u107 107),Z1734,Z1734⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7054,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3613,Z7631,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3841,Z7772,(R u1 Z38 1)⟩,⟨Z1032,Z5360,Z1032,Z1032⟩,⟨Z1905,Z6719,Z1905,Z1905⟩,⟨Z2864,(R Z7251 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4817 u12 12) u43 43) u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1209 84),(R (R Z5556 u43 43) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2131 u107 107),Z6852,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7436,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z623 u5 5),Z4931,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1553,(R (R Z5723 u43 43) u107 107),Z1553,Z1553⟩,⟨Z2443,(R Z6949 u28 28),Z2443,Z2443⟩,⟨Z3455,(R Z7537 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z799,Z5053,Z799,Z799⟩,⟨Z1755,(R (R Z5816 u43 43) u107 107),Z1755,Z1755⟩,⟨Z2656,(R Z7077 u104 104),Z2656,Z2656⟩,⟨Z3647,(R Z7662 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R Z7790 u104 104),(R u65 Z70 65)⟩,⟨(R Z1073 u69 69),(R (R Z5382 u43 43) u107 107),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6757,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7297 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4852 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z5583,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6871,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3317,Z7458,Z3317,Z3317⟩⟩,⟨⟨Z652,Z4974,Z652,Z652⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5755 u43 43) u107 107),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2487,Z6986,Z2487,Z2487⟩,⟨Z3505,(R Z7564 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),Z5256,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1790 u3 3) u43 43),Z5846,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2677,(R Z7118 u28 28),Z2677,Z2677⟩,⟨Z3707,Z7701,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4743 u12 12) u76 76),(R Z7815 u116 116),(R Z268 u5 5)⟩,⟨(R u94 Z1113 94),Z5402,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1996 7),Z6787,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R (R Z7357 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z446,(R (R (R (R Z4870 u12 12) u43 43) u76 76) u107 107),Z446,Z446⟩,⟨(R Z1338 u122 122),(R (R Z5674 u43 43) u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6892,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3353,Z7478,Z3353,Z3353⟩⟩,⟨⟨(R u94 Z692 94),Z5016,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1695 65),Z5778,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z7008,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3551,Z7599,Z3551,Z3551⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5278 u43 43) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1824,Z5863,Z1824,Z1824⟩,⟨(R (R Z2767 u118 118) u125 125),Z7146,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3754,(R Z7730 u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R Z7755 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z1008 84),Z5312,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6545 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2850,Z7196,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4787 u12 12) u76 76),(R Z7842 u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5531,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,(R Z6827 u116 116),Z2055,Z2055⟩,⟨(R u121 Z3055 121),(R Z7413 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R (R Z4896 u12 12) u76 76),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1484,Z5705,Z1484,Z1484⟩,⟨Z2405,(R Z6927 u104 104),Z2405,Z2405⟩,⟨Z3422,Z7515,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),Z5039,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,(R (R Z5802 u43 43) u107 107),Z1739,Z1739⟩,⟨Z2613,Z7060,Z2613,Z2613⟩,⟨Z3617,Z7637,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,Z7776,(R u1 Z42 1)⟩,⟨(R Z1044 u5 5),(R (R Z5364 u43 43) u107 107),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z1919 u69 69),Z6733,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2869,Z7259,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4825 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),Z5566,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2151,Z6856,Z2151,Z2151⟩,⟨Z3231,(R Z7442 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z629,Z4940,Z629,Z629⟩,⟨(R u32 Z1557 32),Z5738,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2451,(R Z6954 u104 104),Z2451,Z2451⟩,⟨Z3470,(R Z7544 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z808 u96 96),Z5198,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1759,Z5827,Z1759,Z1759⟩,⟨(R Z2660 u116 116),Z7084,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3663,(R Z7671 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z3882,(R Z7794 u116 116),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z1077,(R (R Z5386 u43 43) u107 107),Z1077,Z1077⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6764,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z7301,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4857 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,(R (R Z5654 u43 43) u107 107),Z1288,Z1288⟩,⟨Z2256,(R Z6875 u104 104),Z2256,Z2256⟩,⟨Z3322,(R Z7463 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z663,Z4997,Z663,Z663⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R Z5759 u43 43) u107 107),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6994 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3521,Z7582,Z3521,Z3521⟩⟩,⟨⟨Z859,Z5262,Z859,Z859⟩,⟨Z1803,Z5851,Z1803,Z1803⟩,⟨(R Z2689 u20 20),(R Z7130 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3713,Z7706,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z4747 u12 12) u76 76),(R Z7821 u116 116),(R Z272 u5 5)⟩,⟨(R Z1125 u118 118),Z5406,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2019 71),Z6794,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z7372 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z460,(R (R (R (R Z4874 u12 12) u43 43) u76 76) u107 107),Z460,Z460⟩,⟨(R (R u27 Z1363 27) u28 28),(R (R Z5679 u43 43) u107 107),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2310,(R Z6896 u104 104),Z2310,Z2310⟩,⟨Z3372,(R Z7484 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),Z5020,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5782,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),(R Z7014 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3568,(R Z7613 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5283 u43 43) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1828,Z5868,Z1828,Z1828⟩,⟨Z2825,(R Z7156 u116 116),Z2825,Z2825⟩,⟨Z3762,(R (R Z7736 u28 28) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R (R Z7760 u28 28) u104 104),(R u65 Z23 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5337,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1879,Z6597,Z1879,Z1879⟩,⟨Z2855,Z7204,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4792 u12 12) u76 76),(R Z7852 u116 116),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5540,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2091 57),(R Z6842 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3092 u64 64),Z7417,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4900 u12 12) u76 76),Z599,Z599⟩,⟨(R Z1499 u125 125),Z5711,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2425,Z6934,Z2425,Z2425⟩,⟨Z3430,(R Z7520 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z758,Z5044,Z758,Z758⟩,⟨Z1744,(R (R Z5806 u43 43) u107 107),Z1744,Z1744⟩,⟨Z2620,(R Z7066 u116 116),Z2620,Z2620⟩,⟨Z3632,(R Z7648 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R Z7780 u116 116),(R u65 Z62 65)⟩,⟨Z1053,Z5369,Z1053,Z1053⟩,⟨(R Z1923 u69 69),Z6739,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2875,(R Z7273 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4842 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z5571,Z1235,Z1235⟩,⟨(R Z2162 u46 46),Z6860,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7448 u28 28) u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z638,Z4945,Z638,Z638⟩,⟨(R u27 Z1564 27),Z5742,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2459,(R Z6972 u28 28),Z2459,Z2459⟩,⟨Z3488,(R Z7550 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z814 1),Z5204,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z5836,Z1763,Z1763⟩,⟨(R Z2664 u116 116),Z7089,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3675,Z7677,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z3886,(R Z7801 u116 116),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5392,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6773,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z7318 u116 116),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4862 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),Z5666,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2268 u12 12),Z6884,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3327,Z7468,Z3327,Z3327⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5006,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5768,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3528,(R Z7591 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z882,(R (R Z5268 u43 43) u107 107),Z882,Z882⟩,⟨(R (R Z1816 u67 67) u107 107),Z5855,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2735,(R Z7134 u28 28),Z2735,Z2735⟩,⟨Z3727,(R Z7713 u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4768 u12 12) u76 76),(R (R Z7825 u104 104) u116 116),Z291⟩,⟨(R u7 Z1137 7),Z5410,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2032,(R Z6801 u104 104),Z2032,Z2032⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7385,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z473,(R (R Z4883 u12 12) u76 76),Z473,Z473⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5692,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2332,Z6900,Z2332,Z2332⟩,⟨Z3378,Z7492,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5024 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,Z5786,Z1718,Z1718⟩,⟨Z2564,(R Z7020 u116 116),Z2564,Z2564⟩,⟨Z3574,Z7619,Z3574,Z3574⟩⟩,⟨⟨(R u27 Z935 27),Z5296,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1832,Z6005,Z1832,Z1832⟩,⟨Z2829,Z7162,Z2829,Z2829⟩,⟨Z3778,(R Z7740 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3829,(R Z7765 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5354 u43 43) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1899,Z6713,Z1899,Z1899⟩,⟨Z2859,Z7227,Z2859,Z2859⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4796 u12 12) u76 76),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u32 Z1191 32),Z5548,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2117 121),Z6848,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3107,Z7427,Z3107,Z3107⟩⟩,⟨⟨Z615,Z4921,Z615,Z615⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5715,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2431,Z6939,Z2431,Z2431⟩,⟨Z3446,Z7532,Z3446,Z3446⟩⟩,⟨⟨(R u32 Z774 32),Z5048,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1751,(R (R Z5811 u43 43) u107 107),Z1751,Z1751⟩,⟨Z2632,Z7073,Z2632,Z2632⟩,⟨Z3641,Z7657,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R Z7785 u116 116),(R u65 Z66 65)⟩,⟨Z1064,Z5377,Z1064,Z1064⟩,⟨Z1931,(R Z6743 u104 104),Z1931,Z1931⟩,⟨Z2884,(R Z7281 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4847 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),Z5578,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2177,Z6865,Z2177,Z2177⟩,⟨(R (R Z3258 u125 125) u128 128),Z7454,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z647 u69 69),Z4949,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5748,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6980 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3498,(R Z7555 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),Z5233,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z5840,Z1771,Z1771⟩,⟨Z2669,Z7101,Z2669,Z2669⟩,⟨Z3691,(R (R Z7692 u28 28) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4739 u12 12) u76 76),(R Z7809 u104 104),(R (R Z189 u67 67) u76 76)⟩,⟨Z1105,Z5397,Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6780,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z7344,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4866 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1320 94),Z5670,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2285,Z6888,Z2285,Z2285⟩,⟨Z3339,Z7473,Z3339,Z3339⟩⟩,⟨⟨Z683,Z5010,Z683,Z683⟩,⟨Z1680,Z5774,Z1680,Z1680⟩,⟨(R u57 Z2524 57),(R Z7004 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3545,(R (R Z7595 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z891 84),Z5273,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1820,Z5859,Z1820,Z1820⟩,⟨Z2757,(R Z7140 u104 104),Z2757,Z2757⟩,⟨Z3735,Z7720,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4776 u12 12) u76 76),Z7831,(R Z296 u69 69)⟩,⟨(R u7 Z1145 7),Z5415,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z6811,Z2041,Z2041⟩,⟨(R u57 Z3019 57),Z7398,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4887 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5696,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6911,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3385,(R Z7502 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5028 u43 43) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R (R Z5791 u43 43) u107 107),Z1726,Z1726⟩,⟨(R Z2585 u54 54),(R (R Z7029 u104 104) u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3591,(R Z7623 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z5302,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1836,Z6325,Z1836,Z1836⟩,⟨Z2836,(R Z7170 u116 116),Z2836,Z2836⟩,⟨Z3793,(R Z7744 u28 28),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R (R Z7752 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R u84 Z1002 84),Z5309,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1853,Z6457,Z1853,Z1853⟩,⟨Z2843,Z7185,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4781 u12 12) u76 76),Z7837,(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5525,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z6822,Z2052,Z2052⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z7409 u116 116),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4892 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u94 Z1476 94),Z5702,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2401,Z6924,Z2401,Z2401⟩,⟨Z3413,(R Z7510 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z740 71),Z5036,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,(R (R Z5799 u43 43) u107 107),Z1735,Z1735⟩,⟨(R (R Z2610 u116 116) u122 122),Z7055,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3614,(R Z7633 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7773,(R u1 Z39 1)⟩,⟨Z1034,Z5361,Z1034,Z1034⟩,⟨Z1908,Z6720,Z1908,Z1908⟩,⟨Z2865,(R (R Z7252 u28 28) u104 104),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4819 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,(R (R Z5557 u43 43) u107 107),Z1212,Z1212⟩,⟨Z2136,Z6853,Z2136,Z2136⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7437,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z624 u5 5),Z4933,(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R Z5724 u43 43) u107 107),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R Z2448 u107 107),Z6950,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3456,Z7539,Z3456,Z3456⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5055,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1756,Z5818,Z1756,Z1756⟩,⟨Z2657,Z7079,Z2657,Z2657⟩,⟨Z3649,(R Z7665 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,Z7791,(R u65 Z71 65)⟩,⟨(R Z1074 u69 69),(R (R Z5383 u43 43) u107 107),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1957,Z6758,Z1957,Z1957⟩,⟨(R (R Z2900 u54 54) u64 64),Z7298,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4853 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5584,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z6872 u116 116),Z2242,Z2242⟩,⟨Z3318,(R Z7459 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z653,Z4978,Z653,Z653⟩,⟨(R Z1605 u91 91),(R (R Z5756 u43 43) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6990 u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3506,(R Z7568 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),Z5258,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1791 u3 3) u43 43),Z5848,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2678,Z7119,Z2678,Z2678⟩,⟨Z3708,Z7702,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4744 u12 12) u76 76),(R Z7817 u116 116),(R Z269 u5 5)⟩,⟨Z1114,Z5403,Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z6788 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7358 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z450,(R (R (R (R Z4871 u12 12) u43 43) u76 76) u107 107),Z450,Z450⟩,⟨(R u27 Z1352 27),(R (R Z5676 u43 43) u107 107),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6893,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3355,(R Z7480 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u94 Z695 94),Z5017,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1698 65),Z5779,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z7009,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3563,(R Z7603 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5279 u43 43) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1825,Z5864,Z1825,Z1825⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7147 u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3756,(R Z7733 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3809,(R Z7756 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1010 84),Z5333,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6577,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2852,Z7199,Z2852,Z2852⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4788 u12 12) u76 76),(R (R Z7844 u104 104) u116 116),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z1169 71),Z5532,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2056,Z6833,Z2056,Z2056⟩,⟨(R (R Z3069 u91 91) u107 107),Z7414,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4897 u12 12) u76 76),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1485,Z5706,Z1485,Z1485⟩,⟨Z2411,(R Z6930 u116 116),Z2411,Z2411⟩,⟨Z3424,Z7516,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),Z5040,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,(R (R Z5803 u43 43) u107 107),Z1740,Z1740⟩,⟨Z2616,Z7061,Z2616,Z2616⟩,⟨Z3619,(R Z7641 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R Z7777 u104 104),(R u1 Z43 1)⟩,⟨(R Z1046 u5 5),Z5366,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z1920 u69 69),Z6735,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2872,Z7262,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4838 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,Z5567,Z1224,Z1224⟩,⟨(R Z2157 u46 46),Z6857,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7443,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z632,Z4941,Z632,Z632⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5739,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R Z2452 u107 107),(R Z6957 u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3471,Z7546,Z3471,Z3471⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5201,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1760,Z5829,Z1760,Z1760⟩,⟨(R Z2661 u116 116),(R Z7085 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3665,(R Z7673 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3883,(R Z7796 u116 116),(R (R Z163 u3 3) u12 12)⟩,⟨Z1079,(R (R Z5387 u43 43) u107 107),Z1079,Z1079⟩,⟨(R (R Z1975 u110 110) u118 118),Z6766,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7302 u104 104),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4858 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,Z5658,Z1296,Z1296⟩,⟨Z2259,(R (R Z6876 u104 104) u116 116),Z2259,Z2259⟩,⟨Z3323,Z7464,Z3323,Z3323⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4999,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5760 u43 43) u107 107),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2507,(R Z6995 u28 28),Z2507,Z2507⟩,⟨Z3522,(R Z7588 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z864,Z5263,Z864,Z864⟩,⟨(R (R Z1813 u67 67) u107 107),Z5852,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R Z2691 u20 20),(R Z7131 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3715,(R Z7707 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z286,(R (R Z4748 u12 12) u76 76),Z7822,Z286⟩,⟨Z1129,Z5407,Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z6795,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z7375 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R (R Z4875 u12 12) u43 43) u76 76) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R u27 Z1364 27) u28 28),Z5687,(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6897,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,(R Z7486 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5021 u43 43) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5783,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z7016,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3569,Z7615,Z3569,Z3569⟩⟩,⟨⟨Z915,Z5290,Z915,Z915⟩,⟨Z1829,Z5869,Z1829,Z1829⟩,⟨Z2826,(R Z7158 u104 104),Z2826,Z2826⟩,⟨Z3763,(R Z7737 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5338,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1893 u5 5),(R Z6653 u104 104),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2856,Z7209,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4793 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R Z5542 u43 43) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7418 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z602,(R (R Z4901 u12 12) u76 76),Z602,Z602⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5712,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2426 u43 43),(R Z6936 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3441,(R Z7522 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u32 Z761 32),Z5045,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1746,(R (R Z5808 u43 43) u107 107),Z1746,Z1746⟩,⟨Z2621,Z7068,Z2621,Z2621⟩,⟨Z3633,(R Z7651 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,Z7781,(R u65 Z63 65)⟩,⟨Z1056,(R (R Z5373 u43 43) u107 107),Z1056,Z1056⟩,⟨Z1924,Z6740,Z1924,Z1924⟩,⟨Z2876,(R Z7276 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4843 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5574,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2164,(R Z6861 u116 116),Z2164,Z2164⟩,⟨Z3254,(R Z7449 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z641,Z4946,Z641,Z641⟩,⟨(R u27 Z1566 27),Z5743,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2461,Z6973,Z2461,Z2461⟩,⟨Z3489,(R Z7552 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z817 1),Z5206,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,Z5837,Z1764,Z1764⟩,⟨Z2665,(R Z7090 u104 104),Z2665,Z2665⟩,⟨Z3677,(R (R Z7680 u104 104) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4734 u12 12) u76 76),(R Z7803 u104 104),(R u84 Z179 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5394,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z6774 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R Z7322 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4863 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5667,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2279,Z6885,Z2279,Z2279⟩,⟨Z3331,(R Z7469 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z679,Z5007,Z679,Z679⟩,⟨(R u1 Z1666 1),Z5771,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z7000 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,(R (R Z7592 u28 28) u104 104),Z3530,Z3530⟩⟩,⟨⟨(R Z885 u20 20),Z5270,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5856,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7135 u28 28) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3729,Z7715,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4770 u12 12) u76 76),(R Z7826 u104 104),Z293⟩,⟨(R u7 Z1139 7),Z5411,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2033,Z6803,Z2033,Z2033⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7386 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z476,(R (R Z4884 u12 12) u76 76),Z476,Z476⟩,⟨Z1447,Z5693,Z1447,Z1447⟩,⟨Z2334,Z6903,Z2334,Z2334⟩,⟨Z3380,Z7494,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5025 u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,Z5787,Z1720,Z1720⟩,⟨Z2576,(R Z7022 u104 104),Z2576,Z2576⟩,⟨Z3575,Z7620,Z3575,Z3575⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5298,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1833,Z6029,Z1833,Z1833⟩,⟨Z2830,(R Z7164 u104 104),Z2830,Z2830⟩,⟨Z3780,(R Z7741 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,(R (R Z7768 u28 28) u116 116),Z35⟩,⟨Z1023,Z5356,Z1023,Z1023⟩,⟨Z1900,Z6715,Z1900,Z1900⟩,⟨Z2860,Z7232,Z2860,Z2860⟩⟩,⟨⟨Z334,(R (R Z4797 u12 12) u76 76),Z334,Z334⟩,⟨(R u32 Z1197 32),Z5549,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2119 121),Z6849,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7428,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z618,Z4926,Z618,Z618⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5716,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2435,Z6940,Z2435,Z2435⟩,⟨Z3447,Z7533,Z3447,Z3447⟩⟩,⟨⟨(R u32 Z778 32),Z5049,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1752,(R (R Z5812 u43 43) u107 107),Z1752,Z1752⟩,⟨Z2651,Z7074,Z2651,Z2651⟩,⟨Z3642,(R Z7658 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7787 u104 104),(R u65 Z67 65)⟩,⟨Z1067,Z5378,Z1067,Z1067⟩,⟨Z1937,Z6745,Z1937,Z1937⟩,⟨Z2885,(R (R Z7285 u104 104) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4848 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5579,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6866,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7455,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z649 u69 69),Z4950,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5750,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6982 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3500,Z7556,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),Z5234,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1777,Z5842,Z1777,Z1777⟩,⟨Z2671,Z7107,Z2671,Z2671⟩,⟨Z3692,(R Z7693 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4740 u12 12) u76 76),(R (R Z7810 u104 104) u116 116),Z247⟩,⟨(R u94 Z1107 94),Z5398,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1992 7),Z6784,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z7347,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4867 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1326 94),Z5671,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2289 u107 107),Z6889,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3341,(R Z7474 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u94 Z686 94),Z5011,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u65 Z1689 65),Z5775,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z7005,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,(R Z7596 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u84 Z892 84),Z5274,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1821,Z5860,Z1821,Z1821⟩,⟨Z2758,Z7142,Z2758,Z2758⟩,⟨Z3750,(R Z7721 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4777 u12 12) u76 76),(R Z7833 u104 104),(R Z297 u69 69)⟩,⟨(R u7 Z1146 7),Z5416,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z6812,Z2042,Z2042⟩,⟨(R u57 Z3020 57),Z7403,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4888 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5698,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6918,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3386,Z7503,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z5030,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R (R Z5793 u43 43) u107 107),Z1729,Z1729⟩,⟨(R Z2586 u54 54),(R Z7034 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3593,(R (R Z7625 u104 104) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u84 Z997 84),Z5304,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1837,(R Z6341 u116 116),Z1837,Z1837⟩,⟨Z2838,(R Z7172 u116 116),Z2838,Z2838⟩,⟨Z3794,(R (R Z7746 u28 28) u116 116),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R Z7753 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z1004 84),Z5310,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1859,Z6469,Z1859,Z1859⟩,⟨Z2848,(R Z7186 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4782 u12 12) u76 76),(R Z7838 u116 116),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z5529,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,Z6823,Z2053,Z2053⟩,⟨(R u121 Z3045 121),Z7411,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z493,(R (R Z4893 u12 12) u76 76),Z493,Z493⟩,⟨(R u94 Z1479 94),Z5703,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2403,Z6925,Z2403,Z2403⟩,⟨Z3415,(R Z7512 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),Z5037,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1736,(R (R Z5800 u43 43) u107 107),Z1736,Z1736⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7058 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3615,Z7634,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R Z7774 u116 116),(R u1 Z40 1)⟩,⟨Z1036,Z5362,Z1036,Z1036⟩,⟨Z1911,Z6725,Z1911,Z1911⟩,⟨Z2866,(R Z7253 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4823 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1215 84),Z5561,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2140,(R Z6854 u116 116),Z2140,Z2140⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7438,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z625 u5 5),Z4934,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u32 Z1555 32),Z5732,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2449 u107 107),Z6952,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3458,Z7540,Z3458,Z3458⟩⟩,⟨⟨(R Z806 u76 76),Z5056,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1757,Z5821,Z1757,Z1757⟩,⟨Z2658,(R Z7080 u116 116),Z2658,Z2658⟩,⟨Z3651,Z7667,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z87,Z3880,(R Z7792 u116 116),Z87⟩,⟨(R Z1075 u69 69),(R (R Z5384 u43 43) u107 107),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z6759 u104 104),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7299,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4854 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),Z5585,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,Z6873,Z2253,Z2253⟩,⟨Z3319,Z7461,Z3319,Z3319⟩⟩,⟨⟨Z654,(R (R Z4993 u43 43) u107 107),Z654,Z654⟩,⟨(R u32 Z1614 32),(R (R Z5757 u43 43) u107 107),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6992 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3517,Z7572,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5259 u43 43) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z5849,Z1794,Z1794⟩,⟨Z2680,Z7122,Z2680,Z2680⟩,⟨Z3710,(R Z7703 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4745 u12 12) u76 76),(R Z7818 u104 104),(R Z270 u5 5)⟩,⟨(R u94 Z1116 94),Z5404,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2016 71),(R Z6791 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z7364,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z457,(R (R (R (R Z4872 u12 12) u43 43) u76 76) u107 107),Z457,Z457⟩,⟨(R u27 Z1358 27),(R (R Z5677 u43 43) u107 107),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2294 u76 76),Z6894,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3357,(R (R Z7481 u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z700 u110 110),Z5018,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1700 65),Z5780,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z7010,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,Z7604,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5281 u43 43) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1826,Z5866,Z1826,Z1826⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7150 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3757,(R Z7734 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R (R Z7757 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z1013 84),Z5334,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6589,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2853,(R Z7200 u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4789 u12 12) u76 76),(R (R Z7846 u104 104) u116 116),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5536,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z6839 u28 28),Z2083,Z2083⟩,⟨Z3071,Z7415,Z3071,Z3071⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R Z4898 u12 12) u76 76),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1487,Z5707,Z1487,Z1487⟩,⟨(R Z2422 u43 43),Z6932,(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3425,(R Z7517 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),Z5042,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,(R (R Z5804 u43 43) u107 107),Z1741,Z1741⟩,⟨Z2617,Z7062,Z2617,Z2617⟩,⟨Z3620,(R Z7643 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,Z7778,(R u1 Z44 1)⟩,⟨(R Z1047 u5 5),Z5367,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R Z1921 u69 69),Z6736,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2873,(R Z7263 u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4839 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1227 84),Z5568,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2159 u46 46),(R Z6858 u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7444 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z635,Z4942,Z635,Z635⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5740,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R Z2453 u107 107),(R Z6961 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3472,(R Z7547 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5202,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1761,Z5831,Z1761,Z1761⟩,⟨(R Z2662 u116 116),Z7087,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3668,Z7675,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3884,(R Z7798 u104 104),(R (R Z164 u3 3) u20 20)⟩,⟨Z1082,(R (R Z5388 u43 43) u107 107),Z1082,Z1082⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6771,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7305 u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4859 u12 12) u43 43) u76 76) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5660,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6879 u116 116),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3325,Z7465,Z3325,Z3325⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5000,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z5762,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨(R u57 Z2509 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z7589 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z869,Z5264,Z869,Z869⟩,⟨(R Z1814 u67 67),Z5853,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2692 u20 20),(R (R Z7132 u28 28) u104 104),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3725,(R Z7710 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4749 u12 12) u76 76),(R Z7823 u104 104),Z288⟩,⟨(R u7 Z1132 7),Z5408,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z6799,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7378 u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4877 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R u27 Z1365 27) u28 28),Z5690,(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6898,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,(R Z7488 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5022 u43 43) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z5784,Z1712,Z1712⟩,⟨Z2556,(R Z7017 u104 104),Z2556,Z2556⟩,⟨Z3570,(R Z7616 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z917,Z5292,Z917,Z917⟩,⟨Z1830,Z5871,Z1830,Z1830⟩,⟨Z2827,Z7160,Z2827,Z2827⟩,⟨Z3775,(R Z7738 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3826,(R Z7763 u28 28),(R u65 Z32 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5339,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1894 u5 5),(R Z6665 u116 116),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2857,(R Z7217 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4794 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5544,Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R Z6844 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7421 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4902 u12 12) u76 76),Z609,Z609⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5713,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2429,Z6937,Z2429,Z2429⟩,⟨Z3443,(R Z7525 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u32 Z768 32),Z5046,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1749,(R (R Z5809 u43 43) u107 107),Z1749,Z1749⟩,⟨Z2623,Z7069,Z2623,Z2623⟩,⟨Z3635,Z7654,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R Z7782 u104 104),(R u65 Z64 65)⟩,⟨Z1058,Z5375,Z1058,Z1058⟩,⟨Z1925,Z6741,Z1925,Z1925⟩,⟨Z2877,(R Z7278 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4844 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),Z5575,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,Z6863,Z2166,Z2166⟩,⟨Z3256,(R (R Z7451 u28 28) u116 116),Z3256,Z3256⟩⟩,⟨⟨Z644,Z4947,Z644,Z644⟩,⟨Z1594,Z5745,Z1594,Z1594⟩,⟨Z2463,Z6975,Z2463,Z2463⟩,⟨Z3491,Z7553,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z823 1),Z5207,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5838,Z1765,Z1765⟩,⟨Z2667,Z7092,Z2667,Z2667⟩,⟨Z3689,(R Z7688 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4735 u12 12) u76 76),(R Z7806 u116 116),(R u84 Z183 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5395,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z6777 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z7326,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4864 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,Z5668,Z1317,Z1317⟩,⟨Z2280,Z6886,Z2280,Z2280⟩,⟨Z3333,Z7470,Z3333,Z3333⟩⟩,⟨⟨Z680,Z5008,Z680,Z680⟩,⟨(R u1 Z1672 1),Z5772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z7001,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3531,(R Z7593 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z887 u20 20),Z5271,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1818,Z5857,Z1818,Z1818⟩,⟨(R (R Z2741 u54 54) u61 61),Z7138,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3732,(R Z7716 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4774 u12 12) u76 76),(R Z7828 u116 116),(R Z294 u69 69)⟩,⟨(R u7 Z1141 7),Z5413,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,(R Z6804 u116 116),Z2036,Z2036⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7390 u104 104) u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z484,(R (R Z4885 u12 12) u76 76),Z484,Z484⟩,⟨Z1461,Z5694,Z1461,Z1461⟩,⟨Z2336,Z6905,Z2336,Z2336⟩,⟨Z3382,Z7495,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5026 u43 43) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z5788,Z1723,Z1723⟩,⟨(R Z2581 u54 54),(R Z7025 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3579,(R Z7621 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u84 Z947 84),Z5300,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1834,Z6077,Z1834,Z1834⟩,⟨Z2832,(R (R Z7165 u104 104) u116 116),Z2832,Z2832⟩,⟨Z3782,(R Z7742 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3833,Z7769,(R u1 Z36 1)⟩,⟨Z1025,Z5357,Z1025,Z1025⟩,⟨Z1902,Z6716,Z1902,Z1902⟩,⟨Z2862,Z7242,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4798 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1202 32),Z5550,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2126 121),Z6850,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7429 u104 104),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z620 u5 5),Z4927,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5718 u43 43) u107 107),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2437,(R Z6941 u104 104),Z2437,Z2437⟩,⟨Z3449,Z7535,Z3449,Z3449⟩⟩,⟨⟨(R Z780 u12 12),Z5050,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1753,(R (R Z5814 u43 43) u107 107),Z1753,Z1753⟩,⟨Z2652,Z7075,Z2652,Z2652⟩,⟨Z3644,Z7659,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R Z7788 u104 104),(R u65 Z68 65)⟩,⟨(R Z1070 u69 69),Z5380,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6746 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,Z7293,Z2888,Z2888⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4849 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1268 121),Z5580,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6867 u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7456 u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z650 u69 69),Z4951,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5752,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6983,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3501,(R (R Z7559 u104 104) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5249 u43 43) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1787 u3 3) u43 43),Z5843,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2672,(R Z7108 u28 28),Z2672,Z2672⟩,⟨Z3694,(R Z7696 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4741 u12 12) u76 76),Z7812,Z265⟩,⟨Z1108,Z5399,Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6785,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z7353 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R (R (R (R Z4868 u12 12) u43 43) u76 76) u107 107),Z436,Z436⟩,⟨Z1328,(R (R Z5672 u43 43) u107 107),Z1328,Z1328⟩,⟨(R (R Z2290 u76 76) u107 107),Z6890,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3351,Z7476,Z3351,Z3351⟩⟩,⟨⟨Z689,(R (R Z5012 u43 43) u107 107),Z689,Z689⟩,⟨(R u65 Z1692 65),Z5776,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z7006,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3547,Z7597,Z3547,Z3547⟩⟩,⟨⟨(R u84 Z894 84),Z5275,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z5861,Z1822,Z1822⟩,⟨Z2761,(R Z7143 u116 116),Z2761,Z2761⟩,⟨Z3752,Z7722,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4778 u12 12) u76 76),(R Z7834 u104 104),(R Z298 u69 69)⟩,⟨(R u7 Z1148 7),Z5417,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R Z6813 u104 104),Z2044,Z2044⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7404,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4889 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5699,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6919,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3388,Z7505,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),Z5031,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1730,(R (R Z5794 u43 43) u107 107),Z1730,Z1730⟩,⟨Z2596,(R Z7043 u28 28),Z2596,Z2596⟩,⟨Z3594,(R Z7626 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u84 Z998 84),Z5305,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1838,Z6377,Z1838,Z1838⟩,⟨Z2839,Z7173,Z2839,Z2839⟩,⟨Z3795,(R Z7748 u28 28),Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39307 ok39307)
