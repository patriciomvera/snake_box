import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035911486239457304) (lf 57349) (lf 57349)) (node (lf 3422855203) (lf 8486457131592242069548) (lf 3422855203) (lf 3422855203)) (node (lf 15235342531) (lf 1103500665089097736) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 999890383049900064) (lf 1859779) (lf 1859779))) (node (node (lf 13490004101) (lf 1026930675263766600) (lf 13490004101) (lf 13490004101)) (node (lf 10994520702000933650442) (lf 8855392018564662329398) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 110514274869385) (lf 134705074077790) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177901) (lf 828759099868315690) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940489) (lf 7379400274593406222360) (lf 9731940489) (lf 9731940489)) (node (lf 16174686381) (lf 8265060189303468556360) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 7969786148149640167432) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130745) (lf 8191246189211708604484) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393367) (lf 8486511163792654336024) (lf 12416393367) (lf 12416393367)) (node (lf 106115288703129) (lf 8412724220483030745172) (lf 106115288703129) (lf 106115288703129)) (node (lf 136903762026649) (lf 7010456384819777716246) (lf 136903762026649) (lf 136903762026649)) (lf 3260711))) (node (node (node (lf 1597573) (lf 954857688331354156) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 9150404814656219037748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182403) (lf 1103503964563554326) (lf 125908377182403) (lf 125908377182403)) (node (lf 531485236082262086) (lf 999906875724562464) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 80999653353768227677749252) (lf 1026937272333533268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741830492172) (lf 125356540198966) (lf 24741830492172) (lf 24741830492172)) (node (lf 13893214411) (lf 6272523563778688778248) (lf 13893214411) (lf 13893214411)) (node (lf 7584202800) (lf 882802289357127728) (lf 7584202800) (lf 7584202800))) (node (node (lf 14161240211) (lf 98966247473176) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 13422477384) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 882780299124572168) (lf 48933972369477) (lf 48933972369477)) (lf 1157561459784024256)) (node (node (lf 102814874558611) (lf 9150422815860589019164) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 1026943867054456918) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033282596890) (lf 6494019608349008805910) (lf 50033282596890) (lf 50033282596890)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 1080962874132037643) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 9150503893848021368884) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167501956) (lf 1103473179177041956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040039) (lf 101166076264484) (lf 2040039) (lf 2040039))) (node (node (lf 7527046286980775231620) (lf 1138774) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 9150593969139103825978) (lf 4228259887) (lf 4228259887)) (node (lf 43985633050636) (lf 693629111553441800) (lf 43985633050636) (lf 43985633050636)) (node (lf 2023669) (lf 107764488208452) (lf 2023669) (lf 2023669))) (node (node (lf 14295670917) (lf 7527172385566955733016) (lf 14295670917) (lf 14295670917)) (node (lf 1499191) (lf 8265096220299510841420) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 828747003226963980) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 10537361549) (lf 8412724189696705167388) (lf 10537361549) (lf 10537361549)) (node (lf 106115691372719) (lf 131956025983066) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195679) (lf 882787995705966614) (lf 123710025195679) (lf 123710025195679)) (lf 3211601))) (node (node (node (lf 319495) (lf 12483387450) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 9150422830154240180278) (lf 11879637157) (lf 11879637157)) (node (lf 1035941177416278150) (lf 1103500667102363686) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906463915) (lf 7010555472807673069606) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695879) (lf 1035953267681312868) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1116998268757917760) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 7305649318299359805448) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 1071975470918910040) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 954846689658306584) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 8855464088253328293964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 891813890684928012) (lf 66526963769429) (lf 66526963769429)) (lf 3326231)) (node (node (lf 12819095703) (lf 7527136367765052981292) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 136354877866086) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668568) (lf 891813891624452122) (lf 140752589668568) (lf 140752589668568)) (lf 3219847)))) (node (node (node (node (lf 548869) (lf 10201653272) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 981879282807259180) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1103472078054785036) (lf 1613893) (lf 1613893)) (node (lf 6778798148) (lf 108863999754272) (lf 6778798148) (lf 6778798148))) (node (node (lf 13490135177) (lf 1117002667811340360) (lf 13490135177) (lf 13490135177)) (node (lf 12550774955) (lf 1080963973643943990) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 1103490773510832196) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 101166478917674) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 8486204919017992585240) (lf 1204243) (lf 1204243)) (node (lf 16174817457) (lf 9150503904843137646664) (lf 16174817457) (lf 16174817457)) (node (lf 101553901350691461298454544) (lf 909828288926007304) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16711884985) (lf 972886377069412422) (lf 16711884985) (lf 16711884985))) (node (node (lf 14563877001) (lf 9150611964845915668504) (lf 14563877001) (lf 14563877001)) (node (lf 12953526425) (lf 123159530176596) (lf 12953526425) (lf 12953526425)) (node (lf 136903761928345) (lf 855766396733489174) (lf 136903761928345) (lf 136903761928345)) (lf 3195179))) (node (node (node (lf 1597575) (lf 1080958476085461003) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 9150449850652492824628) (lf 15369281699) (lf 15369281699)) (node (lf 125908377215173) (lf 1103503964831989786) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 118753162035232) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 1117009263874179083) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125901) (lf 131953610063926) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198019) (lf 630578719991365640) (lf 13893198019) (lf 13893198019)) (node (lf 132507192107185) (lf 972874282441506864) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12147990675) (lf 8264961083723387158552) (lf 12147990675) (lf 12147990675)) (node (lf 12550824099) (lf 8412724213885960978504) (lf 12550824099) (lf 12550824099)) (node (lf 5704925252) (lf 7969885227341442498568) (lf 5704925252) (lf 5704925252)) (lf 3227907)) (node (node (lf 120409073901723) (lf 8412580074508629049372) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155389082) (lf 15033172054) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060489244874) (lf 882806692101259286) (lf 122060489244874) (lf 122060489244874)) (lf 3342661))) (node (node (node (lf 1122437) (lf 918834388870463542) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 1026919677798563892) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1103489671851704356) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711983305) (lf 8191210142822503530532) (lf 16711983305) (lf 16711983305))) (node (node (lf 647215) (lf 14630469643) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 126456320278586) (lf 7449468971) (lf 7449468971)) (node (lf 129756131049668) (lf 7969687068957837836296) (lf 129756131049668) (lf 129756131049668)) (node (lf 2023651) (lf 909835988728627270) (lf 2023651) (lf 2023651))) (node (node (lf 954862087250788484) (lf 8265042148516679974936) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 105015777091763) (lf 116561923440716) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 999876089398689804) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 2214846487) (lf 9150611967044938924060) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299327662) (lf 125359358771296) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1008928926708908190) (lf 7969885235038023893014) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342673))) (node (node (node (lf 1368199) (lf 1008911876090232843) (lf 1368199) (lf 1368199)) (node (lf 1368201) (lf 7822320307239519846454) (lf 1368201) (lf 1368201)) (node (lf 48933166964805) (lf 134702523875376) (lf 48933166964805) (lf 48933166964805)) (node (lf 15235375275) (lf 909828290939273254) (lf 15235375275) (lf 15235375275))) (node (node (lf 7600842271574581133446) (lf 15301927012) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 9150593972437638709312) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893198023) (lf 7231871349203642138632) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 7969876249829001691198) (lf 7986798647) (lf 7986798647))) (node (node (lf 6715326495144419672198) (lf 8855392002071987912728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 126457528238156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 999900281742016524) (lf 66526426865689) (lf 66526426865689)) (lf 3277083)) (node (node (lf 53330676293663) (lf 7527172396562072010796) (lf 53330676293663) (lf 53330676293663)) (node (lf 140750441922736) (lf 1103466580228128776) (lf 140750441922736) (lf 140750441922736)) (node (lf 17181712600) (lf 7231979445490303877146) (lf 17181712600) (lf 17181712600)) (lf 123154362793995)))) (node (node (node (node (lf 286739) (lf 1116978478555529244) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 8486511174787770613804) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 134699570298892) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789637) (lf 130854232637472) (lf 15369789637) (lf 15369789637))) (node (node (lf 352267) (lf 1080976069815566412) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 9150566945342316298294) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 972888033719779464) (lf 134703462613062) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194319) (lf 8191327239711350259754) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237139) (lf 7822194189957278826520) (lf 1237139) (lf 1237139)) (node (lf 3691421747) (lf 8486457146985404858440) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1071957875511640072) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 972888576092667978) (lf 2007277) (lf 2007277))) (node (node (lf 1269787) (lf 9150666008041444212760) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8855473099850629562452) (lf 1531963) (lf 1531963)) (node (lf 1117012018828214424) (lf 999881586956828694) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 3211569))) (node (node (node (lf 1335443) (lf 900818890580885556) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 900818887292551220) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289221) (lf 134701985955872) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 828753601907441700) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 123154362794070) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 9150485882748046737466) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 6493929528659879837704) (lf 1679437) (lf 1679437)) (node (lf 1153054011731837104) (lf 891817192172601406) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12147990681) (lf 9150422813661565763608) (lf 12147990681) (lf 12147990681)) (node (lf 3557179428) (lf 9150611991234194735176) (lf 3557179428) (lf 3557179428)) (node (lf 14295916741) (lf 999873890375827464) (lf 14295916741) (lf 14295916741)) (lf 3350935)) (node (node (lf 8043618172539944263818) (lf 7822320292945868685340) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244527) (lf 15435874390) (lf 35738356244527) (lf 35738356244527)) (node (lf 999919527894007962) (lf 972878684648833046) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 981884783653765174) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 8486511179185817124916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768226848774) (lf 1103512761596231716) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040049) (lf 891802891542118436) (lf 2040049) (lf 2040049))) (node (node (lf 1302673) (lf 1035951068658057312) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 9150485886046581620800) (lf 11879702699) (lf 11879702699)) (node (lf 129756131000460) (lf 891787497707929608) (lf 129756131000460) (lf 129756131000460)) (node (lf 1859763) (lf 1071965575314260038) (lf 1859763) (lf 1859763))) (node (node (lf 30238247673875) (lf 9150485864056349065240) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107859607) (lf 13690912844) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 828755799320117260) (lf 48934106603545) (lf 48934106603545)) (lf 3260687)) (node (node (lf 4228112411) (lf 98967589650476) (lf 4228112411) (lf 4228112411)) (node (lf 860289795624386718) (lf 131956428636256) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690018385) (lf 1071939182068891670) (lf 53332690018385) (lf 53332690018385)) (lf 3244383))) (node (node (node (lf 40133852274697) (lf 12885426187) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351817) (lf 109963377180726) (lf 1351817) (lf 1351817)) (node (lf 48933166964745) (lf 1103500667773452336) (lf 48933166964745) (lf 48933166964745)) (node (lf 129757540335786) (lf 1071957877524906022) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3288473613) (lf 15436144742) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 125357211287616) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714439) (lf 6494019600652427411464) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 8191246185913173721150) (lf 16577781943) (lf 16577781943))) (node (node (lf 819742003734659206) (lf 1026904284635775000) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614297269) (lf 1008922871206690900) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426767385) (lf 8191210129628363997196) (lf 66526426767385) (lf 66526426767385)) (lf 3244321)) (node (node (lf 53330676293657) (lf 8486403088396713525292) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 1103475376321282056) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 747687700647411744) (lf 6913024035) (lf 6913024035)) (lf 837753102903230488)))) (node (node (node (node (lf 1106053) (lf 900814492802809900) (lf 1106053) (lf 1106053)) (node (lf 55528357404677) (lf 9150620983040286703660) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111478853827) (lf 1103473178237517846) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 999903577189629984) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 13690830859) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500821782538) (lf 1103503968992739416) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1080995317645164718) (lf 101166881570864) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403111059) (lf 7822230218754297856024) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 981894675970048072) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 7969849198544423469064) (lf 14698569923) (lf 14698569923)) (lf 17249018049)) (node (node (lf 85232590957989897477251082) (lf 9150395794262824747036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34088820228122) (lf 131955623329876) (lf 34088820228122) (lf 34088820228122)) (node (lf 52232909840411) (lf 7969732112650693017622) (lf 52232909840411) (lf 52232909840411)) (lf 3326257))) (node (node (node (lf 1089541) (lf 98961818288139) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 109963242962996) (lf 15369412773) (lf 15369412773)) (node (lf 7822338331541218279556) (lf 16442327072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870067985174806694) (lf 7969786163542802956324) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 136348502523990) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 116560715481146) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388872717) (lf 7305586267904576503816) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 999903583229689918) (lf 811091) (lf 811091))) (node (node (lf 14295670937) (lf 8412580072309605793816) (lf 14295670937) (lf 14295670937)) (node (lf 12416622771) (lf 9150666034429723279432) (lf 12416622771) (lf 12416622771)) (node (lf 52232775721031) (lf 6272568601973985820684) (lf 52232775721031) (lf 52232775721031)) (lf 3260681)) (node (node (lf 18143888236557) (lf 9150539909450900865052) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 123159932829786) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105784551419033653416149022) (lf 7305766419586253045782) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195211))) (node (node (node (lf 13221798021) (lf 12214919222) (lf 13221798021) (lf 13221798021)) (node (lf 15503515811) (lf 126455917625396) (lf 15503515811) (lf 15503515811)) (node (lf 127007486173379) (lf 1103489671985922086) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040960227) (lf 999889283538616356) (lf 16040960227) (lf 16040960227))) (node (node (lf 1433739) (lf 15033171975) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 9150503900445091135552) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 6272631650169745866760) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 118759604551760) (lf 2007269) (lf 2007269))) (node (node (lf 47832447049751) (lf 8265060162915189489688) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 8486511192379956658252) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 792710505600253964) (lf 66526426882121) (lf 66526426882121)) (lf 3211543)) (node (node (lf 6375858207) (lf 9150404810258172526636) (lf 6375858207) (lf 6375858207)) (node (lf 4362584096) (lf 9150666049822886068324) (lf 4362584096) (lf 4362584096)) (node (lf 53332622901328) (lf 999883785980084250) (lf 53332622901328) (lf 53332622901328)) (lf 3285391))) (node (node (node (lf 9740205143286557491204) (lf 109960223178824) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 9150503894947532996662) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852041) (lf 134703463465030) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941709) (lf 7969876236634862157862) (lf 1941709) (lf 1941709))) (node (node (lf 5435957257) (lf 16107044875) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 9150666030031676768320) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192783) (lf 828759097586614280) (lf 62128917192783) (lf 62128917192783)) (node (lf 991350) (lf 8781623061066245931070) (lf 991350) (lf 991350))) (node (node (lf 48929945346057) (lf 10201251864) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 1117009263874195540) (lf 12416639129) (lf 12416639129)) (node (lf 136904298930389) (lf 8191327223218675843084) (lf 136904298930389) (lf 136904298930389)) (lf 3227941)) (node (node (lf 87046201075363972919787536) (lf 8486421102795223040044) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 1103489669972656136) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 765703198936973344) (lf 15369789603) (lf 15369789603)) (lf 83571944112152))))) (node (node (node (node (node (lf 90117) (lf 1080947482513244184) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 8855392013067104190508) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1103503963624030216) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 972874282441244704) (lf 1859747) (lf 1859747))) (node (node (lf 10268844169) (lf 1026930672914726923) (lf 10268844169) (lf 10268844169)) (node (lf 11745468587) (lf 9150539923744552026166) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 134706147819630) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 7969786166841337839658) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 7822122132363240767512) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 8412634141893413404744) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 855785093397463048) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018073) (lf 972885277557784644) (lf 17249018073) (lf 17249018073))) (node (node (lf 14563877015) (lf 8855446045267516456984) (lf 14563877015) (lf 14563877015)) (node (lf 136902151184565) (lf 8486511196778003169364) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930377) (lf 747680004065984534) (lf 136904298930377) (lf 136904298930377)) (lf 3309863))) (node (node (node (lf 1138823) (lf 94567328825388) (lf 1138823) (lf 1138823)) (node (lf 10773348927599370608644) (lf 100067638165556) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 117111747322053) (lf 1103512760656707606) (lf 117111747322053) (lf 117111747322053)) (node (lf 531485236082262054) (lf 108857020432416) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 81000833945388945089052676) (lf 1026937269984591883) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26391299260428) (lf 9150620988537844842550) (lf 26391299260428) (lf 26391299260428)) (node (lf 120410282221763) (lf 6493884492663606050824) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129789599792) (lf 7969876242132420296752) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 10537345171) (lf 7084369463003828371480) (lf 10537345171) (lf 10537345171)) (node (lf 12550856883) (lf 8265123239698251857992) (lf 12550856883) (lf 12550856883)) (node (lf 48384216547396) (lf 7969876220142187741192) (lf 48384216547396) (lf 48384216547396)) (lf 3162371)) (node (node (lf 120407060603027) (lf 102265050841116) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 1035951066443415638) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 7969786155846221561878) (lf 122610245066907) (lf 122610245066907)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 1116991672695062580) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 112162266251316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1103478676735262756) (lf 1630279) (lf 1630279)) (node (lf 1892553) (lf 972878685588357156) (lf 1892553) (lf 1892553))) (node (node (lf 139275) (lf 1035947770123173978) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 123157785346106) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 828747002958528520) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 972885284000301124) (lf 2007267) (lf 2007267))) (node (node (lf 810733705035399300) (lf 7822320290746845429784) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 34638307581975) (lf 8486457149184428113996) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 747674506507845644) (lf 65426780905495) (lf 65426780905495)) (lf 3244301)) (node (node (lf 10537353356) (lf 8486511165991677591580) (lf 10537353356) (lf 10537353356)) (node (lf 106115691372703) (lf 136354072559706) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269373646) (lf 7969876227838769135638) (lf 123160269373646) (lf 123160269373646)) (lf 3244369))) (node (node (node (lf 581639) (lf 900825487650652224) (lf 581639) (lf 581639)) (node (lf 1368229) (lf 7379562420672666271798) (lf 1368229) (lf 1368229)) (node (lf 1035941177349128326) (lf 1103503965637296166) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878283) (lf 855785095410728998) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433759) (lf 1080989262411497483) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 12885606464) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 738665111048454152) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 1071978769453793374) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615582834835) (lf 8265096191712208519192) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 9150611993433217990732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 909828289194442764) (lf 53332287332377) (lf 53332287332377)) (lf 3162395)) (node (node (lf 14966579351) (lf 8412580083304722071596) (lf 14966579351) (lf 14966579351)) (node (lf 106115624272048) (lf 136355548954736) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101313240) (lf 101165405175834) (lf 15101313240) (lf 15101313240)) (lf 83571943604235)))) (node (node (node (node (lf 548871) (lf 10201686040) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 1116987273641639980) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 1103473177566429196) (lf 55530505150531) (lf 55530505150531)) (node (lf 6778798116) (lf 12348686368) (lf 6778798116) (lf 6778798116))) (node (node (lf 7379382255801213173892) (lf 1117002666804314123) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452195) (lf 1116992771199778870) (lf 11745452195) (lf 11745452195)) (node (lf 119310502109321) (lf 134703328395332) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856897071) (lf 972878685991010346) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812127763) (lf 9150287705672744402968) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 112163608428616) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 101164197216264) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 999907975236288582) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139161) (lf 125354526933016) (lf 14564139161) (lf 14564139161)) (node (lf 16711688377) (lf 8855464092651374805076) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454554312) (lf 882787994900365334) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244331))) (node (node (node (lf 1204363) (lf 1116987273641295879) (lf 1204363) (lf 1204363)) (node (lf 99517413499043) (lf 105565196386356) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853765) (lf 134701180551200) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 122052099571744) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 1117009265149542484) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 136351656640566) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 7969624018563054534664) (lf 14698537163) (lf 14698537163)) (node (lf 17248952559) (lf 8191327243009885143088) (lf 17248952559) (lf 17248952559))) (node (node (lf 14295474323) (lf 8855256894083166552088) (lf 14295474323) (lf 14295474323)) (node (lf 12550824083) (lf 8855446071655795523656) (lf 12550824083) (lf 12550824083)) (node (lf 5906276420) (lf 8191246156226359771144) (lf 5906276420) (lf 5906276420)) (lf 3293443)) (node (node (lf 120409073868947) (lf 8486367050803601473564) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816283967642) (lf 1117018059967332438) (lf 102816283967642) (lf 102816283967642)) (node (lf 122060489244826) (lf 891813891356016662) (lf 122060489244826) (lf 122060489244826)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 954863185889493046) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 1116991671688151092) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687948871) (lf 1103490771363348516) (lf 56630687948871) (lf 56630687948871)) (node (lf 2040037) (lf 7305793448880598712356) (lf 2040037) (lf 2040037))) (node (node (lf 81605370723245044590002182) (lf 14630871130) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9150666026733141884986) (lf 4228243495) (lf 4228243495)) (node (lf 112713499443340) (lf 792708304429383688) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 108863999836230) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519223940) (lf 8412616101106624823320) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 101717107957911) (lf 1008918473160179788) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 828752500785184780) (lf 53332287348821) (lf 53332287348821)) (lf 3162383)) (node (node (lf 4228128799) (lf 125354795368476) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299327646) (lf 9150621011627589025888) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123160269275294) (lf 8191246163922941165590) (lf 123160269275294) (lf 123160269275294)) (lf 3178841))) (node (node (node (lf 1630343) (lf 1080969472745799744) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 900819986804178998) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 1103489672657010736) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857723248842) (lf 101166210482214) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1187857) (lf 15301640203) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 123158187999296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 7305658325498614562824) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 8191237178713918963774) (lf 7986667575) (lf 7986667575))) (node (node (lf 711652314142883974) (lf 9150539907251877609496) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115288719541) (lf 9150666036628746534988) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769417) (lf 7231979437793722482700) (lf 66526963769417) (lf 66526963769417)) (lf 3326235)) (node (node (lf 35736342732825) (lf 7822320301741961707564) (lf 35736342732825) (lf 35736342732825)) (node (lf 140750441873584) (lf 134699301470216) (lf 140750441873584) (lf 140750441873584)) (node (lf 1859683) (lf 7969849208440028119066) (lf 1859683) (lf 1859683)) (lf 1105931)))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 9150593961442522431532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1103503963892465676) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 882809985133166624) (lf 15906676933) (lf 15906676933))) (node (node (lf 614411) (lf 1117004866834595916) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1103500669249847366) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 855785096081817648) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269907) (lf 774702704563159064) (lf 1269907) (lf 1269907)) (node (lf 3959857203) (lf 8855392028460266979400) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 7231979435594699227144) (lf 14698586323) (lf 14698586323)) (node (lf 17181868268) (lf 1071967769371213898) (lf 17181868268) (lf 17181868268))) (node (node (lf 50031738724379) (lf 131951596797976) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 9150621005030519259220) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454455960) (lf 6272631657866327261206) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3244337))) (node (node (node (lf 1597587) (lf 900818886352863243) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 8486403092794760036404) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311429) (lf 16443179040) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 828755800930730020) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479093893) (lf 125353386082390) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907620) (lf 109963645616186) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388921925) (lf 828744803935240200) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 909831590682116158) (lf 974947) (lf 974947))) (node (node (lf 14295474329) (lf 102264782405656) (lf 14295474329) (lf 14295474329)) (node (lf 434226) (lf 125357748158536) (lf 434226) (lf 434226)) (node (lf 14564368581) (lf 1071931485487497224) (lf 14564368581) (lf 14564368581)) (lf 3178761)) (node (node (lf 8043618171440365453450) (lf 8265042150715703230492) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356211743) (lf 1117024657037197398) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 999900282413105174) (lf 1826911) (lf 1826911)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 1008906381418037302) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 123157382692916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 1103478676869480486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974473) (lf 7969885242734605287460) (lf 1974473) (lf 1974473))) (node (node (lf 1433745) (lf 1080987064931844192) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 109964048269376) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 74772159660040) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 111063023091786) (lf 1728691) (lf 1728691))) (node (node (lf 47830433718291) (lf 109961363914776) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015642841255) (lf 9150566957436944203852) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 7969759128750899150860) (lf 53332287348809) (lf 53332287348809)) (lf 3293455)) (node (node (lf 6375596059) (lf 7084369473998944649260) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 8191327228716233981974) (lf 53332690018337) (lf 53332690018337)) (lf 3277151))) (node (node (node (lf 9739988966106397196292) (lf 12886040640) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515697) (lf 7822338321638029361206) (lf 1515697) (lf 1515697)) (node (lf 48933703852101) (lf 1103512762401538096) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857051963562) (lf 7969849215037097885734) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957261) (lf 15435874315) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 8855473088855513284672) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 828755799051681800) (lf 16040845519) (lf 16040845519)) (node (lf 136356019617974) (lf 972881979022901310) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1253401) (lf 1035911484024733720) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 1026937269984608340) (lf 12953526455) (lf 12953526455)) (node (lf 103971162662587912732344344) (lf 7969876222341210996748) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3277089)) (node (node (lf 87045020344130017658339344) (lf 9150485875051465343020) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 1103478674856214536) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 792723697592205344) (lf 15504023779) (lf 15504023779)) (lf 900803497418096664)))) (node (node (node (node (lf 1138821) (lf 918828891043889196) (lf 1138821) (lf 1138821)) (node (lf 10773132750418740527108) (lf 126455380754476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571876035) (lf 1103478675795738646) (lf 125907571876035) (lf 125907571876035)) (node (lf 56631493189671) (lf 891820483057057824) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1663115) (lf 116557292945492) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 8486529194683838267446) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 1103512765085892696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 972878686393663536) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 810731501582188568) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 1008916274136924232) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 8191210127429340741640) (lf 14698569875) (lf 14698569875)) (lf 17248952545)) (node (node (lf 85232590957989897410068490) (lf 98966515908636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32438948806682) (lf 136353669906516) (lf 32438948806682) (lf 32438948806682)) (node (lf 51683154083914) (lf 828753600967917590) (lf 51683154083914) (lf 51683154083914)) (lf 3211583))) (node (node (node (lf 872488965) (lf 981883680853491723) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 918833285802065972) (lf 15369281669) (lf 15369281669)) (node (lf 8412634141899923931268) (lf 134704670638112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999717) (lf 855785095276511268) (lf 16711999717) (lf 16711999717))) (node (node (lf 7526974222789667537028) (lf 136348770959446) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 981886979388653626) (lf 1433647) (lf 1433647)) (node (lf 43985633099844) (lf 675614716265152520) (lf 43985633099844) (lf 43985633099844)) (node (lf 811059) (lf 1071961177267748926) (lf 811059) (lf 811059))) (node (node (lf 12147990661) (lf 8855301930079440338968) (lf 12147990661) (lf 12147990661)) (node (lf 12148170917) (lf 131954818023496) (lf 12148170917) (lf 12148170917)) (node (lf 52232775720983) (lf 6493929530858903093260) (lf 52232775720983) (lf 52232775720983)) (lf 3293449)) (node (node (lf 2147721242) (lf 116558702215196) (lf 2147721242) (lf 2147721242)) (node (lf 106115691405495) (lf 125358956118106) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393756454942) (lf 7969849206241004863510) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244363))) (node (node (node (lf 1105927) (lf 12214951990) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 9150666023434607001652) (lf 12282355879) (lf 12282355879)) (node (lf 927851487757353094) (lf 1103490771497566246) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040960203) (lf 8191327236412815376420) (lf 16040960203) (lf 16040960203))) (node (node (lf 1695883) (lf 15033491552) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 954868679890862144) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 6493992579054663139336) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 122058139484240) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 8412634115505134338072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 9150593979034708475980) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106505241) (lf 7969786150348663422988) (lf 48934106505241) (lf 48934106505241)) (lf 3227927)) (node (node (lf 10671579287) (lf 100067101294636) (lf 10671579287) (lf 10671579287)) (node (lf 4362469408) (lf 131956697071716) (lf 4362469408) (lf 4362469408)) (node (lf 53332622901280) (lf 828753601236353050) (lf 53332622901280) (lf 53332622901280)) (lf 3342703))) (node (node (node (lf 9740205143287027277830) (lf 109956934729739) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1400875) (lf 954863182332723254) (lf 1400875) (lf 1400875)) (node (lf 396360752573235268) (lf 134703731900490) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 1941677) (lf 891803991053746214) (lf 1941677) (lf 1941677))) (node (node (lf 3288604689) (lf 16644104312) (lf 3288604689) (lf 3288604689)) (node (lf 16174686383) (lf 136352327729216) (lf 16174686383) (lf 16174686383)) (node (lf 53331750395977) (lf 7231916385199915925512) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121139288) (lf 8781650082664010203198) (lf 8121139288) (lf 8121139288))) (node (node (lf 48930482233353) (lf 9150566928849641881624) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622839) (lf 14227783764) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493337) (lf 693636808134836246) (lf 123709622493337) (lf 123709622493337)) (lf 3162407)) (node (node (lf 1335331) (lf 9150503889449974857772) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 1103490769484300296) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 101166210138144) (lf 1892579) (lf 1892579)) (lf 981868290979348504))))) (node (node (node (node (node (lf 155653) (lf 1116976279532273688) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1103512759717183496) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 104465953177632) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 1035937874518523976) (lf 110511187435657) (lf 110511187435657)) (node (lf 102815948431523) (lf 116560447045686) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502125705) (lf 1103490773108179006) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676909) (lf 882806693443436586) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 8264843990133075312664) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 8486421118188385828936) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901283135817486237712) (lf 882806691161735176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17249018041) (lf 999906875724660804) (lf 17249018041) (lf 17249018041))) (node (node (lf 119307280507017) (lf 9150593950447406153752) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 8855446078252865290324) (lf 12416622745) (lf 12416622745)) (node (lf 123709622395033) (lf 792716001010778134) (lf 123709622395033) (lf 123709622395033)) (lf 3326247))) (node (node (node (lf 1204359) (lf 981879286095626284) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 9150422829054728552500) (lf 11611185315) (lf 11611185315)) (node (lf 125907840344261) (lf 1103473178505953306) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911075) (lf 972886377069330464) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017446539126980612) (lf 1080980467862077524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 126456051843126) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980291) (lf 828739306377019400) (lf 13758980291) (lf 13758980291)) (node (lf 7583957040) (lf 891809488611885104) (lf 7583957040) (lf 7583957040))) (node (node (lf 12147957907) (lf 7822239225953552613400) (lf 12147957907) (lf 12147957907)) (node (lf 12282388643) (lf 8412697192288196706376) (lf 12282388643) (lf 12282388643)) (node (lf 5906276434) (lf 8191237149027105013768) (lf 5906276434) (lf 5906276434)) (lf 3187075)) (node (node (lf 120409073885339) (lf 7379562406379015110684) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155454634) (lf 1080987063388209238) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245001371) (lf 8191147084731138834454) (lf 122610245001371) (lf 122610245001371)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 12080021515) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 954862082821095476) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 134702523777060) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712081637) (lf 999900283352629284) (lf 16712081637) (lf 16712081637))) (node (node (lf 385055) (lf 1117012563684425818) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 125356808634426) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 7305604282303086018568) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 999906881764573252) (lf 2007251) (lf 2007251))) (node (node (lf 954848893111255172) (lf 900803494129762328) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 531458844581576742) (lf 8855392030659290234956) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 4353854988144777773126) (lf 765688905285763084) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3260685)) (node (node (lf 1302559) (lf 9150593952646429409308) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 8855464099248444571744) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708908190) (lf 8191237156723686408214) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260753))) (node (node (node (lf 1122439) (lf 900825483422728203) (lf 1122439) (lf 1122439)) (node (lf 1450151) (lf 9150449851752004452406) (lf 1450151) (lf 1450151)) (node (lf 1646665) (lf 1103512761730449446) (lf 1646665) (lf 1646665)) (node (lf 16040878251) (lf 882806693175001126) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695903) (lf 1117018060974129252) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 119859653066816) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731143) (lf 7969732104954111623176) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7305793463174249873470) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615985504407) (lf 8412670144302153367576) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 125358016593996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 101164465651724) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 14966841503) (lf 9150449846254446313516) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231119024) (lf 1103458883646619656) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668568) (lf 972878684917268506) (lf 140752589668568) (lf 140752589668568)) (lf 105562176487435)))) (node (node (node (node (lf 155659) (lf 774704907143184412) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 11543429164) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1103478675124649996) (lf 46734412161093) (lf 46734412161093)) (node (lf 55531914428452) (lf 118759604551712) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 106507) (lf 13422878792) (lf 106507) (lf 106507)) (node (lf 12550791339) (lf 12214517814) (lf 12550791339) (lf 12550791339)) (node (lf 13490495625) (lf 1103500669115629636) (lf 13490495625) (lf 13490495625)) (node (lf 1648378493358686254) (lf 999900283755282474) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3422740499) (lf 85772107743256) (lf 3422740499) (lf 3422740499)) (node (lf 8855301943827497320592) (lf 954873077937373256) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839167571) (lf 972878683709308936) (lf 5839167571) (lf 5839167571)) (node (lf 2105589) (lf 8191327255104513048646) (lf 2105589) (lf 2105589))) (node (node (lf 119309428007049) (lf 9150620972045170425880) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622809) (lf 9150611997831264501844) (lf 16711622809) (lf 16711622809)) (node (lf 1008925627771322520) (lf 891795194289324054) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3309867))) (node (node (node (lf 1335435) (lf 1116987274648551468) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 7527172400960118521908) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 134701314785312) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 999917870841004064) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 14228185172) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 7379562422871689527354) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 5682272789415183171592) (lf 14698504387) (lf 14698504387)) (node (lf 16175194289) (lf 8781623053369664536624) (lf 16175194289) (lf 16175194289))) (node (node (lf 14295670931) (lf 9150404799263056248856) (lf 14295670931) (lf 14295670931)) (node (lf 6863008549520194945170) (lf 9150593976835685220424) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307530437) (lf 909801896888844296) (lf 119311307530437) (lf 119311307530437)) (lf 3318163)) (node (node (lf 6862900449933387776138) (lf 9150449837458353291292) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 15301640278) (lf 1564735) (lf 1564735)) (node (lf 122060489179290) (lf 909828289865531414) (lf 122060489179290) (lf 122060489179290)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 100064618528822) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 12080300084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 134701180911652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876169) (lf 882795692287361060) (lf 1876169) (lf 1876169))) (node (node (lf 1187979) (lf 1026943869403299936) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 136351925076026) (lf 7449468967) (lf 7449468967)) (node (lf 129756131049612) (lf 101164196823048) (lf 129756131049612) (lf 129756131049612)) (node (lf 2023603) (lf 972886383511928902) (lf 2023603) (lf 2023603))) (node (node (lf 954862087519273092) (lf 8486403077401597247512) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 105015777091735) (lf 1026932871938097228) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 7969732107153134878732) (lf 48934106603593) (lf 48934106603593)) (lf 3211535)) (node (node (lf 6375612447) (lf 9150666010240467468316) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299262110) (lf 126458870415456) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610177917086) (lf 972859988790345750) (lf 122610177917086) (lf 122610177917086)) (lf 3277145))) (node (node (node (lf 1122313) (lf 1116998269764829248) (lf 1122313) (lf 1122313)) (node (lf 1450149) (lf 8486403093894271664182) (lf 1450149) (lf 1450149)) (node (lf 48933703852103) (lf 1103490772168654896) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857723248810) (lf 972878685722574886) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1140957193) (lf 15301959780) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 8486529200181396406336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714443) (lf 747672310303211528) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 891817185193279550) (lf 16712130791) (lf 16712130791))) (node (node (lf 819738705199775878) (lf 116558433779736) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639157) (lf 136353133035596) (lf 12416639157) (lf 12416639157)) (node (lf 53332287234073) (lf 7453340366678639755276) (lf 53332287234073) (lf 53332287234073)) (lf 3178785)) (node (node (lf 53328528777241) (lf 900814489246040108) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 1103472077786349576) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 972862187813601306) (lf 6913040483) (lf 6913040483)) (lf 702645114081869848)))) (node (node (node (node (lf 548899) (lf 10470121500) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 134700240994326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 104458973855776) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155211) (lf 1117004867103031372) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 8855446061760190873654) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 134703731048522) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 882806693846089776) (lf 16040911055) (lf 16040911055))) (node (node (lf 1466515) (lf 9150359763266782461976) (lf 1466515) (lf 1466515)) (node (lf 3557187603) (lf 9150539933640156676168) (lf 3557187603) (lf 3557187603)) (node (lf 14295916739) (lf 7305766411889671651336) (lf 14295916739) (lf 14295916739)) (node (lf 17249018097) (lf 999917870841004112) (lf 17249018097) (lf 17249018097))) (node (node (lf 85231410240267290920763402) (lf 136349643374616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34088820293674) (lf 126458065109076) (lf 34088820293674) (lf 34088820293674)) (node (lf 9150593986187708924056) (lf 6493992586751244533782) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3260721))) (node (node (node (lf 1597603) (lf 918833285130780683) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 8855337974269622157364) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182341) (lf 134703462531104) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 7969759141945038684196) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552835717) (lf 125351037157387) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 7822338323837052616762) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388921869) (lf 7010438362724686807048) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 104465953325118) (lf 974931) (lf 974931))) (node (node (lf 12147957893) (lf 7822284261949826400280) (lf 12147957893) (lf 12147957893)) (node (lf 3557179428) (lf 9150620998433449492552) (lf 3557179428) (lf 3557179428)) (node (lf 1098997070630109380) (lf 8191327221019652587528) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3211529)) (node (node (lf 8043618172539877081226) (lf 9150485866255372320796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96111964126363120197550110) (lf 16107044950) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034775) (lf 1071957876451164182) (lf 53332690034775) (lf 53332690034775)) (lf 3342663))) (node (node (node (lf 1351813) (lf 1035927978913873974) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 125356405981236) (lf 11745419427) (lf 11745419427)) (node (lf 113812943986883) (lf 134702523793446) (lf 113812943986883) (lf 113812943986883)) (node (lf 2040009) (lf 8191246171619522560036) (lf 2040009) (lf 2040009))) (node (node (lf 1695889) (lf 1117015861950873696) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 7822338327135587500096) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 972852292208558088) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 972888582535184458) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 30238650343447) (lf 7822338305145354944536) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 119860458373196) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 8191120057635816423436) (lf 66526963769431) (lf 66526963769431)) (lf 3326223)) (node (node (lf 4228112407) (lf 7822239236948668891180) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 9150621013826612281444) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 747682203089240090) (lf 53332689952801) (lf 53332689952801)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 954873081225707592) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450121) (lf 8486421108292781178934) (lf 1450121) (lf 1450121)) (node (lf 44535120437257) (lf 134702926594110) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974509) (lf 8191210143922015158310) (lf 1974509) (lf 1974509))) (node (node (lf 2214731785) (lf 15436177510) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 9150620994035402981440) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978770998051014) (lf 7231889363602151653384) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2039929) (lf 999903577189777470) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 1080947480969527320) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719513) (lf 1035944469373567060) (lf 106115288719513) (lf 106115288719513)) (node (lf 103972048137830297584074776) (lf 7969885229540465754124) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3326241)) (node (node (lf 87046200935750735069642768) (lf 109962706092076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 134702523547656) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 101166075904032) (lf 1876195) (lf 1876195)) (lf 918817895927611416)))) (node (node (node (node (lf 1204357) (lf 918828887084204043) (lf 1204357) (lf 1204357)) (node (lf 10773348927599370608674) (lf 9150666019036560490540) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111747289283) (lf 134702523662358) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 107757508788256) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 116557561380948) (lf 1155085) (lf 1155085)) (node (lf 26391299309604) (lf 8855464076158700388406) (lf 26391299309604) (lf 26391299309604)) (node (lf 113813212455107) (lf 630578716770140168) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856716849) (lf 999900284157935664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 8412526029114077249560) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 1026930672914841672) (lf 12550840499) (lf 12550840499)) (node (lf 981901281160872082) (lf 7305793433487435923464) (lf 981901281160872082) (lf 981901281160872082)) (lf 17248952513)) (node (node (lf 102815008792731) (lf 7084369465202851627036) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 1117012562409111638) (lf 105015911276715) (lf 105015911276715)) (node (lf 51683154083866) (lf 747680006884605974) (lf 51683154083866) (lf 51683154083866)) (lf 3277119))) (node (node (node (lf 2483101701) (lf 1008905279020367883) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 8486421107193269551156) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 134705073340448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 882806693040783396) (lf 1892581) (lf 1892581))) (node (node (lf 7527046280383705464964) (lf 1106006) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1116994970223034426) (lf 3288719403) (lf 3288719403)) (node (lf 43985633099788) (lf 7969669054559328321544) (lf 43985633099788) (lf 43985633099788)) (node (lf 679987) (lf 891820490707484740) (lf 679987) (lf 679987))) (node (node (lf 14295474309) (lf 9150449835259330035736) (lf 14295474309) (lf 14295474309)) (node (lf 12416622757) (lf 136352864600136) (lf 12416622757) (lf 12416622757)) (node (lf 48934106488855) (lf 828744804203675660) (lf 48934106488855) (lf 48934106488855)) (lf 3326217)) (node (node (lf 17594132414476) (lf 1116978477548617756) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691405487) (lf 9150621008329054142554) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913153249393488019486) (lf 8191210135125922136086) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3342667))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 131953475846196) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 1103492970520854566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960171) (lf 828755801064947750) (lf 16040960171) (lf 16040960171))) (node (node (lf 1302663) (lf 15033171979) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 9150539929242110165056) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 828752500516749320) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 130854232637520) (lf 2007221) (lf 2007221))) (node (node (lf 84023517438318590189256710) (lf 8855355973274968883224) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 123158993305676) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882073) (lf 855785093665898508) (lf 66526426882073) (lf 66526426882073)) (lf 3277079)) (node (node (lf 12819095707) (lf 9150422824656682041388) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744825) (lf 136354743648356) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332220182560) (lf 8191120065332397817882) (lf 53332220182560) (lf 53332220182560)) (lf 3252619))) (node (node (node (lf 9731907717) (lf 1008916276754251848) (lf 9731907717) (lf 9731907717)) (node (lf 90067113590792198824411146) (lf 8265096208204882935862) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 16443179088) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177957) (lf 7969885243834116915238) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 16643981323) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 7822338331533634011208) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418185) (lf 7305703361494888349704) (lf 62127843418185) (lf 62127843418185)) (node (lf 991320) (lf 891820483728162884) (lf 991320) (lf 991320))) (node (node (lf 48380659310600) (lf 119856968712216) (lf 48380659310600) (lf 48380659310600)) (node (lf 136901614297241) (lf 8486484175180238897236) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762026697) (lf 6125012669280108625942) (lf 136903762026697) (lf 136903762026697)) (lf 3211559)) (node (node (lf 2617548835) (lf 954857684774584364) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1103492968507588616) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 91264834125856) (lf 15504007363) (lf 15504007363)) (lf 1008889888475185176))))) (node (node (node (node (node (lf 286725) (lf 1116976279800709144) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 116559775957036) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 134699569905676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 55531981545509) (lf 107764488110112) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 13490069641) (lf 1080973870792310856) (lf 13490069641) (lf 13490069641)) (node (lf 11611234467) (lf 1008906378532274230) (lf 11611234467) (lf 11611234467)) (node (lf 13490512009) (lf 134702925742142) (lf 13490512009) (lf 13490512009)) (node (lf 15906480301) (lf 891813892698193962) (lf 15906480301) (lf 15906480301))) (node (node (lf 96766755176584) (lf 8412417942723020161048) (lf 96766755176584) (lf 96766755176584)) (node (lf 12953460881) (lf 8855355999663247949896) (lf 12953460881) (lf 12953460881)) (node (lf 101553901350691461298487312) (lf 891813890416492552) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 141303956054201) (lf 8191327254005001420868) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 119309428007063) (lf 123155503644696) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622837) (lf 9150593983432754987092) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930329) (lf 101165136347158) (lf 136904298930329) (lf 136904298930329)) (lf 3162411))) (node (node (node (lf 1335431) (lf 1008900880973791243) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 7379562419573154644020) (lf 12148056227) (lf 12148056227)) (node (lf 112713432342661) (lf 134702523695130) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007367) (lf 999907975236206624) (lf 15504007367) (lf 15504007367))) (node (node (lf 81000834017453136398098442) (lf 1117009264881107028) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 9150666024534118629430) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 7305541231908302716936) (lf 14698520779) (lf 14698520779)) (node (lf 16175194349) (lf 7969885249331675054128) (lf 16175194349) (lf 16175194349))) (node (node (lf 14295441555) (lf 819738700836945944) (lf 14295441555) (lf 14295441555)) (node (lf 12282388627) (lf 119860189937736) (lf 12282388627) (lf 12282388627)) (node (lf 48384216547396) (lf 891787498379329544) (lf 48384216547396) (lf 48384216547396)) (lf 3195139)) (node (node (lf 102815008776339) (lf 864776896133988380) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466155454618) (lf 1117015860944044118) (lf 104466155454618) (lf 104466155454618)) (node (lf 120410684874907) (lf 855785094336987158) (lf 120410684874907) (lf 120410684874907)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 900819990092513334) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137507) (lf 116560312827956) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630151028807) (lf 1103486373316771876) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974501) (lf 7969849213937586257956) (lf 1974501) (lf 1974501))) (node (node (lf 647199) (lf 14630838362) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 9150620990736868098106) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 693629114774667272) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 1071964475802632260) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519273106) (lf 8043681219631762702360) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 531458844581576726) (lf 9150539935839179931724) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 4353854988144777773078) (lf 101164465258508) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3293453)) (node (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309471) (lf 9150612004428334268512) (lf 105015911309471) (lf 105015911309471)) (node (lf 123160269373598) (lf 891795194960723990) (lf 123160269373598) (lf 123160269373598)) (lf 3293521))) (node (node (node (lf 1237127) (lf 918839886160166976) (lf 1237127) (lf 1237127)) (node (lf 1515687) (lf 105565330604086) (lf 1515687) (lf 1515687)) (node (lf 44535120453701) (lf 134702523826218) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040681643) (lf 891813892429758502) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695919) (lf 1117018061242564708) (lf 1695919) (lf 1695919)) (node (lf 62126769446959) (lf 8412724209487914467392) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449862223) (lf 828753600028393480) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 882809985938522174) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 8486457120597125791768) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 9150621000632472748108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 972878683977744396) (lf 48933972287513) (lf 48933972287513)) (lf 3244315)) (node (node (lf 999903581552459926) (lf 105564659515436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 1103464381204840456) (lf 140750441922744) (lf 140750441922744)) (node (lf 17181712606) (lf 999900282681540634) (lf 17181712606) (lf 17181712606)) (lf 9060401163)))) (node (node (node (node (lf 548875) (lf 819740903416971292) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 9150566939844758159404) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 134702523580428) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778552356) (lf 122058139484192) (lf 6778552356) (lf 6778552356))) (node (node (lf 221195) (lf 112159246434380) (lf 221195) (lf 221195)) (node (lf 12550758563) (lf 8855419040162426601526) (lf 12550758563) (lf 12550758563)) (node (lf 14564270217) (lf 1103492972668338246) (lf 14564270217) (lf 14564270217)) (node (lf 16175194343) (lf 8191210146121038413866) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570224147) (lf 7379472332187444281368) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 8265096218100487585864) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 999900281473581064) (lf 6107603027) (lf 6107603027)) (node (lf 2105581) (lf 8781623065464292442182) (lf 2105581) (lf 2105581))) (node (node (lf 972878684850667656) (lf 126454038577176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9150449853405433594008) (lf 125358553464916) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1117015867454554264) (lf 972859988789952534) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3178801))) (node (node (node (lf 1597579) (lf 11543085067) (lf 1597579) (lf 1597579)) (node (lf 125906229436579) (lf 7822320306140008218676) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 134701583253536) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781959) (lf 1071975465952673824) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552868493) (lf 119856096297046) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 9150449853951027707962) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043708269824413548682) (lf 675614713043927048) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 141303419363505) (lf 882809992917844030) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537345157) (lf 100065759117336) (lf 10537345157) (lf 10537345157)) (node (lf 1482805) (lf 123158724870216) (lf 1482805) (lf 1482805)) (node (lf 14564368595) (lf 972852292208951304) (lf 14564368595) (lf 14564368595)) (lf 3326211)) (node (node (lf 8043492070650799079562) (lf 105563585773596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 1117019159478976598) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410617757850) (lf 101165136740374) (lf 120410617757850) (lf 120410617757850)) (lf 3227975))) (node (node (node (lf 1155205) (lf 100064886964278) (lf 1155205) (lf 1155205)) (node (lf 10847144912192639614982) (lf 119858847760436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217785703672605851654) (lf 1103503965503078436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081609) (lf 7969876235535350530084) (lf 16712081609) (lf 16712081609))) (node (node (lf 1187975) (lf 1026943867054456843) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 7822320312737077985344) (lf 7449600047) (lf 7449600047)) (node (lf 1062962225558880396) (lf 882780298318970888) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 999907981276201030) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 8855337958876459368472) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 1117004865827684428) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882133) (lf 828753600296828940) (lf 66526426882133) (lf 66526426882133)) (lf 3244303)) (node (node (lf 2080595991) (lf 136349911810076) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 9150666047623862812768) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 999881586957221910) (lf 1843297) (lf 1843297)) (lf 3162463))) (node (node (node (lf 40133852209157) (lf 12886007872) (lf 40133852209157) (lf 40133852209157)) (node (lf 1515685) (lf 9150485880549023481910) (lf 1515685) (lf 1515685)) (node (lf 44535120453641) (lf 134701986218032) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857723052202) (lf 999900283486847014) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 2214731789) (lf 1117019160485757030) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 9150611986836148224064) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966972615) (lf 7969741112153366380552) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 7969885257028256448574) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003801809030) (lf 1008889885857857560) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 101717107974297) (lf 981901273039814740) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526963769369) (lf 7969849200743446724620) (lf 66526963769369) (lf 66526963769369)) (lf 3211553)) (node (node (lf 53330676293661) (lf 8265042159511796252716) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 1103473177297993736) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 8191327230915257237530) (lf 6778806339) (lf 6778806339)) (lf 774702708119928856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749699509993516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 9150611975841031946284) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342723) (lf 1103472078725873686) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074083391570215076) (lf 972881979022753824) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1269899) (lf 13691314252) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 9150593966940080570422) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 134704670638160) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911023) (lf 891813893100847152) (lf 16040911023) (lf 16040911023))) (node (node (lf 1728659) (lf 94568200896536) (lf 1728659) (lf 1728659)) (node (lf 3959873587) (lf 116561655005256) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 855758701360300040) (lf 14295916691) (lf 14295916691)) (node (lf 17249018081) (lf 1071975465952673872) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590831888008332066826) (lf 9150359765465805717532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34088820293658) (lf 9150666041026793046100) (lf 34088820293658) (lf 34088820293658)) (node (lf 1794139) (lf 828752501456273430) (lf 1794139) (lf 1794139)) (lf 3309873))) (node (node (node (lf 7158066364012550996100) (lf 954862082686615563) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 9150485879449511854132) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167502018) (lf 134703730999328) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 828759099465662500) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 126452897726550) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 9150503897146556252218) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 7231799291609604079624) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 972881985465417790) (lf 974899) (lf 974899))) (node (node (lf 14295441541) (lf 864774697110732824) (lf 14295441541) (lf 14295441541)) (node (lf 434212) (lf 126457259802696) (lf 434212) (lf 434212)) (node (lf 48934106587207) (lf 6051207673089068548108) (lf 48934106587207) (lf 48934106587207)) (lf 3227913)) (node (node (lf 1286173) (lf 8855392004271011168284) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 16643981398) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52232909938767) (lf 7231979443291280621590) (lf 52232909938767) (lf 52232909938767)) (lf 3162443))) (node (node (node (lf 1613957) (lf 1116992772206690358) (lf 1613957) (lf 1613957)) (node (lf 12282290339) (lf 9150620987438333214772) (lf 12282290339) (lf 12282290339)) (node (lf 127007083520195) (lf 1103486373450989606) (lf 127007083520195) (lf 127007083520195)) (node (lf 1117024664420122824) (lf 972867685371740196) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1302667) (lf 1117015862219309152) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 8486421113790339317824) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 999873890375434248) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 999910180299456586) (lf 2040053) (lf 2040053))) (node (node (lf 47832447000599) (lf 918817892639277080) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 8412724216084984234060) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 828759097855049740) (lf 53332287348761) (lf 53332287348761)) (lf 3162391)) (node (node (lf 6375596055) (lf 8855256905078282829868) (lf 6375596055) (lf 6375596055)) (node (lf 4362584112) (lf 126459138850916) (lf 4362584112) (lf 4362584112)) (node (lf 53332287299617) (lf 855768595756744730) (lf 53332287299617) (lf 53332287299617)) (lf 3342687))) (node (node (node (lf 9740205138888510980100) (lf 954873077803057163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515657) (lf 8855355989767643299894) (lf 1515657) (lf 1515657)) (node (lf 48933166948361) (lf 134703329247300) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 882796791798988838) (lf 1941733) (lf 1941733))) (node (node (lf 3288473609) (lf 16107233392) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 126456722931776) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434569) (lf 765686708812726280) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121139288) (lf 8191327250706466537534) (lf 8121139288) (lf 8121139288))) (node (node (lf 48930482233367) (lf 1116976278525362200) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184567) (lf 1080980466318360660) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622493385) (lf 972854491232206860) (lf 123709622493385) (lf 123709622493385)) (lf 3195173)) (node (node (lf 87046201075363972919820304) (lf 918828887755554860) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 1103486371437723656) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 999889283538255904) (lf 15369789635) (lf 15369789635)) (lf 954846692946640920)))) (node (node (node (node (lf 1335429) (lf 954857684640038923) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 136350985551916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 134700241387542) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427854647335) (lf 972885277557686304) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 42334217805837) (lf 1008922873824018516) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299309580) (lf 9150611981338590085174) (lf 26391299309580) (lf 26391299309580)) (node (lf 120410416455883) (lf 6051162634893771505672) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584202832) (lf 7969849220534656024624) (lf 7584202832) (lf 7584202832))) (node (node (lf 12013756563) (lf 9150395792063801491480) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 1117002666804428872) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 7453367386077380771848) (lf 1744981) (lf 1744981)) (lf 17248821441)) (node (node (lf 120407194837147) (lf 100066027552796) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 14630469718) (lf 105015911276699) (lf 105015911276699)) (node (lf 51683154018330) (lf 7969741119849947774998) (lf 51683154018330) (lf 51683154018330)) (lf 3309887))) (node (node (node (lf 4630585349) (lf 1026919677798285323) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 8855355988668131672116) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 134706147213344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974503) (lf 891813892295540772) (lf 1974503) (lf 1974503))) (node (node (lf 7527046286980976582794) (lf 704523) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 12482953274) (lf 3288719399) (lf 3288719399)) (node (lf 42336164282380) (lf 8191029983444245594120) (lf 42336164282380) (lf 42336164282380)) (node (lf 64877763379250) (lf 909834889216999492) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14295670941) (lf 105563317338136) (lf 14295670941) (lf 14295670941)) (node (lf 1098979476296319140) (lf 954875276960628812) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 47834326425623) (lf 6272586616372495335436) (lf 47834326425623) (lf 47834326425623)) (lf 3178765)) (node (node (lf 2147721228) (lf 119857237147676) (lf 2147721228) (lf 2147721228)) (node (lf 106115691405471) (lf 126458467762266) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195727) (lf 7305793441184017317910) (lf 123710025195727) (lf 123710025195727)) (lf 3178833))) (node (node (node (lf 188423) (lf 12482723851) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 136351522422836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035937878814244998) (lf 134701315129382) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906660523) (lf 828759099599880230) (lf 15906660523) (lf 15906660523))) (node (node (lf 1433735) (lf 15033524320) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 116561118134336) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 7231862342004387381256) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 999917876880851032) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279848181766) (lf 9150503878454858579992) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7010591510958326464662) (lf 8486529206778466173004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 882806691430170636) (lf 53332287332425) (lf 53332287332425)) (lf 3293463)) (node (node (lf 14966579355) (lf 102266124582956) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 9150666050922397696102) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490649) (lf 855785094605422618) (lf 141302345490649) (lf 141302345490649)) (lf 3187075))) (node (node (node (lf 10268778629) (lf 1008916274136809483) (lf 10268778629) (lf 10268778629)) (node (lf 10994466657705893576714) (lf 8486457137089800208438) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490512069) (lf 134704671424600) (lf 13490512069) (lf 13490512069)) (node (lf 16175177933) (lf 972868784883367974) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 16644137080) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 8043699260418551283784) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 792708306576998408) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130777) (lf 7969885260326791331908) (lf 16712130777) (lf 16712130777))) (node (node (lf 10268893321) (lf 8412724187497681911832) (lf 10268893321) (lf 10268893321)) (node (lf 12953526453) (lf 119860995244116) (lf 12953526453) (lf 12953526453)) (node (lf 119311307448473) (lf 828747003898052630) (lf 119311307448473) (lf 119311307448473)) (lf 3227943)) (node (node (lf 2885984291) (lf 8265096202707324796972) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 134699301863432) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 972868784883023904) (lf 15504007331) (lf 15504007331)) (lf 1026904284635267083))))))
set_option maxRecDepth 524288 in
private def p33699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f323b9c7d90ee51c9e3f087268eef1f843d2472f8fc21dda00bc72f002d1ca639480168e4f1c9c00b47238e46005a825c0f500ba412a1dac39303a20b1c1da4f9180c23e427d3c10b00be3e9a7b0c0991ec112be04d84ae8183025406040bd812a02f212fc06904bd0a4604c829084170264105445d80d611720b4c06702d105c603381708117019404540bb812a02ea05cc095017102fe04a80be82d7019c0b546178db2185a29ac6db0a690cfe36e833e8e171b5c3854f2d812e3cb20d7c097035d06b604b81ac8367025c0d9445f80d6117a230c06b08c13fb60c08fec9e8f1b747a34f4387fa3d0a78fc0691e3d1e1e3c3827ea0a70604823505182f607d2827c173208d41362fb8406a0973fac039407b8bae11e403d50498c0200da823c11102db019c0b6416f80ce05ba822c68705653fde16080fb07aa0baa7f3c68709911d2e0e8806106863f9a065c0cb09b217543a587df0eda1efc0fc82e90a0d16de2db8ff70771118e0358462a0870a6c10d504188ca1c242c9503f81aa172a3eac67b05691e7e3ea879e9b5b39a41a18dac8f7b1e843de47638fbe1d8a3c1c08d01e20a6c02080a08e57005c3958782a07b00cc21f503b86261afa81cc4ef0c7140de14d80f11f1d0936030824c819703fc26c80ca8ea31d44065503580ca04440bf816aa06716142f450319f560292817c2f901d140b617d80e8a0571a7428250298f561cca813c05d01261cc4809502586f20d827d7cfaf01953e461628f90a0471eb43dcc7e10f71408618280e89f63032c7d8815ca03f0d641e8501d88ea140a03dc07b1f9207e280dc3d513491d7e1a1875ea03313cc2e6501780760292809c4d500ba0fcc809501580ba404e237844e8eab1d54065501181961d2c3ef873300ed403e02e817502b93cde2ea8f36a01b1cdc3e14fdf82ea3f7a805c74b019540261ea859915c9401e7c9824c9fef3fdc0654ffd80ba3ff2802c7370f25400e0ba900181ea3ffe02e807a9ffb00f40394ffb82ea03d415f875e9ff301747c54fb787aa0bc27cdc5d50a111d7e02e875f0faa1e0c1258011000e3e6a3afc05d0e761d7c7db4faf9f5e09427fbc7510f3b1f643ce4f9d81963e740fc4ff585a63f4a7f9c75b0ecd3e8600b80cb1f421c9a3c6c7d50f193fc60888fef80ce078c0b547a78fba1e9a7f6c1111f9d1ed63d087b49f573eac065474d8e9a032a79bc0cb0a123cdc3a54feb9f9207ca7f4c7370e853f9e085815a84fb0e4c13e4fe58a2216d42ce4fe385a60f327f0c09104f93f7e02e80f5039207cc0ad8fdd8eb61dc27edc7c90f421d227e0c78d0faa1d1a155c09502060aac7e0472d8e5a1f22395c7d50e553f662878fd78ad214923a9c75301953d4e18983328f0f1e1c7a982ea9fab0c4c1cd4fd383ba0f427e8c4f30b911dee080877a9f0f034406b8f869f9f019c0f0834d02d13f3618983308f1309fc0658fa10f113f2e3ef87868eff1f743bf4fc98ee21cde3ee87369f8f05d40f94fc580be032c7d881609f8703941e847918f121e4417647418fc21d027c6cf8d05d93f0602880b89f73024403082031f7209fc7dfc77d1f7b1f843c44faf9f5e1dfa7d5c74b0fbe1cfa3d9c0f105360bb23bdc095008e02e2398c7b50e5b032c39887548e4b1dec3c187250e5a1ccc3d98faa8e9f1d3c0654fab9f5601da3d7c7dd0f5d3eee3c187d50f653ee6101824c9f5b042c7d64fb780e600140ad4fb581420bac7d9c7410f231f843c84fad9f5a032a3adc7dd0eb53ec63ad8faf8fba1d3a7d6c7511e96056a3cbc72d0f2d3eae004844e8eaf1f7c3ab4fa980be00f407a81751f1701cc0658f8b0e651da63ec87689f2f3e5c3bd4fa7839e056a7d2c7df0ef51d963f087648f571f7c3d54fa3832e032c3b28fa18fc21d327cfc76d03e93e767c5876c8363025c0d8475d8eba1f643c04f9b82b601cc7ccc7571f2f1f7c3994f958e5a1e0a7c9c78301961cb43a941b5812e06d27c8c203049506d608c81b49f1f0bac7c6c0cb0f1e3e2e3ef874a9f1309b41f54f87809e02e27c2c09703693e0e27785cc87971b8437c43c98796038c1e44f8181ca0f327bfc6db084614d27bec30707d53dee041818e9ef307b42ed4f77815a13427bac6e10ded3dce0c981ba9ee30b8c1eb46fb8aaa1bea7b7c50d0a49151637384490a893db60f283cd1ed7039c2e54f698dde1b5c38c83770e153d9e104803687b307bc1ec4f658d4e1c4a2a3c6eb0aae055c2a34f638d861c4a7b0c2d905213d7e33c84a709913d762a68f5b8a1a148a751c01d006610e26b9cd7305363a8a2e3c3fd0b8d3d6636e837f067d3d5e08881429eab1dec7a9c7df0f1d3d4606880d50b893d3e27781e30b89116e035845a9e9b1ec47a5c7d90eb93d26313862f0da93d1e18e833e9e8b036c07080368413081c10486d49e8701ac274845a9e8313cc0744f3f822e147279ec4d50a0d1f3e3ef87ce9e7704440a24f398a061eac79bc7df0f7d3cd6092822b006d3cce16a86988b8f026c27484ae8b871c7c38942418b8e03942e1422f848208bc01b420b84160a42798c6870e253cbe371855d0df53cb609081ae9e573cac5c2854f17493cae2aa856116ed3ca637286fa9e4f145428b80369e4b1adc1984f2385d21a92790c317075e0e5278fc20b05ae097a78ec5b50a22166a78dc2e905393c6627e850116b5) (ReplayFast.packedGroup 6 0x46bc8db51c1842e3f328dfc09b012a13328dec09b012e46e28ddc50d0aa214928dcc5130b5d46de015801b07120dfc0a146258c4a1b52439c1931bbd216e42d83af10e546c618b91b0a36b08c415b51b38dba1c4a8d8c193072d37ae6f58e17037235ba8d7c095235b025c0e151ab8056035c0b851a98a1e1492398c7310899469e02980bca34b083c10886d4a347024415e87528e4701840fe87229c27042c7d84de99c2606e46f451a18126137c3eb4c9d81e203ec64e519f83fa086a8cec04f233935b625984b91ad9467608182a50179466e0ee83a10359466676184751db1465e2788460a32b08141485193806645ec7938144a323012c045518f8822183a8c6c2e907ad4416882844ca31719cc33c84ae802f1ef400b5189807612d405151878b3212526e1c47908ea370a8c2c055029118de31b825e832b073c0858194a307026416c80e8a30319e4336517f823e3e128bec7270e693ec602f8fb0a2f717f437886d4a2f30af40ff829504fd45de34e82f0a2eb076c08c8170a29f13a48a751738dde0dc43855171875a09ec1d2516f855a040c05e516d87760c8c1d2516b85a60f428b4c4f31e65459e25685b0a2cb14342a58524a2c717b435f51618bda182a8afc2fd07d54576118833ea2b71c64389414d822606b20a3c14d003a051a8acc5131efd455e16c83cea2ab144c29a51538cea1c4a8a8c4f30d31453e1fe845ca29b1c54389514b811a0244220c217054110de21b80210881452602984c307ee10e28a3c6d10c2d451618e83aaa2870c241f151418e361c4a89fc71b0bd144f62178616a2770a241d551398bea19aa89bc4a70b5144d60d285aa87371af41cd51338e3a0c241f5513185b20f32897c5250d6a1bda896c4090c1144ae2fc85f7006d408628985a885ef0bdc810512985d20a7a893c54f0ded449611c833ea2470a2433651218db21c4a88fc6e30ded447636d8712a2370a241d251178126023488b51198dbe1bda88bc4ff097906f6047808d03de06f288ac50f0b413f4e16c83a11fa5138604984e10fad444e1fa847d08b5444602980ba87730e4c1dc510f8e821eb26acc0f901da03dc6ac510d889e442e8148076a21317ec3355107807e11ac2279105a05201d2881c047017544060ed8119035943fe34384cea1fb168c79650fb81aa17ec83e50f98b0a178a857c0a1215e07d287bc11f063a06b287ac18102d143ce0ea834302b543c6079804309720292851c677214543be0d681b1024216a23c8c29503fe1e42876c4f1080d43ae0f0816aa09300f403b4eb38c06412231ac5970b8918ce0198115022e118c31986350da936b620083ff0da91d2e1a1874b0eba092a3cecdad1d650ed63ce83b4a1d3143c2cd50e78b6a07d2872c1fd1ffa438e7cb824aa1c30c6c19f50df890a022a86ec4d90fad436e01d84750972436603a90d79fd2028a86ac7c90a11434e0c08142a1a319e433850cf8bda1832866c0ed007601ca865c67f0e250a061c982c70ec63f2c86580110501432e1c981d1032943261e683cf218f0c8c1d550c58d020ada861c3bf01d143060f28f40a17f05140a68115067d42f634c90bb8bf619c285cc5d70a0542de1f7844ca16b1a4407450b3822205c2858c03308b542be3a0876ea15b416c21e50ab807606e482550a989e641f2853c4ef08c53d061708f40a14b13bc23050a38bea19c2850c6750ce1427e7ff900d0a0542760f09026a13711e42eb8fff21333f240fa509787ea4256277845aa0bb0a6482e50938972028a848c5d703e9423e06980d107990abe1578712a11b0f74389508b87ea116a844c0350875421e38485909fbb174c29d81f51fba0572842c54102c13e7e3eb8f9ea10700c412150818252089c01b507f836e052a83ec2e10d3141ee1fa84628413082412150798e6e01da83bc3f508b941d636e86d7071d41ce1f7844ea0e319ec159506f83c205ba3c8c2bd0f2209fa836c2e1079941ae1fa847f087941a63df8502a0cf19e438950658c2a10f2831c7371ffd41861fa843ca0bf0f741e4505d808207fc0508fc104fd1e1e048829503fe1e1a82dc3fb07f21b5282cc1d30fad415e0398f991f4d415617083cea06f0c441985031857e3ed6078804105363ed225dc40f09fa12ea813c11102d50d9e0ba8fa686bf0d7c3668366a03b0a4c25880bca02f09447ddcfbb089d032e07f80ca80f7017403d4787857a1e1a7dac08d1f6940560469036a01f0234818500780c2401a7d7c0611f5d402e26e90268e4b018c3924fa983923ea279ac1351e6909f6048827c9ff703e480e4f9b89b23e6a7dbc2c11f6d3ee60e4900e8fc307247fd47df89ae40523eec08d202d1f6e1628fb880ef017403b407380ba01ca03cc05d00f101d602e8074832b023c0ca424b80c2092a052c08d014909fe048827e832f023c0cb419b811e066a227c063089d028604680a0892f024c24b444d80c61132229c06308a5114603184508333023c0cc424f80c2093a129c06104a50946030825082c3017c0b0415d80be05720afc05f02bd056e02f815a892b024c24a449981261262051c08d0145029e04680a68fb313fc25d428181220a0224dc09309351ca63ee87288ef31f743bc47d78fbe402a391c7df0e451ede3ef87b68f431e843ed47d38f421f5a3e4c7a10f911ea63d087a88f9b1f643e947a58fb2)) (q (ReplayFast.packedGroup 6 0x342a452c8d302aa119445247fd88ca00a400c87fd0a6648d23fec46b08de11940358067244637040c587fd02ea48b2469c89f0c3e055446a88d308e248e2469c89f0c3e055446a806700ca48dc65e922f1161228622488b0913f187c0aa88d500d6019445088d3113e15947098cfb9a523bfc23a8f0891a7234c2a4861f02aa48ea469c8a101c2037403592371e1a33ec29a48a18c3e1fa406e806b00ce019491e88a10a66482491b8d291d9a372413780f9247e09cc75382bf1c4a363c0e487e11f521ff43af834109b60e2477790551e1d22860aa88d508ca038406f806b0052006444f843d0aca228476686470c7a09cc4698ea70d3a1a64787523d8c3e055491e46b78d6e0cca91bc61f02aa48dc46a523d91aa11940358ecb11c248f2904c06b00d239f49048e7aa47f394c23c8e50a47b48dc784523b91aa48e688f88b0a46f156445852358c7a10f2919c1770a7a1fe2918d2110e2548be2a186f691671ec43d78f4b0e9e00340ae461f8b9e22ca30dc025003246cc0a4410f857e016c3a691fb0e4e187c30d810d021e1afa916c15511c23872915c2cb0ebd48a61398ea8a4331c7438948b39166055490c85d89bab07246ea52279b5205d470352259b6205d470652239d96483e2358ec0a0cb00a400c9064916711940aa806b00ca22cc9078d0708f2485476692218a66162a90bc6fd1009483e07080dd242e11e4910818b241d488690b847908ca055407080dd0b26483e2e5920ea43f05d470d521d894e19aa90cc56b0aa622e290bc8b300ca01ac9098d2aa40b16942e4517d8d0e02dc2684cfb8a26171266fc65704e609bc30c8cfb19be44360fe91fa9c2711940aa858a91c3062c2998594916711bc236846502aa038406e80650b9634d468788a58316164a450c4650b15221e1f984949103073c70948638a1e148a407c2170c1d200e90a8d068fc745f403a4545802a001c8864155901e218c3f181550b02200a0aac64b0c82218c32a854902aa220447088b30a8a22820aac655110e055444392050ca22292902c8630a922336208852a910f1f8c43186550a92221c43e889f119a10447ad88b0910f1954280887590ea459443c48038caa194440187f2901f05cc443880f10c5221e43187090fc6038406e857d0b962234902806508de343a0aac651110d05460aa81511f41485623784751d79484601480190c2610f2431d2150fc6218c909920f80d6019469a846f1e19363e035806708de37240ba8e2490071ff4280880290c71954908921500ce1fcc907838b06f6218c4238d8f02ae21e2908d215071a4842124cffd0e6609243eb52158fc648541c692130caa486490b84791119486643c846d2409485632a921ca20f0fbc883520980d601a4032846d08f233aa3f1d215071a1f8a802d00505d91f8e9049219242a01ac034806700ca1954139826f0c8248746978dcd1cfe3c2472b8e291d5205d443182bf0fc620042238fa8a43b487490f88b10ada21e290fc5570ab621f290ec7fd0fe6154c3fc521b8eee105290cc38b2429485e035806700ca34d465f853d1a55485603292131a1e4824909806700d63b7c7678db308e214f432a8878a427038406e85caa41f038406e8067241e48440bc85cb1b65484607080dd0b963b7a907c0e101ba01942e58d0ea41b34340bb8cb2a41705d4707520981ba03842e587091db5481e767861d1dc548160358ece90c721f43f981f110c5480e035806700ca36ac68381751c11451e342823d228e0cfa900c06900ce0c6c1b251ff80ce01946d78d0b02ea382a2a2c50d0a8947f639c87b108de11340048074a3f70afc80347258e4a09328fcc6cf0da6084a8fbc323074d47d60ed91f3830a05aa8f8c3ef08d211328f7c1fd23db0b3412650798a0641e43e151eb808e040404551e99e8a11728f3c4f108b9407e16e901e8f170fdc257472980820b240ff82990e521e2c13f51e58b463e120b0c1cf021605828f1c05f03ae1d4a202c4050da9478606780cd07ee015c01b51df8b4a171a129c2c504a547760e0814ca3b70dcc1f351d9813e06fa8ebc6ef06f61c2a8eac6b50a49474e2078608a3a3182c35986f8a39f070c02780bca39b129c26751cb8bda18228e4c70f094213328dbc70f09a1449e34380b7056940f600e903ca177014c06050ab8136026485d4d4199ce39942358e66915f22bc3f748c1812a0264342823d056d22be04a809905fa08c415847ef8fde2182406c21705391fbe3f7880d11fd227614d8d5090a713f434f48518136025c2d6484f838e42aa425c8cb0b6a237a412c4ff0bb1203e32a858c901b1c648db80d901ae0f441f347efa36e1fbc40691af238a203c42988251096213c424c6e3224d209638f86db237a21440c98095012e350404f90671091208e044818e9043026c04a88198cf2133240ac4130c1119f633e8712901b025404b81c3102a203440c884b237a21440c98fe5109d206640688191e52155444e4819a37a1b9440c8193104120668de86e51032208637d88ae90333f9446048178ce219cc33a8698901b158479485610dee1b8c42747ef902e1fbc8e488208fdf205c8db91ab103246f441280970fde46bc4068193239635fa40cc6e50dee1524411818f0ab2022440c51cb82ae208a8e4c6e50dee153c41151c78aee14d28e2c6e50df1470e1888332a36f) (ReplayFast.packedGroup 6 0x16e15f80f700b622843a7806f0f5e043c2298011048e3f123fac72d0a0d1fa60fe824a849316d445e42218e5214cc032801708ca01a4033805b0442138c3f48d0b1b5e39ac0eb854120ca39048ff8e0b007a03d403987330f561d5c0af8fb9001a004c12484528fd3005c110806500ce11bc44f8cb28443005c0358ecb1c121754032806b1a0e480c1108e088e53005c2d9806900ce019439487f50fd22294271886b1a0234bc65e8cef01fe0afc2a087e704de478c6728f9503fa092c1a083431a321ff446885e090d722942d9806508da14e42f1886b1161229603580650b66019c6938d291972174429d85e311611fa63fa85b300d6019c45287e908f2371c0bc853b0ff20e3445c85e30ad622c23f4c06b241216cc0338f091d4e372426c82bf04de48fc2f18e250baa1fa47d448a58fea01a403384e308e211bc73f8dcd1d5209bc0eb854101ee229472b87e700de07f48fd8445021d234606f80dd0e3e0f3a452c4e300b6075c2a087e7114303dc15f87d71f621ccc0028072913f150445e486b8ba6334a394c01700d6019c03282730e5201ac033806510d63b346d5853b02f2063c3fc486b80ce01942388db10a82063c91287f88feb01ac3fa886b08e211bc76c47fd80ce019466a8d2f197a17542a088b08fcb080c8034029842e0cda00bc7fd002e00a43f285e890db00ec82b47e580d61f94436886b00d609cc75284791d4d21b6237847124523b623f2c0690fca11bc2388e7f0e3e037c06e80671c5237343f0834106860f3c77947e580d621ac3f2920890d73b343f5c4791d951f963f282bf10d603dc03587eb04de394a3f5c17908f21fac0ea875e8fd71c7c06f80dd00d63bb41e7837910111f9615f886b01ee1c7c06f80dd00d61f943f58e2502f211e4872834106860f3c77647eb857e1fac7d4486b80d6019c6e484791b8d1f9615f80f70e3e031c3f2886d10d621ba436c71f01be0374035886d1c4a05e43af90e5111f3bb41a083ce90db01ac0338d8c90d70afc07b871f01be0374035806707aa3bb41e783410fc243940bd8dc88fcb1c6c27b88f68053005c3fe806b00ce01943fa80291a5248246938cb904de33840fe85e90e3e1c6c1398cd119fa05dc07e88090fca0f5430984f710d51f96032806b01be037468a8379079d00a63fa8065005234bc26b826f19ca17a4034806519de07f40338cbd01be037402d871f04e6335468081c901fa0afc3098d19079e0d04125877f0fd61d3a309c2bf0392016c1a183d504961f947c940298fea0194232806708da11a465d8d2100521c7c1398cd319fe05dc40480df01ba019443783d506f20f3c68b402980ca2ffc01480190e26184c33c843a8feb01ac0328d071a1a11b468547299a0e32cc6868ccd031e48ca30dc29b1f19066e3408712802f186c23280650336005c6988d0f08ce062c3848d250a66164200bc7fd0c36066c23280650bbe005c2338729031615ec5fa92311a091ca6032802900321fd43948e131a091fd60348065005200647098ce88e53019c03287290fea32dc66781c901fa1c2426b806510da33d404886750cee337a436c0650cea19dc3308cdf0126347a3fac5332421187e01280190dba187a394d1b3004a006488e81488c3f1b6c0a440178ffa177c30d806517fe1c4c33c819b0c360194685886d0a6634841f7818b00ce32ec0348ced019e016c00c861f0b2e227c09f833d0176338c654804503fa023400b8d2d0b4a331c32d8661021634cc3948cf6802f02341f7805b09ba12dc3fa888f092a054c00b489f80ca009400c8143112e227c2d281c11a5a12dc654489f819e19ec8e7486d8e12062c23285908337066c30d806500d634ac30fc0e101ba17320cdc8bd00ca186c0358067197201a46758d07031633440e487091012165c06f80dd02a6055c30f8857113e21b40f5881104e609bc67e8ce1057e0f540fe8d1504960f343be8391034a1d940cd8cc4913f019403583731a0d187e2a4911e8c3715243fe861f00d6019c30d847508d6227c2bd85791b8e388c0ba9216913f11ac23a840900d6019c01280192446371c0c58149028a388c19e81b701ea05d40e488a51ca1186e3fe861f08ca01ac01480191142177c30d818b0af6227c21e921122410886014801908ca10f430280f500d601a4033802508de36ac73381c920ca38fc01e81fd1ffa1cd439c872f0ee608840fa832f20fd186e3fe861f1142177c232806b0052006430d8e13113f4854760461b8ffa187c45085df0c36227c2a488d301ea11940358067004a00640a481450dba0cf40db8713242238742378dbf11a2392a70ec0f500ce370472688d18392229230dc46500d600a400c88d11c3a14cc21e84390316186a70ece0b08de3822468ce1b08de3872450c06b11a22282709c533087a10e430dc6830c35234644f806b00ce009400c80f511a23c047678dcb0a66062c0e48149028a0cf40db88a51ca9234644f846508de2342469c579242d234607a8067004a00647828edb1b9e14cc0c581c920ca051472c81b7114b42647fe489f88ca01ac03380290032227c299843d08721b6434187130bbe22840ba8dcb08de373a450ce2b08de389a44fc06b00ce227c237921f1b7d227e6e081751c391ff630f889f0ffa228446847fd91a6055423292210c3e227c46987fd00ca22946c7cd0508ce))) (q (q (ReplayFast.packedGroup 6 0x157c2a58b20a457153c2b28b1aa05b169c36a430b861640b2914c6e90df1433e10b90ce880b100c2025225842e40da911c32307760e9a41dc6f110750a8604f82a0a443014405d521f86020aca90bc2e3056548468e18a96a41308541984e519ca214a2902c50d23ff104c2914f9b87ee3e6a8fec5110d7d47d619183c7074947b61d281dd035d21f600b887ca3cb02d415a51e38ab21bda8d1c6390cad25fe0f781eb12fd467e04d8f270a6a0fdc8ccc12b006d462e3728a8ca2ef07bc2ed515b8e061c4a49cc939135145360578106a29703941e75139822606ba890c37306bd440e29a85810226050a87ec017111943d600b8888a1cb0a9c1528278a1b73e140e150af85b2426e0ee83cca13300cc0108148a12715a437b48678dae219a843c301057142062a48524a0ff0d8c83cc1db023206ba2edc5b50bb5419635b86f8a0a307bc0df504b8e1233327a0c2fd1e8139ee2b18e7aa08315542b58b0ca03f00cc010814aa01707bc2ed4fe1a33234327eec6d722993f3e859818e9f8b1b5c8ad46fb8dc61bea7dbc6e314993d762088f5c9f6b0bf415c4427884e1342219c433047e185a7cdc2350c2d20c600b88309f2b157c2b08b309f2709d415c4f41846a0ae249cc1ed12713c3e0f78f058a021772780c1ef037528c62af854b14613a96089814a9d43157c2b0854b163d39ee2af854b128939de2aa89609cb30bfc15c4c3b987617442eb8c3c9cab1494728c6bd066530ee61d85d5193139360f785dc9c9703e483c4e1d81de42ba709c1e302e1370611b90809b7f07347ee4d8f81f2426a03dc0f900f5338e07c8ce29a6703e48fe4d2d881e472a692c0ff22ed347e07a905087730b1c1dc474b85961d2a319c4f10c6533fe07c900a99d3025467448a58cf62292229c04108a532e601e919e995303cc8494c9d81e6436a13ec2c704f923ae07e8f9a91c703ec7db48cf89aa32e245ac1df195122a60ef881a9147078480f488b823247d2441c0f7193918de16f863690f7079482a47dd81da1f72420c31d074920ce33b91388243077c09042d783be43f2105c2d7041520a602780ba888319d4220867711c620cc33d8829042e210243bc051048521060468091054220a22a2c61d0a8920f60d285ac904f069440fc5ab0da60eaa40ec4f30fff0b6c07444bf89de444a220c70f1066207433b808d012612fc88b8441097a13f4413867b0bd21ffc41e88a3103e22a441cc21723a1209e40e911708821c3c41385e88fff104c049808d0ffe20e444147ff8b0a1ffc8dd88b4904f152440e8093011a15dc2bc88391116447c43d4441811a024433d8677104e1104467483f834a331a41ec5830af2220c2098876903b20743418898903b23ac8a5867b0cf2207241dc32306c120de3878836906720cc68f48358af21c2a419c093011a20d44198675108220e627e84bc906f14d4365870a906b347c049808d097a193441f88390cea2104049808d0cf220d427f883d097e10242098cff106d20e641d808f0126168428888389a3f19e441a4cff8aee455267ed18b0cd933de36983648e4b0c741d345458a8a1c92129c20304a533d602a814a99db2cdc2078b6899d72e4c2098b66824304848f24ce980ca04047a04ce388f2175c284475d8eba057a670c1fd0596092a66fc1012205333e024811102fe0512663c5130b5533160ef814c997717fc01b4cb987e212cc24a4cb78c56479a654c4eb2409329e08c8fce91a719e430084a50cd5066e38d819a869704441a590f491a307841e748a585120aca450c72f0ef9227e02980b8912315442ab855d170d223e026848d011521ae30e91ec90cf1c5c389481b8b4a06ba3c6cfe10f1a468a3f3c6cb0da60da23bcc1d70a820572394c29b03fa0afc7da872907a61d0c3bc877f233e092c1978341071d1ca614d80a08c270ba41ed422183aa48aa038c1c9209501be0e480f50fcd016e33f9140802f016c037806b00ca01c4394818b2082016c037806b00ca005c6688065199e119c0328cd2802f016c037806b00ca005c038cd8f1a0d005e038805b00de1ca400b82210c2616cc032806b194e34742f38d270e1e1c7c38d84b904de1344139889110ce0ae467e82e91035184e032806b00ce32e42d980df01ba179c693871f09b203f4137827319c233f40fe82bf0c26345446883cd06820db41c8824b10d61df40db8765038206546624221802e16cc110875f8e1e179a110c01700de016c3af854104411d7e0338065196e119c65d42218e521d7c38987070a9208823afc02500321b7436d818b029101c602d806f00d601a40328ceb19d2119c676405b80d601a402d807108ea1d7c73d486b804a00640a5857b02851d7e038847500b61ca400b85b308ca01ac0338ecb1b8e062c0eb870904e63a943af85928ffb0d0c3f0475f857e03dc033806b1b8e037c06e8e230bce05d43f0871f0ebe223a3f3c175213201ca229c29b014901c602d806f0e5201ac70d806b1d7a062c0338dbf02ea202202dc06f00ce11ac229922708a601c4237846b002e138c037806900ce370473b81d70a821f9c137827300b5114e237806f00d6488c394818b002e1ca4037846b08a615043fc44538a92019c6d487090316485a02dce4d1d4207f402d844523f5091e299843884431bf445c410f8e36179a037c2210e521194299818b210d) (ReplayFast.packedGroup 6 0x10e29b2ce9b1c86359c8188e6ca6c7025404d84cea6c3025c04d85aea6bf1504766434f869e1b520b1c16306c94a1e04b809901ae03648649286a6bb040405e535b976e2cf42a68b9aa6b31b443648362a6af095c109535581ae172a2f2c5cd0bc94d4e2a78b20a6a307941e6534f80ae05229a6c3271f094cb69968afaa69700dc0d092769d03070c0948e80a6930c6c8bd533788922eda755c42f09a13a0e347866c9d03025c01b4e33812e02641d5489d9d0222747194e399aca17546a34e3581364cda6adc1e5074d35366a68e831ab60a6471c4d4d9a9a0a5414d8d529a9b353414b8e349cb7396c6bc829b1d554d1e0d18f9aa68b172c2d642d185a20b54336534385a20a429a0ce431ace0a6c74d533f83b605aa99ece931aba0a6c71d486390c62f0a654c04319514cee0ed811902d14ce60ee8f84a66f0fdc01b533581ce0a42999c403095d43ae1b290eb06c1490e0689242a66313bc22e532f8a822202996cacd075e2aaa995c13124fd4ca625184c8a64f067c2d547e19b62343474d8e6d0fc23832117c129045d4c963788a310da949ce1fa9318a4e349cc938532386ca047608e86d4a6433a6c72182951d154c7e338869305214c760948036a63727bc2b089eaa6330c7c190803694630c9451852f980d2037c97c4d8f93e6284c2af8a0495b7078c0c74a31864e00da46dc17b1b1d092646d8249118d24de49b8ada945f28c45228553145d4c5e05b84cca62b1b4c1b053139d6e3a6c1ea8e0c9cf70ebc4994b0d9cf62c32988c97d170b16d44bc4b2b970a2e942a68b2aa61f1bcc36a530d833e16ba985c6ef260d4c2608a81170da94c1e1938360a60b044c0e153038e123b02980c4fd0d49484e27d9212a5f3019c06e83cd06bd430e05581c29f37146c2d54a3fa4a61be240fc5f50cf60a2433690c31f36069440f83a905c207948644a35947e13ec51a5213881a157c78150c38bea19ec144866d0ce2026c36c92ff24263e6e7cd82890cf602dc15b861509a13e6e14485f50cf619c433684ed1f3612ba1dec3bd2185484e97c81a5103e0ea490990c0a5ff19ec2e152f981560c0c15a4567a5f24bfc2b3854d12f14be65bd896d0ab62c5a56dd2f915b924de56d854f15b615a449b52ff964215444a952fda5fa153c2b4897892d315744b452fd92da15745bd4adb95b6157449a52fb972e26442a88bb2a5f32b842a8893c92c34be497d85650ae2258297dd2f9162e15a44a252f98a9e156458b4913a5f2153c2b48912a5f327f42ae8910a5ef496c8e28a7aa5e74bcc978d2f125eb159c2a88b20a5e72de44b5855b16294bc64a8854d12ed4bbe5028a0b0aa22452976c71f0bd14bae0d285aea5d31c3c2f452e78b5e1732972c71723ad4b8e06980d1079d4b862598e4aa5bf0fd422f52dd86fe44ca96dc1571b614b6616983cea5af4b0c19f4cbb882632ea727cfdb0a0d296e50e821714b535ce6b98e4ea5ab287c57d918d17c54b4e5db8f6f17354b461c183e6a59f1ee43e0524381aa173265dc41116112bfe209841115fd143e28792428bfb17f465d45ff8bfe00da966c1a5074d4b2e2ae8986a5930dcc8a152c78aaa15844fe52c582ae361a961c227046e00da960c55516f54afe1c49132a57b19fc26852bb9fb6140a95cc7b70e7d1e3615e878ca56f03fc34e82c31f194ad62b4854f12dd4ace8c68914960f104c2088b06a563104c2088b00a107015484152058a964812957c41116914ab60b592ab84c60d92954c65117814a9e27f85dc8d7b0df4385459d8d7a1672952c3310d76182a951c455080d4a8627585c4a37306948dc529f8abe4a762088862a53736b4231529583864a4e0278148961b4a4c586855712852c6e94a8b1b0aa2252294cd27b0b5d4a5e24984c8a52b15342b3896ea527154c2b68960a52313fc27d8b128a8f14442da8546a2af0eac8ab83a6a51f1c3c1f5528da38a29a291bd237173529fe37286e114fd4a2e24f84c8a513005c3f95287812e008c93b528580ca063a915d26d07493a869158ea124e625ac4488b78a08348ac7509041173548ae942922b17a54a165b88b870ab22c3a941c6f725031b943708aa4a4ff05ac1af45f98bf208a430b527d89fe14045165257a4ae14d293dc4eb0b9549e652785b5149949de1d383a9013249b293ac09701320ea2939c56f0aaa15ac4a25271a4e215742b88b1aa4e325242ac896e9c2b385477a85d71c3138562e985d11c2949be70b8ef30baa3bda936c329065600da935c6f724d31b8c3728a86a4cf101c01b52658aaa15ac5904fad80be3eb2828c09f20a147de1d691f6a4c70ba4350526189fe1a9292fc21722c137ce17481eb1be5497614d8336a4b71b8c37c5259809e02e20ddc1ed0375495e0998592866b2f7492b8335042e287a92bc311155517fe37885ff0da948d6191923502260eaa92ac6f90dc62e7a35ec6bd0669494e37086e31761494636883a4a49f144c29a924d87ee492e02b843a8d6f1adc37b4b698dc22da2524c04f09a1247648e8f2f1491492619183c50749491e2a48534a48b1b5c19186ef0da9490e28889fca4830f3c1d2523f8a1e14345ce523d8826218a91dc059087920ee12e883aa473153c5d4523797862f4c59e850f0abe149291ac323075647d40d75233813e35a2918c6ef06ee0d827b8c3ad1ee148be3788364a45b)) (q (ReplayFast.packedGroup 6 0x5186009844ca8bf0eac0ee83a4a8bb0854452545b8b924d140745459823e06b255cca8515720ebc56f4abf957e2a341d78ae2a8af161c1205455803e514e01a843ca8a3026c04c90a0a89b1a0ca2651b5812a02648da544f8aee44faa26c42f26c53d063428f40a18b025404c90c49d03006c016944c804746f40118095005e00ac00d802d028a3a040a4544d8602090a9a2c0db01ae026c04b9344a897025404c870f056d40a601d902927b922be66c88aea18f42f43374cdb9c0a05d46d34ca38d0646fa650c099012e431a64fcca119b6327c14a8ca299b70a5c14c8cdaa6ab026c04b86cb0b5d205e06d80d90136026440b5145837207d2678c0db26a9336604c8097228932866508cd9053633c2a24d14f09990cb601a80330659511e3408fdca76f00cc28c82d38b5e4edc2d442a5854a0b4c1d581dd01d1511601b81ab24ed510e04c809b2145510614488a501770adc08180baa87f08c41594315862a0ccaa1ec2e10cd950ee276907c9fd3261427f895e8fbb3fa43ee4c4b88de312aa1cc4a10cd550de12e8656a86b1b1c3888099012a38cc15a87eea86711bc649543181f203dc637542f83fa093aa16c7ab0f9550ae0d29222a85340a49c0491b8ad2246aa13c28922d9509613283e4a84713bc2e5542184ea0faa946d28d1629507e23b8479191531ce16682bf18e550760fe941b857e0932a0cc4d70a05505e05782b8a82b09bc5fa5413a05201e2a08d3a90991503e261843ea81b1d04051540b84be09e2699c0f91a6550263299040a80f194c36b86db20813e565c68f95178d501636c86db20c12e0e5c1856f12cd247e48f82171311500e2b0856913014c469888986a8031bc41b453ff822622a290bc3af1e420f5c13d9216a7fb02ac15c53fba61200da9fcc6db27ef0d841b281e1264605aa9fac5af198a16a2981d3031e054fce14283aaa113007c84453f181ee3ff29f7c04f01814fb62178534a7d71194938483d894e20f29f4c4f309d644226adc1df1ab54f9e0e781c703a636429f2c1cf038e32ba9f1c5d503ed2386384848911c14d7602e80f7057a1d42013c035005a009c00f922a808f011c9ae502d80ae14d2741d02d075517be2fd8e8288170a6c00a80090efa1d043978453043e17bc20586089f37044c7cd53e186da43825d7cbaf131a15445c953df8596094298ac6cb262915162728544a7bb03b403b4755839603f43aa53db807a01d23cac7730f294836906817b02ea36c2658ccb102f605d46d14cb1996205dc68053d98062050a9ebc02f08754f56085815ca7a74c240a153d18216065a8d2d1a505214f3e27585a50f154f360ee83a121dd4f2e2cb85baa79313ac3c553c7839205d49bd53c5807601ba9e1c297057a0baa9e0d1a51ec13e761608f9c9b03072c6c053bf8a7a15ca869c11121a54ef61f984dd089d4eee01d8074a7731b943718a6aa76b00749da53b783be06b21a8c35906a20f8a69fc091011e34fa9dac03308753e3e04882bd052a3e3a9d9c61903fa09329d8c1b90082028a9d7ce6706863ac24e1c7a90e9126ae33d88669213270c48481f113554cfe38b85e8a12303f4848526f9c2a49ba08cc119267d3d5e0248f56a75b01240a453ab82de05b4068801d01154ea627483fd08c524364868aeb127e07b44d7490d921a271c0f58986921b07c40f7890ca17311b485c53a78e1e0aca9d2d1eb04f14e8e25385aea74316fc2f0500581ee401403b539f89aa14129cec05904854e6e0928036a7331bdc359860aa5df13ac257491392264bba9a4c6dd26914e5e33c8fc4a72b3c9c29a539387860f8a9c8c4ad0b514e3e1ba83e2a71b0dac870538b80b238d2789c4df09b2139c78953898b32376a815c0ff20554e1e0e081aea0230174808479981fe0bb428287c90f3147c627191f0a70b135c29e91f0a70313741f9844ca1b311dc25b90d884230a44108866a9a3f174c0e68d1ea6ff0464454508583ae421247bce6d06863ada1a3c317068d225e07b8076911b23bc8b088e487630ec41eb42498c8621520aac24902a9193e2fd8ce082ab193c0b98155004a00640a488fb0afa43f2327c8090c9e23ea3ecc32306c9193e0aa858921f9092645e86fb10f9055607080dd0b9621f445e937f002e22349c0938311f60554327824911ee144c8aa90211efe102424987d9112d4e0e88f88bca70321f403580670aaa23ec0aa853b0a72174c6c6537f917a21f48b288ac90db03b4436537d86f20d7a905cdb32416343a7dcc4e503fa3ee20c9c1931fc94dee07a81f31f9201d29bcc65521f94dde00b88fb0caa22329bac6430de522c61c4818e90fb21f44585373842a458246ac6d10d920d9243ec87d11aa1b8c43e86f911a94dc6673861d1a0d21f632a887ca6df1b6c29786d4a6d31bc4900525d85122102891cce105124942670c67b22451cae0fe872b19c134961618d24877307441dc4e838cea3a0a87fc0b721fd473638f85e688671a1c219513d8d0644f2674c1e519d1114e0788452a32719e48e651058dde1c5c1be93689f7700d48c9472981da1ca20a8c05f02a1032e0e680ca9167017c4594fb98c3a3eec4354d3388ea00fc03a488182ea34cc2378f4b1f72004c002910487b7023c440404b80963d9a181d25d07b50bd618182f501d14db602b8ea302894dae024808aa6d3161c385536780ae) (q (ReplayFast.packedGroup 6 0x3fcc80381e91c1923ce0fe886b0f0a1ed430e808d0126003c4798d671daa3ee431e84651db241cc7618efd80a60fdc261843a9a4f18748f78fa50e6636fc00494a91a4d36fe30e91ef0f0a1ed43ef8d2784ea343230dc0f10c350ede16783b69a470f7c3894d2182ee36fa68ec2cd202d33de3658cf699f733ec691847108da11a46904cfb99f6347423b84731a4d347677e84791a39200e4018ecaaa431b2436894ec884b109426452678e32499aa8fc6f70d66474a94bd2970b350d1e1d783468d7b160435e551d82ae37328f2c68707464794936467d8db219f2a8dc7091c15546620c8534aa2f3d0c7f3551584ba44821a3c6eb02ae0d1a96dc55d25b5514e36d91409c234b1c78f83a49b6b514c1214cdb886e10f402984cc8817336c68143159c2236d40ba8d10843707f4030829b008202343be840b0e5e1c9c18a821aa02f139430e9016aa2704d49cd5511813e0a8aa87c4a727ea146c0a28057009e464aa86c6710cd62dc616d869896371c7c8d94b0d961a2c6c58789630ab62dc26c9c5331b411e2604887889a6f364c69b8d38aa170cb46d65509851e084aa83c0570a663a8c0a4550587923adaa80cdfb1b3605d467354a584f24b1e16e825e86e30dc48705267870644b28d6c1eb1ee544b619f86cd0e15428689685349c7717b440a4a058cee52922afca050ac2157c71d854b14151afe29086be9c7719544fa4a058abe27ac32a92c71409157e2af855313f9270e02184151386028a5a2d4c70d9e4e8a589ceb321412c1e7188e3b0686365a30fc48b086d0d261a4870d0c3e46b4a8081c303ca0b8492181a507a20dcc7be434985c207940e184f306925412354cb071626103c5a243498c3e46b40e195010226025c27983bb0242533438f90fb0e261bc435486d506923df2356c13d0a66499a30fc1e509e6172ca80871f2a0e42a487d86ad0c3e17a40c583eaaa0f190c87e55058b9a06941e855038aba21e2a80c2e103ca070c27983cd034a173287dd4eb21511aa62fe90fb00921aa4083488189ae2202a7fc1c903e946b68d690c080e305d403846af8d5e1aa438954fd803e050a968c71925a149ce03592729b43015c84c843c9b27027469b8d9305363682a7dc09d052e2272a7ccdad08b553de00f8031028942b602b90aca85b0cf48c24df987020cfa6f8c4e30ba614e4226942d0ae5350e6f88d43053237e2a7ac3af15a53f2623b8d1f9a3e3f24a4b54f3859652328c3c4df230d53c602781c2a9df19ec7e245ff86364d242ff54ed9b5a117aa75c71b22a553a64868e0ca9cf1704993521d8cf24872a72c03505220b6c46954e38c06531aa3ac68128e9538633d8289056d421e3408233210d537e347864ea16b1a4c85a54dd80aa4e32a6dc23127c1536634382b8a9af00cc0108142a807287450984ff13f5224644885630ad215bc5b84b83a8062e0a2b1c891174e22442b18b7896a316d427f8b50a69b16d45da4e779cee26144b5854b12ed4ad6191934c9cef39dc95a89629cef158473b54d58d961b4c1b154258e3e0f9a8a1d1430cad48c62fd85f50cad483638c942524611f9616287e49f8f48347e354d38646533aa68c6850c2d533e89a92eb1ab649eaa66c1e50b95532e33d82890ce1532601b8603051e531e25390d0a98b1c3c26453178d0e4c5aa61c6d10d920d82a60c4d903b21f5a9c3c113270d3ec607d8fb0a1bf012486f50dd81fa4372a5fc68709a152f60298e34a9771a642768670a9730254059934aa96f1284a5ac6792211469e26191a69f33056c7cc8ffc8b7b17542de54b3807e11d4a3d54b18c56465a7b2c6ab1ec952be01e80770e6652b67e59178a9570a4c1764f55857a3d52a54c46f28f5529ea178f97807a3e5a7d8c2c30e9d22ce26b81c902ee11b429e88b3001e3ec2459c17708da072429e88b2a0e7135c2339072841b08341ab825ea94b17d430b54a38c5641ec65b8657080219dc30b549d83965272a3cc3f528f1528633d82b8a93f07348d0549d87aa07e2a4dc34304953cde0e68f36a933136c167874ea92f03d4a4ac17b00e901e63c28fa50f6a1ccc227800900f122ce459844ca927008404554918f92140aa47c467216d11462a08450a91b03e4808548b83c205c2a44c4d5290f0fc424b411d823604727cbcf9700ed3cde26c8f36a5cf079433392e6a90b019408280e8a907072c16087d6a9030244163874ea8ff18ac9d4547d84963e5c7ff40118022092aa3dc0f900ed3d5614a82ec8fcb02443f242519eaa094280ec2950fb53fce07f84db0d3a141c80e82ec82c305847f981948c4b18a4312547988fe32daa3bc133029951d633f91ce9a4751d4691846f1e0551d6233846b1a5d51ce19f805502892b263408301287d279e57b8ac9075e2a924efcaa115e20ebc56249db93ce276c1d789de9cf724bc73d893e9f8f383466681791b0d365650f92c7142930266268c490972302269dc0f51f8d34de69b8299052a34ea69bcd37052e3652a38cbf307aa2fda913d2271a0951be0c38bf497ab33ac5ea546d839214f40af546b89ae175c2368508a86750cc64b5469809e052aa07c0530db21b6ca07546780ae052aa07c3f7281d4e7e259939e9d033a0415b50e7839e3d2c3b4877302ba439c0cb474b83fa1d2aa32c0f908f214248068074a80b014ca02546383521c927d8cfb11166) (ReplayFast.packedGroup 6 0x239447780df06fe01a4032937304f11fe687a887501be1c7c37e85490bd11fce3f985710ab21fe23f9d5030fe521d606f887506fe055243cc71d223921d643a801702aa019c03281392ab61fca43ad0f510f2230c43e801710e921e606f8017071221e494448c381be22f638f83ea884b1a0c21247f7aac61fe42a787f6912f332c6c281791c0522267d28733112d20c60858830910b135c22648478b2e12ba418c597032d037e00b80df11122214418884690f33cbc43c488981be1954321883111dd211e3208643111120c600b80df24b622dc321887881bf0f2c47d86550796037c00b90f5070e0dec42391c31061226e3449262901302dca6c40df81be202445e9377118621f446386fb1135231e87e806700ca15fc0c748c3a1fa019c0328585031d21561e58854917b4de447d8849117922b60e681f490bb019c94240df804a00640b980df10ba147c0a4486f875a0d7a42ec0df21fa019c03288ad1f8e21662bb815481c323dc6d840dfa23222b4032806701c2482cab28173004a446400c81451f8e480c03495010dba4de443780df01ba216420583cf26d223c42c7861d21f60c5242cc06900ce0eb41af83ad10b20ebc7ec885d118e0c7496640e1aaca019c0328fc70a9205cc88c93790b1e16cc087884d0b6655940b98025223200640a2920300ce01a4032950101c20d7c67b936925f241f489a8fd9062a18744615565a6f2446445391bb1171558e2b4855d1135446687e937910de038406e806700ca3f1c901857710fa07c46c39119117215042e5920aa233019c0328fc70a92213488c9200aac315ec29a555f8bda104430453af8dda1c2a6c6d3af1b7132be657846b1b19557634091b2aab7164c7e35559a43a1b3c89b55578da64d24aaac28f0755554e144913b07521b4419181e520aa3382a68c6d507464692426c6f70dc61b94426549f8cd619c416d91a4a937039c1e846bd8dde1af26e0c033004a37049f05279a4f2294aa2ed45d1aca03fc6ab545d81e203cc74c53238e1a0faa6a5c2951a95462e1fa848101aa116a7d6c08f1f593776048808f1bb92d7e2ea8b5e9fb7383c6b481b91bcd39de06b8cd907992246371918a814b135425a85031fb602923cdc8911ced0ee6047932283a307441dc83930f361d940cc44038136100ca8953e78daa4d2628d8519006d100e20193489bb3053c0e493e703ae3762887c38107c543c60e490909e57136c34e850899eb33d4a3386169baf532c2768ce09bab0b8ca2e4d898bea53426c1c5710ab225d22a5cf2b179e2ecc2a58b9684ff080c162827e9afb0f543c34cc19982071c0e78d82998337546be4cada7ca33040e48cac9b0319ec30182870cd935ee6bd81cf039207546eb4d7b9af6071c0e88d889af736046bd47d585121f524b4c54f12d141669ee910f21e11d760ea83430eba526a40ec09910393e8e04790589f17023c7d14b5f89aa03f4a4f9068968707741cf9458960b03dc02e82c309ca3e2a4d1cb05168610445af499f933e268aaa8c5b5164127be2b2856113dd4fee032804927f5553e526854f148d553630084ad0ce5552e2438f42aa9309c485f492daa92552c496854f124d552e2a88569151555264928a7b0aba2a0a1a7ca31069d551e8e28994aa8b036c25585ad0b5e43043678672aa8709c468555418caa163a7a6cf4d1da954e62359538aa7f024415e874eaa7b49c4596855712a123ce7708e431db23b344798e6caa77157c4ff5539a16e00fca095023910e408c9c05537a4e225dc58f856d174d54d629c853b1b71227e266889f0991534611a94d0a6af0a1c3019356aa67020c13c5531a9f218e2a97c517028526ce28b89b29f674fb4367913c8f67114c7d987b2a7af006c9eb552d89da12baa95c697221126be4d7877085bb535416e8cf6a0d7016430a906a8467089411980368f2b03ec175879503f126be3ad8ed4933f26bc1d7899eaa533ad4749869d1d7526ce05a8142858f0b2c1638e5c934b24044d281f11365549e08d948a909746f442555258a92447aa91c57f1e8632dca91820f0da219caa91c57f08b6036c0359520a23f447c8c586f6a1971b6c86546eb8dd62aaaa90c127026e00da80bc1c7202d0ede0ec83b69ef70e247bd4fc9807e3f22a4dc2cb293511462718450916703f4459546d82ee51b2a35c0fd28d54ede25193b6a78703c49e14d3b839234ea9aec09126b94ec607793b0a95703dc7ff502b89b640aa443c4dd110d52262599488a91f1b0ca9053dd89ae523a9eac6872365437e0c490de9eaf05fc7ab53bb81da4eea997c03b27b947c629c91f0a50f00bc9434d3f811a34fa0dac1db03693eee0178fba80970194025532389c64cba98fc32726454bce33a931ea56f136c95b52cf8af64bb203dc17b00f54a1e00d928692c3258497951458152109a879cf4309991ffe335867109e21ffa7b3c0551ecd405e07791449fe7050c0a3805722a93b560e793d489bf137c25985d5119e4b3c7fd4dbfa98a17a2008c75b0efe004487948f39b7e23cc6b34dbf83fa21ac7d28733008252a4686821b1a4f09d474d48f383fa21ac3c287b50c3a41cc761877f0f260b3410a824511e63b542618d271d3609e407f869d2956011a479c1fd10d61e143da861d20e63b0c02988f30efe1e4c3e482cd09ca0fcc8098dbf1a1a3a6c08080ff1a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x369c0bc8d0280cf383c7058d471c0e38240338d86aafb3ad47588da71d5e35740338eb8aaf7077482a557988461342a8cc3c903cd48e62bf9519240521063928841033a0a340744a879e3e0aca2a7c54f150d26064c085612471421e0589086a3ff06a454d85ad0da6356a54dc1a90b5d29fe37b86b50dca1b8453f8a7523fe2a6aabbc9290ad229f2abac1dd029910ae21584191fb155ceab8822700c955c619f813b1fb155be044858eaadb490c2f3556b884255a618f9382aacf077c2e5556583160f9aab1d3090289556e0718024aaaf145c114554587760f8aa9ed22b0b5154de11c93e09bdf0bf445e4229847608a401b4d7989e6179a2e0c5c10bcd21b67e393111af234d46e9886d1bdd54c60b283c706bd0dd61ba83c32a4305941af52c1a6223b7a4c0d2c11711242648481eb03de26025bac5b5179925ce94585ca92cf25cc5ba855d12cd25ce2b4854f12e5544e81f889eaa07106482c54f586020a2489352c987764b22a6cc01d0179067e0cf91ce8423084433754c98a264fd2a5ed02706c940fe068903ea9731b6c28986d4a8b71b6c6fa912aa88b0a1415953e7878a0f1c0744f3580423cd29c1c14127054f369dc8535083a480a9dcc51524054e6e2e581df0b5d4e566d781751a1502a626685a9015248aa522c5711641246e2e685e69233246c48c855d1489246e2a7891aa5974b2c5d4856f12f14b2e2aa92caa723044c0d9507f86460eec83f9222a71704f45185383825a00da9bcc3bb07cd4dde378825d06f2058c36e81350bfd058e1938162a6d316fc8e6483b87760dcc41d535382220d92759cfc127190dbe18d836f1d660cfa9a5c11302892bf625294c491ef23dc57e5349895a532a992c38911794c76256866aa63302dc0e152f985fa4e947da4ebf9ac62cf2535d353162d2126537884914d51a5e34a869701d12ab675f8aad14c54b5e1e492cd94e23adc556cebf29ea2ab277ccef91dd239cc723885d1ddd3afe55983af14e1358e9dc86f885eb067417a4d5fa59a358c25a84b31abd358e75f84b91ac54b366b28ed3096e3b02961c03d26f546e692791b8a5232cc44a5855d16394a266588e02a50b28c41b251f9883a495a558cab11ea628da12cc25923f12c965928a36a4ef0414045526d8d9e1b4ca984b25842e27ca57fcaff164940be183902ea4b7040c05f4017802e555a40ec0171039494600b93e6a457005c9a44403802e100a7b3c0171ecd08ce00b8232a407005ca905201802e55121a7c017069d1ffe00b87fea3cb005ca89519f802e4792185c01706152c4e00b8b128d5b005c35645fd802e17f22ffc0170bfd42d600b90b4a333005ca5c5183802e52f289ac01727150a9600b82a4a257005c9925119802e511287ec017225543ee00b945aa05f005c81750f5802e4e52877c01724550bd600b82f4a183005c9cd5081802e4d2a71ac0171c6908be00b822e877b005c1de5059802e46627ecc017263128c600b8a309f83005c9614fbb802e49b27dcc01724ed3e6600b919e9e6b005c7dd4f2f802e460a17bc01705ed3c9e00b90c09d67005c79a40e9802e03a201bc017006d37d600b8f269b2f104c4a04d85863a0e148ae4d3d902233824f8cb39161221644f88b2c99971b748a94b1982621632519d0ef0b5927c627f8f0291f71b7402d42b78d0e02dc15b48f7a5222c3a478d0410ded23be8e589f1101e28ca32ec65d0e2523a62cc8b18909b1074218884c91cb005c9d181ab226e129c33a83a1162619bc86088c781521332461c28924a2532a45cd205164122de33483aa914f0e147a3489391260e849d148938cf2129ca63866f0bf642a243ad137107a1b3c43a488d89e6172a43ec017034a44d409d955690eb129ca6393cd0b59216658a8cbb1661215e00b9349272200da426c01708764e8c0d594c89087204436a482d86560c740a14811802e3aca402c1250fef005c96b47f3802e089c961860127cd1f8e33b865684fb02ac3ea4249aa7a54da0ffc67b0e25055601f80f50fc5047600b809528d200dc79380df883a14d206ec0f71f31033e1d081b080d3010414c81ff01423f0413e40678a824162032c01702764c72012c11d02d5005e87e8655002d00662c78fc6802f01a41398069002e0064136806700ca365c66e81751be900660128018802f005c06788430b1e085400c80df00d23d1c9c680dd22d65092067c019004a01940338fc6804b43f400b8843100a09243fb40198032210c00b80250291005e87e80df002e21649768154802f04fc00c80251086050c06f8069002e01ae136938c802f210c0128019028a147c06f837f019e01a417e80b900d6019c03280170fe6201441688111172215c87a81571b5632cc69e803b265e027c39a88930eee108c6d4880187de10523f9c843109a1fcc43a83cb0c86200243ac8430fe615741e58643116d21761f78fb8908721d4421885d0a924e0a43ac87d114e22e4286908110e921f643e887510b243d243ec8750a9204e44538f6f117121d603380df00ca22c242ac3812849210e1c480de8fef1fdc37b42498dbe480412447f9a4a61bda124c6e50dc20922034c8430ff221d406f806900ca21541b982790c9a08548e888e890ab190c42a4875a38a210e3fc80df10ea210c43e83732386215a43ec06900ca09e43268643042a223243ac64d0c86) (ReplayFast.packedGroup 6 0xf94acdca050cad25364a6916112954b4612095d68b8308e41b584032b9e195a1b5c40307020dfc2fd864106d616442e08da304f23afc3188cfaa14719ec7da45c1870219044b085fb06d618f411b8df90b82358cacd4df9ab1e10f22e0c237070219042c88cfb0bf61b74317956288070dfc1c0830905fa0be4136938d29ee368c19f8f47140a1b449a190bf004237e420186570e32499c2c685c125a1394ea46901101da3592201c6410b22100a6fccf43196e19ca458cd6312a117069a18fc307a241f42e08cfc87030dfc1c0938d1bf20c7c458871d1ca522c61c0938d1bf20c7c1bf88b12b7a0f9638c864107c922c609a83811bf21b44190831f06fe3d1c17e93432146578c9c688b11d7e195cae48cfb2bc33d0c3158672ab930e041bf8f4711624e342c595c910a9428e5028e352145572638f958891630e0417e8135060e02e41bf8f471bf20c7c9a1938d115e3f6419086d10da6190432588b125a25724af095e3080e12a483e55e3886e38d486855e191a619ccaa68437095253346f6c80313ea55446accd691c8a0a647464381a5ba0e02664d1970ce50e06118822704720dfc13683b924620e0432b440399f63afa1c0c3e307d656f41c0870f08063d8433843b984da573a078d5d719de35646f68cc91a5232ac6808cbd1a6a03c415f83b89bdb11bc7664d599d5234bc6e68f091bda3c5415f8d590771577e78c8b6b172e484c5e74e799cfa39e42338e7eabbb399c2378e6aabb719ec33384a501750e061c095452b795766a5d866cabaf554476f55d585b60a42ae9d5d11e6652ec3008f44aba319b4337809b1021573e1c195ac9ca70c2431f83e499cb339472b846f1ca5573602b843c928f252c4a18941247a251aae5c0ed01ea351aae4cfc308c133be6778e7d08de39fa74ace971d2a11ac67c55c7a8ae5544ae2ceb91b660d0c7375119a32e101a1b5c36b2231570e4b483e6a9bb53749a59222ab8300cc0108144ab7f18bca7c55bd870222f4887858b12d156ee36e8cd9063a4942adcc6f1204956de22d8cfaa97b0c6c378836107860c6c37894bcab6b18bcad9cdad1e8a53e288cc6dd223155465939551165d56c658b8b33161648f459354a581ea07e21f2d4a507c956be138818924cd56b638c83eaab57050404552158e3e3df2907cf7d0171200e4019215241e342a4bbd5ab0ada154c4bb55ab930a156c5d355a9a4d214d420e812d2b4f55a43fb47eb8fd6342c2368d068fd711c43f555a583fa086ca0d55a38d0644729a6d34d17a156863688406a23344643789308ab235644761559f963e2c548dd8950ab37566c58f559d932a2f4c0f689ceab373dbc58a559992ee2e9c0f689bcab2f2614acac157152d22c61c088bd0e3e44142c3912d04d622c2ac9c4fb16d54d369a68bc0a42b48542338d049f87039c7e1549b83ca526ca664f3b867e015479d55919a1a11ac766558f80660512ac6d0a5080d562e29186b90c1156268b5958783ca179aac2c31b0dde446408892aaa097412c66a5583a486178a506c9170aba2832a51cbad0aba262a4b8c5710ab225c209bc089026d44f62fe912a8d7f1afc37b413789221a1c3219410824f513489e8127026e43f211ec8c1047a451c19f81352945153e8e2854eab034a0437c454f8a9e1bf29dcc57b277155762c58e6ca7fb1824862c6b90a513a063408099012a3a0415a48a7a18a0bdc9fe80e8885b08e4453441b847a23048a3833f083610b47ec53b98d06513421793ed0bf24ee2a93d3a9092153ee194828529e70eaca2f9138a88b00d418082330d025112a51c41f1fb1255e4ab85591281520e89e9473827a04ac87e5441a2fa38d498b53e386021a0498d53a59e3e09e298dc2b305723c7c9d24ae7920e38324bfd0a50bcd24e638d955c920f241c4bf893915cd4b9e22f83ff0a69436607690d8900b0c74402487d90a221f2795c0ff1e551bae37186ea8b7b13642de49ff81fa27fa4f7c0fd13dd220607a8880819f0774067520d86aa549a356c52f0d590dde1bb920ca5b700f4a79472b80c21caa394c03b0e5117fe36e85fea48313c4a515119863651ca873c10b21cd43be27992e6854b025415250d98086436286ec2e329f542e607d94829cb3073486e45bd839a16f26c7d27522312ebe33d944092cf259c5d74545859a15124ffc4d7217127be0e693e28ad715ac6c749a9a4ea43ba117c22f2ae1241e4d4890703e227022b5d31b13de15ac4ff49fd84da22f24eac9fd13aa4b6c4884da380ae42fa6cfc27310112cfe34380af1cb12556208840f14e625540ab8b3e9b33517c92048a19b7636646d18d9f197a0b040fe88a1197155fe82d843f80ae10fa450c8a1049955de208840f12a942b65bb91c6956b10442078ab49faf1b74856461b811a186a73bc0d91ced29ae7eb8a6aa91709741b0909d06c93f5e2ac856516f51b962a485e90f351ad637b86b50dca24bc7eb8a8494f70e147ec8a7aa4d30dfc3698517124f14543fb456f8dfa1be437186e524d215bc4934b7788324e0a53ec8910df1067e068819e94f7430401887f692d3063cabf948a900b0e1440248b1870a21547e781e11161096612c8df4924b25a45bb856912e91586abb85610ade24922a7ca7b0a9e29f253dc56114f55446174951094f7155453d532585fa4c92abfc111031d0966142825882f3)) (q (ReplayFast.packedGroup 6 0x2c065f08bdd173638ec5b64a9796d62f645ef8e3b172d2a464e7959d23b22db2545c413172d2a0e136849c877f06741df4a09977a46a45c943bf877e1c9224ec36b0ca612724eacbd3178616d45db449d893a282436e837f067e1b34368831f271a22bc4ea93fb06d6020404386550da6123c134888f090e101c541813f0f364a3c159866711e52a0e29a90be893b0dac541813f06fe0cfc3668655271a411c457864d14121b74368831f13aa4fec04080870da63d1c3218269111e121c20384ad0f36163c120849d1ec2539407080bd14fe27645458a91152e16d472d449d8f36163c28783e3093a41f4479450f8f36163c05e8d4d0a1d2a0e1b5837f067e4e3445789d501021b4c85f842b091e14d2504c27513ab0dac329836b06fe0cfc9c6831f150609e43218b008a1f287c4ea85250a1a143c5044a8386d60dfc19f938d115e0c7c3688f4705f20bf41488b512ae2190c54193a908aa3ccc3394fc384824b02541c36b16a204fc1bf833f271a411c1908f47063e04ec32686550f36163c17c82fd0c86097c14886d12bb219e42488e350ce63ccc7e180e114fe29e45518a831c762a7a5a8c36b0caa2d4267ec64306d52d4617e837f1e8e0cfc18f82f905220dac9c6864316a2008436886d32bb21c3c1f38b4329363f0c2d58f3319f92d461bf833f271a22bc1b590bf08563f6417c82fd0c86411c7a3831f05221b44369926b07ce2d0ca4d8fc3198e3ccc17188d30a6a15249418be30d4a3fa49058bd316a22f0a935c64305f2499e38795d8a467062404552318cf257625c0d2b1161d2d5e5c0840d16ad2d062078411168148563188278a2df19e426450cb86c23fd613083e29d5b36bc75a83431cd535de7e183e296034b1c1f1465b8cb635da4fec53326d9251677984751dd10f964a283e508d611d477649459dce344c2378ee4898b12cc58043d18f1654321c1c03308790dae1bf838306d604c409d808b01a6034418383e304e20ee69c68f4707a10e0e1b583b9128a3ab40988383027e16344fe8383284a22f48d78719271a55c47a3833f0da61b444338ff50386131c26286412b1a179a756c94507063ab445e806b06d604ec4a28ead070627f41c19425117a3d1c433916f1fea070a756c36b02620ee46e1c13f0b1925161dc836b026204fc2c843b9928a0ee49334cbd9b9a370c65e49459d5a0dac1bf89452196185420f8ca32ae1432e4a2836b02620dfc756805725ba195c4cb88af2b5255cc1fc83fb07ee432c11891ef87f60fe401980350dba234caf18625063a53928cad0471f8d432e33c833f0d9a3d1c36e90cb05fa527a865c33f0d9a3d1c36e8809293d25161b5813106fe4bb41248ead00ae4b74753813f0c2a3a8c21c938d02da0fd4865919512863dbc4a25195836e0f4c67284fb1a5e373401e80711c51432e756836b027e04c49c68ea302da3f1a753c13f086d34066808ea908de3a9a79aca6f12a13ab67568b1f84722812537cb1f14de2cb4a8e49f19ac627c2756c36b027e04c44b092dd0cae0dfc4cb8fe11d7d2cb659c8b0909fe2cb21b5c37f06d535d6865843a849b47bc12682bf1d59253e4a7894109fe25224aec51527050f9668a84671a2d0dae1b5813907ca56ac066812d12ba00d418f87f692bb0dac09c83e52b56034418380cd07c6034c9c1895d07a235661388f4692bb0dac09c83e52b560c1c0669269242a573c2c9853508424b7436e831b1e6a195a1f2c6dd07020f92201d1950805256691183bb0c5b04641af43e586d604e436e83e500ae2564918853312ba04b49c6833f1e8e411c45786d30d9a0c7cab595a91c6a195ca64862d293e1c3c75f85e904923f1c58dc24109f64c4478a462d8cf60bf4884862d04f125761f2836b12b204e411c895d115e089c9c183f724d2195c13686dd06761894947910892b30f941b583b90a66499a32dc47908de35d227dc4fb130613f44ac43e586d60f949188d59067e281436986570a6a0cfc18f938d115e4e0c36686d31e8e04e42c98b1b0cf63a4413c93432bc2101c32d86389ab30f941b581390472257445792690a6a0dac09c89fd0b250f961b58641272e0ee49c6833f1e8e499c45786d30da20c7c0a0857927060f94a778fc522de4d0c6648407100612b44fa955104823562664cf431991466e7a191971065243e487894124662402748c71f04ca0faa73cd5dd19cd283e36586cf04c64fda4cbc25d29791fbe66c87ee92ef200c75f42ab85560faa4aec65704c652f23f1ca0f13ba284c5058193132d1c761208cfb2bad092638e824889f713ec280895c8ef71c649d7471da4e225da1b5c6dd06fe0dac38e938d067e3d1c45786d30d9a1b4418f80492ac64fec95f95af23361dec3f1949f07ee566a3bdc36b23361dec1bf871d0dba0cfc36880490d9a558c0c495af271a3d1c95f88af063e4fec30c94211e860fdc25484ad1d7e09d41f188bd1ec253348208d4d04d23b6473c926b0fb63a42a10c36b23360dfc38e86dd067e1b443668f470da6527c3879420a3370dfc38e836b0dba0cfc36880490d9a558c0c495af271a3d1c95f83210da619ec17e9325287e3ed41f190412336337c9d1949b1d7e3b6476f926ba69a14049358bd28e3b09c41b545c18136129453d4403a51e19c21b5c6dd06d60e0638e915286d7100c1c0837f06d617049c694f71b46) (q (ReplayFast.packedGroup 6 0x276e33a92f30cd5243e0a98227046e4e0c30080331bea08e410a806b0dba278c18e86d5121e4dac068903f10ae1f8a487c03302da18046fa890f095a2a6c42b903f0b9613bc27980e7080e234c1e7830d081227f47e389db0dda384449187eb0c1e252a491d31301c2248a4edc249262624fa487c03302da09043f180e301ca3e1c54389db0dda4c4434c846111a61bfc48787eb16352a1e019816d0492164c7e388b101be2c6a4f1c06b04e2278a508c03319f9278e1e4803302da180436e833b08c61b54120899f13b6278673d9311121a38624edc6ff1f8d267e1e482490b263f1c73d8218915f038c068830c8fc706bc8ab430ba67641bc1d3415380d61b7419f8f470da61b3436883c902a642fc6d18049061619d4a4f86511d7e165475090471e863f1c73d8ee90e5734642358eee8617054c6d18a05217e01240358f470792411c2c68b0d1f8e39ec7748e171b76241c10c950f12aa253c779421984824c4477b4169861a502a0a9c33f02a655ac5024153867e04547a3831f2706118c0d981410da21b34369806b0dba054c33a949f0952129482382412a320c2c0b480d30d2656ac336820b04f105a606083c9052219442c9821882a70cfc08a8f47063e4e0c23181b3028201ac1e486d10d9a22bc06980d101aa0a440b485c904c203040a99311122e39ec6b88e8f053239220a9c14101823d1c148806b2706118c1e481531f8e521410c864124ce1c2a10ccebf0492353498989e10fc6547c4f141539e8e0a440a080c11a7e01ac1e4938308c617241f685490b2614cc320825f0d3211845e58a11092652145439529133e276c0a98df3160e299a0a9c9e713be2ab44ed8d37121a08646a183430e5634b4782815316952a1e9a695c5152a2a3c78e8a889423482c4019550915f01ac19f8f47063e4e0c23183c9115e25a673d824126223ae2457d5ab067e3d1c18f938308c61b4482382411f8e482c2c985332aa21904401885588c24cd466447efa47e1492231c4ad29910ee6231849086ff1fbc50e42618da249ac7ec406b86d60dfc130808900d6161442a88bd031e0be40f0826d07710aae9db9345006d01ae1bf806b1e8e0aac1dd8e5a87d70fac50f47f98abe2842155c36b05560dfc0358261093b0224201c969063a0e9c8ba818e85570dfc0358f4719b209844028601006a10b4098831d027204d41b586dd0a92162432186f3091256ec20282ab0ff212721f5cb6d0542273a035c36b0ca609841bf8403024a4f84113836b026a01ac01b809901b2190c13683eb102e1c3c5de406b84c20dfc20193e1044e536c1b586430c0201ac1f5910f0e1e3d841e095d880d701ac201c26125ba04c41bf8a871f122a1c19d823104c204d44578a7b06d60dfc36e870f0e3209b4201937508092a1e1b5826101120dfc75982fd0c8619ec54382789d670984457836b01120dfc75995c304c204d44578a7b1eb23acc36985492aca526caba916706d619547a28bc3176e2f4c4e7819315993d161b5864325053ace7ac86cd0da6098409a8a7b0c0200cc1b580890dba1c3ca4f83fd07ee12b425481b304823d1475984909f870a44aec4eb383063aca7a2c70f0c0200d47b0866d0c860b84a5d4eb3a21e079c8174cfd895a0b4a3f7cb6b23b22732130c37f04c21c7c3f783ea97bf190cac04a0f83ae379a3f7c26d0fdd22562958b9a8fdf09841bf93e11e8e1c7ca129589117909861b5865304c112765e18b6d17ba48f45cd42618fde12741bf8a0f025222541dd83bf07c6098499549978b1e23161208bde912b0dac3f78655141e04fc3cd858f06fe265c094849d118a08c41138f6107820dac32a82370472225411882271ec20dac32a823706fe205c75988f504821fe45ef48f5aa9a42a442b48c586fe396a455c271092122564089345177a19e447a88ab112a231491e88e691eb1bdc37088f4977b1804ae88f450d31283e24e82310fde283ca6e822706fe0cec79d8bbd1ec20f041b586550f36265c67e83650d921b7c91890ca99fb098c24e4bbd86fe3f0c24e4a0f941e1fbc1dd849d06fe3fd44ac4a0f86fe1fbc24e833b06d61b7467e8bbd141e3dfa5dec36b19fa1954096837f0fde265c24e82370472089c5de86cb24d214d42048419006e23d496591cb11cd49a63f7812d093a08c45de86df06d61954865525184c649fa5dec37f177933f6096837f0fde265c24e8231044e494467e86c924d149ae25290d0a4d3396c1e08f6124612ef65de849ca4a30dac2be8549025a12741188cfd0dbe432e37b8a909f87098c1af4e5b84da0f8a67ec49d06fe1fbc5dec33b21960f0c9564a8389d619ba3f7c49d04621fbc19d8237044e2ef45418fc32456533a541c49d04621fbc1138bbd00ca33f4541833b046e0dfc36e8fc324560f8cae7949b0de610142d44bcb8c0219ca201c6010cd619c416d8402970f2e1c5ad8bc71c762f2a6bbd2990b552ef654188af093a0cec113823706fe1b745de8145022e044c67e8e5b0de63f0c9288d77075619a42d742aba98a0aac2654fc3977a396c1bf879b0b1e12748238fc31fd309c47e34e5b8caa0daa6bbcd771f3653341f14bdf93aa3b7a5dec8af093a089c1b592692706106429a8cfd115e1274113938306d649a42be833b0dba1bcc30086d495232a4450f45638ac62652580cb0127462d465e191a91735) (ReplayFast.packedGroup 6 0xf243f848538f363ada415c3c908164cb48978ab8900f038c068816882a737d485640f182a6008c0788237044e19541388577208e3f1c40390ad237a20aa403cdf514fa201a415c577215a035c06d85cd0bc51fee36788171be91fc64838e048bcb38140bb8da688572044347930e84333ca4497415381e209c410c80f1046e089c011806b0dba0cec096815319b24e0c6fa8419102222ac36a84570caa1bca0a9c12d0792054c9c1841922aa05b41208fc713c10866011848f043214bc09680230afa03c42f28cd9046e10aa2f2c023043214bc096806b0afa03c40a98237004610ae36e86430de6210a10cc33b01e3008c19f86d3063e03c42158219215a035c06d91bd289617923f6c48d0a691a9e4c281ef127910ae19f831f0da6008c0358219238e42b406680d9289e190c24681688433008c19f80f1043219540358f47079212348aa9047048210ac937856f04822e9c4ea95971b79197e9898e471ade39cc74f8deb206110ae2b7932c843301ac7a383c902a610ac8aa919512d1054e1e4885a81e3008c2be904700d63d1c1e48a7d265a123c544402380464dac03e954901e2008c9b581530bc6035403e80d1019a09c419f8f470da608647ec80df133e17320a9c02326d601f40a9954888c70c749a5915682a7008c6ac802326d647ac0828153046252820a9c02302a609c419f415380464dac068814d01e24eac2bc806b25c647ac06981050dba1b4c36691a51a7e054ca298a7d265a0cec6bd8eb50d4e4cf47498ebb10564ada0a9c02326d61b4c03591eb0dba1b34066807d1fb203440a680f12756041419d80d3234a054c73d85790a9226920a9c0d101aa14cc23192e30af2034c0a983fd27ea17342f3870f217a29f49968eb52a5225144e64463a76e46dc48d41538a6615e42a492e302a6118c921415390a64cf4abe402381e2054c99f8023063a01ac7a3823701e2054c2bc81450226455c8ae8f8707561904ae0845f0472573436e86ff2612197c33484d11abe200c585415382a615c653e899482a7008c0a9831d06163f1a0a9c5911d7e008c299880319b23d1c1139383063a1b7455b8dac804703c40a9801b0056035c06d8023028a15c42bc87170bc915c60a9806b0792008c8d580970ae23f1c73d87f10fda21cc3fd457182a600bc06d801b0056051422d853312ed159e2b88e7a88b31c5c385415388b2054c11c8da31409054e22c95c100d6054cae68ad50c82117c58385672a092c1e55685672b212b56035845902a60f2455ac96114fa4cb475b495794fa4cb20a9c6dd01e2255c38b9067208e01ac0a989570c961904823806b0a9211641e48ab50816262c466896c956b277c539c9e70bda18246968411156a29cc1d78ad492af11642c848538dfa4cb222cc0f108b208c4583893910a515c699688910ae21bda49cc7172259214e03580f108b224e4583915d0da6050429a9273208e3f1c18f938301be0c8471a86d11d7e39ec1e4867b0cd61a244ca89271b06214c4ab4b0781e201ac2bc9047079229f457ed32d1511249e7798d1908de3bba22cc0f108b204b4493853502822bf4583843b07ee0fec84486dd29d64cfc32b85e90e1e19c4a958290960f55ac89249278da6249a57ec41d2b4d116629980f10af211640788ebf0e3618fc57e44598a662c7c22c4afd92fe200a55bc62f0de5116609684590676089c07885791d7e14cc29781410dba204436a86f32b6a200a22cc0f108b20cfa544c40b132911662bc81410cae3f6436886cd1d7e14cc2978a1108b1269637e8991256624f2430c46b1c11116603586dd10060ff422c9215293e22bc387891a81e301ac07880cd19b239dc9b5885ba356202c205885b10c1267e92794c8929b200c59e4945928a35b44944945956e2d4c8d68ad8925337a46b542198da655ac29a415387922692078c06b01e24574118831d08ba08640a990bf1b4600842c690471f8e254c7e38e7b079224a422f880292531904750890f928a346210cc2310c7e4f8a0a9c0f122ba0c74369831f27062844118845d00d60f24190867b02a605b4120899f1f8e190473d9311263608641328e152b8a24a222ed36b23d60414a50415381e219ec03591b30e061c82078c0f10ca22a22078c153046e2534130890f028a045c08993a300663cec33c822700d61634544864115fa455c70880d101ca356c4578f87232211745868fc701e12bf63208237028a00cc5438afc951301ac0a98239046e243c6fc894d04c23cec2c68145022600cc544915701a203948c88fc72b6e22c2544c90f00d6054c11b894d04c23cec0a2811702264e8c138899e934b2ab4205895284c30c747ec94e504c125364d2890f02a608e411b82271bf208540358a890c82411cac78fd9006e117c0898afd22ae03448c88fc719f6253257ecb0d047208dc6fc806b07924b34547c27119f52a26487858c950f11748f3914f01ce08424d2c153046e030411c8227121e37e403585951d42411cac78fd9006e044c5438d671c1a37940dc89a4950f3a842ca8a8722ae034407291912b6d2a1e1e482711f8e09b41318922921f054c138890e94c703849898a62921f243c3288153046e089c9c186011bea1b74543831d0daa18fc3794a87921e19440a98227046e4e0c0198df500d628440b6899e93fb107457e911c93c72cf459b922914e1)))) (q (q (ReplayFast.packedGroup 6 0x11bc77a487393be472c4f345218032020411880f10d66195429046b38b0e24e2290c019026a0204118867b01764574368813901e246d453d86411e3e0a0c328806b079210dc29086b3104a19ac25683fd10e6337c7c9487399f60904aa88e491de23bac77d885d1ce9209636886d30cce43b434c46b38cf61c0c8d9452193be2ae4556955f13cd03c60408231003204d436e852101e24f5402d944b14f61acc32b8585082e04da359c019010208c409c80f127aa04d4a258a7b276e29f45ee86431d7e2e6c208882481e302048ae831f046203c4180868115920ae4141863f19be502a078c0190a4203c4044806b010208c48ae86d1026a19ec8da80bb14f609ec35987f12b0221cc204889523962f7244acac715ea3c8455148738b0a12423f8c3fd08aa5432359c64301e301ac00c8081046204e475f87f1086e45741e481350cf646d453d86570d6619ec75f87f1086e1b4436983c901e244241fe827507c91ace15c8cdf242a0f92078c4372bb603c205dc0bb0565148604080190272457418f806b079204d435982ab0a42194c75f887300d61fc2439ca7d1057162c820824113aa3bda3f8c9df157217ac46646bb90e6241c5c646b3810208c433d852106022b2415c863f19be4e92290c081097719ec03587212365118ea8680e509e605342d840f1a482101a040c08101e20fae36e94ea81e300642318019026a1b740788239067e049436986cd0da20c7c2b040f18032020409a80f107d61c5c2c389390e16089c25d93550d6512ee03589df1542272c56291b117750fae0788bdd238a2a82078c0f1003204e41f586550976085429046b3905629ea290c60f0c16458435986bb19d61bdc29092f689770fac32a801901e204d409c833f061e12ec42d87f127fa14862908413112a458c67591c514e922565b48ceb0dd229e23f8c6550fe1216e53f8b508d7f4cb44f38ab9250217b435f91ca87d703c442d808107d624e410a865e90b7006404085850b0e0fae32b80f18c86006409c86411d7e03c41f544bb8da60c8442d40f1842a03c43f885651976183a1f5c06b0976190475f8019027204d419f81250da6216c1f587f10aca32ec412d23f0a511fc654291c5173517ae996856525ed0fae21b8ebf07920fac99688731dd103c607888730c1d12ee00c80810b0e161475f857b0a920fac43988948103006425d808108c725dc19f81350da61b343688462897719542f540818bd600643f886410976117c0408824897717ac3f88641006a180442a84bb010308542f586410c96020421b865f151e2cca32fc60f22c233b225dc06b0792263401080c10c0200cc01a80190bd61fc432586510c82020421b86dd067e44b436986cd0e1e216ca4f8fc3048206cc24980e305a249bc7e782690cbe2cac25d8b2916ae24a44e044bb848212ecaa88b811dd512ee25d8b4123962d62412c33f024a04d4368831f102e00da3f8c98d0bd6192c0408437003201ac3f888e7044e08dc86080db08b64d1432888248fe317ac00c898d0c96020421b806b0dba00d430087f10c82215441289a1895a1464203482587921524412818907c9209659d8b2f2aa22094585498d810217ac325806b155a277c3208a7291cf0cfc09281350da20c7c01b8641102d1fc638a91528bd7239c00c85eb0fe208dc11385c10cf225a430085fb2182049404c80d90ca62ef2473c7f1010217ac11c821511ce190c478cbdd0c1e458467548e797be17aa415c033095a48ac16942ab85564edc01590c08bd723c441587f1046e089c00c85eb0b82276c30088ff218117ae478806b265a020441587f1046e08e41138215079200644c685eb0c02430430588e691e320ac31f9281010223c24c6c239086e18fc75f822713b6453c13883e4905701ac53e932d0fe208e475f8081079200644bb84371056577c7798ee710e63e524bbc237044e170433c89690c0246fc86049698cf24344aea866a8fe329f4035932d010200643f8833f0da21b343698135024a0f24231885b018209044ea8ef71ae236544a2cb6d013e273a483c40d08222d8a439c40f08222d1a3f8c33f003204d409285490da21b3418786d3223e118c035932d079203043f8885b13aa09046b88e190372273a42dc2d3013612b453d482b8102162a3f8c397158226847808aae8ae33c645964561940a19dc71a949e88c71b742e08679293d0fae07886f723aa2e3a078d51f119a2d22040c1390031008e7ba89e6803301ac01180f10032020418e8f47046e4d2c23183ab1ab60c748ae8f4704f63e1c2b083eb0ac7086424485e287d7195410a83ea8ac354942f14081804619542b8802301e219542b18231217e020403585608ac7008c329806b01e2158c10a82390fe229f49698913126e463497d47f193be4cb497e939882f305e475b45638ac615c235ad2fd2505158e035802301e242fc04085618792411c4ab840a843319e426840198046195400c41a783da07ac57440198ac208dc11c821501e2008c035864304e21ad418e8463061605140d38117003224bc10c87f1238a158a3f8cb0127322b9a10cc54904322c0235ac21510561fc435a91611706263235ac60b0d6a17b44c647f19cf61fc2415c33b1e763f1c2a4882a8ac303c485f80230102190c32a885b232a265494086f7170648a42b0485b80461954078858e8fe3) (ReplayFast.packedGroup 6 0x19ec42a463787ea01ac1e484570c8241042c58ebf14fa4cb4aef8ef28a4b0084019802f006a19ac5e5867b0522034c071852489972ae455f8e7b0aa2132a2f5c6cb0d92101a111c6d32b41087610e8007044502ee0108033005e00d403e80190c0202ec3358bcb0cf60a4406980e301ce149605e90db0b96215a070cab9157e46ec73d40bb8c0202ec32083f7095a00d400c865501c214941388131225a4dac22e870f01a63f0a292c019027e01ac1e48cfb155a14940988b0c8a4b33ec12095511ded038605d8655003204fc070440387ca149458b40e19632006205dc0190262006403e80e107ee2c7c32b8465027e01ac1e484031156124419f8269061e1e6c05d8ef881c30fdc3008643027e18f475f80e10c7204c4134859519f50386366833f0b16038203ec01900fa143e8d7957280fb006403e8081027e17ac328806b0ca629f499683ff0792143a231c2310262118a2f5c07d0bd61954278864108c1143e287882a8bd701f41fa8b1f00fa00d431b84f10dba18ac32b8f33090e1bcc13c833b1b59020604d83fd2ae501f6040807d003217ac325865f00ae04fc33286550879199601a803307f651044b4465f8cf24d8c87f95730c021966a72926a8bd701ac1e48a7d265a00640988019027e163c429408180fa006404d84a52ae501f603e86510101143e2d485af09e6559a265cab91eb62afa040c019026201f432a8080875f2b0c57583af1531020603e864b00323a9c03e864b0c8212ec9b58081003210b46e1833f19f6085432f8b328977034c06a8698893b2044332865901b22ef2216c6d30da210b2070cea701c110b620388172ae501f600c813100fa08c4216868f08c7194c9f1442d897601f220dc60113b50b5616a830c80fb020400c807d0c86106c2468271067e1b4c368831f080e205c032441b80fa19342018643092210240358019027e0f243cd88731d6d01f60358019080604fc04086dd1d424b5c20d827126d60cfc06680d300fa04a436986cd0da20c7cab982910ac2578c203441b80d60f244ab89268807006409f858e8103006409884030caa02043338ac9046213b420d8f330cf64c6a20dc641080702043338ac9097503864558a8f1d7d0206333808101c2195400c809b2ae6008482383f7027e22ac248808704ea12b428740e18032026cab98081208e199c1fb813f00d60f2458692d700d633ec8f5827504d209c498980e11a9a274a05dc6bf13bd020600c813f2a82163200cc6dd0032020466c88050806106c05d83f5298a419a05dc08119b200644028033093a05c405d8f4704e2063a05dc0bb010200647a38215085a04e42c2858714fa118a24ec01901020c7466c8805083602ec20188fb1b0a1b740728f870cf2234c30084cf2a1a0fe4312446397ba2cf48c78b9a8177106c201808119b200644028f4700d6127423180ba893b00cc18e87e30a3216a42e584f311a5118e04080190836100c66c88050272180423186cb080e105c37f858a88c7020466c8019100a3614201841b063a3e1c36e905b0995106e2018019026a1702201c0190102100c20d85850939106e201841b01020c7436e8cd9003220146d6803300d618bc23186f30e2e11842f593a10fc5118e2c386f28837006420d8651010210b409c8f470c7e09c423145eb9ab6178a231c4370d65106e00c8081085a04e421b84031e8e0854138841b0b0e19042f5441b81023d1c1388019085a04e421b8d85026a085466c8805006600d418e806b0dba195c231841b1ac627cc4da8b0915a2544459c44638a9210dc23188031ac61a82201c4030ca2100c329879c8a4b1804292852b2352142c20384ad15fd1e760408cd90032201418e84030c7e10b409c8f470dba09c43ce86f31b591e764f184370b1633ea359c80313c51a865988565997614aa231c43710062c547948a68880700640408463080601ac32a8f47085a3364402831d0dba09c42b28dad0dfe11840728fce8acb04e421b8f47042a15942f5ccfb162e17ac35c85291666458420989a28bd7182c599456582723d1c10a8549086e159440185250d7214343058b1c8acb10dc40188f7159e26c47268b0e8a4312b4203440388c601ac00c80811b0a04d47a38cd9100a00cc18e86dd04e2100c37987f288073d1c10a803302720c7436e87e301c6039430086990de6100c20286d51796142c13d85490a4a1482231c6410c86118a290ca0717323c6c56f44638102336400c8805085a04d401980351e8e04e418e86dd086e162c82080f1083709c411ed5b519f503c621b89f0817709c42014081803204d4040915d04621b4c368813901e2191c31e841b0d0a23048a3864b047a02ec53d840907ee0fd478f88332a1a118c06a80e509e64e4441482b9216609d403582ab079217ac290928d1092377c75c879d2a6a23a2290c06b07922254a9a85210aca2eda2f5c06b05560f242f5852b162d17ae44a852b0a432a146ef8d8d0f3a16645be844916dd118e231883285574cb455685eb250503c600c81350102148434391b514f6457418f823101e21acc155813900d6194432a86d10792170493588d305061a2432088252a1a3c7c204906101ca13cc85986a110e649bc75b88e72a6a3ae2473cba323962e82350c3c9031209e417188730d42571c59991cb14d91a861e488950d424d3244acd1b1de2)) (q (ReplayFast.packedGroup 6 0x3d0c974866a80fb00641c3807d0cad03c6353890a80fb006413b8019070e01ac03e87210dba419a03ec019070e0e1403e8ea10b2a10dc07886fd2bbe1aec781407d827e01f400c826f025a099c1398619070e01ac39083850dba0cbc20d8cd9063a0c2c0a08a7d04b217f4312859304921b5479a862f085a20a438980d30552366220dc293025a186419783c91d7e159c2c9824902da228468c8ef31c2e05d427d407d803209bc133827300d60e1c1c2813f025a186436e832f0bf601f466c831d061605042c98249018254244ae95b50c4a106c216cce51a0233bc0fe824d0efa1cbc2168041208510b632d8caa80fb04b436e83c91d7e10b484493d712ba164c124807d205a249c19c95b4885b3afc1e482490b2601f4487441b9162358c5374403965e2c5c59988b9161510068a78a87006a106a19dd02126210c864a18d9712950c7eae095cc85bf013404540818c060202155c14121e905a615581690e550aae7728d1308e23ba2130cadb1f9d05a623b84691a290206408849d0132574203ecebf265a2afc44891e28033006403e80810262194409f913f0ca61642070c851245616aa040c0e1063a1b7400c8cd92ae605a432a80810de6416c6d68f47047204fc20085251156152442d416981c20c7400c8131061601ac03e8cd92ae6173c200826102d21c5c190846308aa561c48d4261803203840948f47046e336440895730802020418e813100fa08e409f86dd075a0e940b4871710ce419c190866104c225fc21b8717080e1b2c38585491006251a130c07d0032038418e81310e2e0c84185806b1f8e152409f8f47047210dc1138129046e1b7413686ff2b6656c413082ab07aa3a52155cccd10c2381a130cae315e23d7456f4179995e362a0b4c0e11e8e08e4040865681c301ac1e4801901c20cfc0988239025204fc0b4865502da05e41309573019a202c9b5840a84c30064070813f00fa05a432a833f0472219c33c8437044e4574040860110aa268403583c90032038409f807d02d2195419f823910ce0204113915d0c02215409881790dba04a40b686010caa19e421b871704e2098420386cb0e16152420583e5128d098638b84050dfe17a20bccab913be2ab420884ca82d30064070813f02520cfc11c813100d602040b681792ae620840b44179825204c4379813f067e08e411b82150dba00bc82d84050fe6197c16f8bdd02f245844b34179a2c228220b4c169079209c413081790d6a2652130c169079215242058a7f132905a69969281265a2ae48498e7a81c30064098833b0032020436888172ae6008418f807d00d604fc0b489ab0c961c5c49c865504c2215421b842d095a03841558321aada4daa155c655086e15241e4840282d3006409f832101021b4440b957300420c7c36686d300d60f2436e81690c9a15844b085912336117496b82ab124d0b7e97e8a7e82d31b4400c8081102e55cc32b81690cf61fc4232813f064205b403583c905be123c246827504d210b4a1f86670d6a4cb477c85e513290b7e00c8081027e0c840b6806b07921ad457e41698102195c00c86d1102e55cc18f86cd0da601f403586dd05be12b4a4f870f02d2143e24785e882d305a4aa6820b268609e20b4c4bb02d10b7e00c80810cae119409f832102da01ac1e482df0d6a4cb4287848f091a121c13a82691df2259c49b892d12264bec6c682e924c61874730450f80d60c7c0408807003204fc36888172ae6195c29282df0d6a4cb4190816d07922a5c28781791329143e00c807d0da2205cab9806b265a0c7c1e48483091210b425485cd0a1e0994a94450f84f24d0c3af866c85bf006404086d1102e55cc32b85250642008418f806b097602f40b4848d090e10b4276869901c6436a0b4c2d502d20b7c13c40818032020409f86410c7a04c48238f4719b255cc200850f0c8609c44b085911f8e26244b5897b253a22c2292c4170cf212942644463836e0e9c0e084628a1f00640408131208e3d1c10a863d027e190432182710b22358c7e3896d231e262a231cd031c0a369c9e28d5c810300640988080817729f455540818032190c320806b027e0f242c88ab480fb006436e807d19b20c74ab986010176020433a866b080a18fc32886f28803069428c84ad0b5d020603e8019063a3364ab980bb11a604c47a38239027e01ac136827104c6020432a8641086e1634586840108aa1184a66887d0e391156073914a810301f47a3827100320c7466c95730176234c09482370472089c098813f0dba020432b858f0de6416c6d6849088030c2c7e3892281031b7432195b5086e16547508080817702ec32a80bb00fa0c7403586dd0ca6190c39084550cba0e9205dc01900fa02ec328831d19b201ac36e8641097611541d38841080207048e4906688ab41f4170914a8803006403e813f017619447a38239086e190425d826304e209b466c831d02620c2c035884109e2200c6e18b0d14c502ee00c807d063a04c409f8ea10b2a3d1c11c8cd92ae601ac36e827101761aac66540bb8cae1c84315862520ce0fe4040ccfb01e101f600c850f00320204200807d004200cc01a88d30cea106cae884ad0175100631f846281770a4406980e3017a436a040c08100fa234a040c01901761004040807d0c6e11542924637803201f405d8081027e18dc20080350cd6) (q (ReplayFast.packedGroup 6 0x13ec4a74231846218f411895372b01197e01e94a88cbb11742b1462d8c5a0e9a32dc6750836215c2568a9b0d22172a31bc237044e01ac13181250b82158c4ed8e772985189e85a866c8b2b194c92985948bcb4f9c1d34521a45614822e6c3c728c5165653586f68adf090443645678aa249fc1af81e32202331a2b2c25b0aa1158e4088659006d158692185cd1e4e54822a8d09b26a216aa1c2c38528a1149e01b84ad1625106eae8809910224c7401b43ebaa6603a2118c41b004608c4035840107d600ac06b8e7724a10fae2008237044e085437e841b07d637d4923840916ee183c37a89712521132e2ac8b9e893b0e8447a445d81ae39dc40b816b26b110ae13190ea883704e41f5c6fd00460c6c11886dd147e1bc412e85fb27ee01ac12e86f10dba17ec98f831b06c248bc0f085490dea04c409a8e7707d63f043f986431b5a410431c95830d2d0fae18d836100d63d1c7f183ea88034f8401143eb86ca333c13c43e589e654321cac64324d90e163679360863f549c26442f3a4e21bf212ac36d004508c61b68a7c80fb33649c1867913f901960f881eb1389008e03e83eb00320e1c032823100fa008c564827b00d62bec5668f21155508c600c838525961bf2011c07d0ca6008a0d3c1a7047a07c44e2402380320e141c3824900d6019400c83871d7e008c118932d00fa19d42008254804700641c38ebf070a4fac03e867500ca08c4200806b0046095603580650792006413b892711c20f92032c2f300fa191c12a813f0dba01f433a914100320e141c3879b00fa194c20d8019070e09540328b9b0aca2f72032c31d00fa01ac18f8693072a3664333807d0cea132420b8064883708c4941439580d60c7403e86931b32199c00c83870cea08c426486f31fad0c7e469806484ab01f4323831f04aa01ac18e807d0d2636641478cd900320e1c36e812d12ba0504215431f80fa194c03e86dd29d600641c383850b2a095413b95c1063e32dc67d856f2b3d0956118806b00320e1403e83870ca6191c139826704ee095218bd14f214a408212ac6dd29d60c7466c86dd0de60c5c12a812d02822044a5c4255872a4fbc37994ed0b26092412a43958cea129ca899558862f1b7418e86f329da164c1248cd929e60a3c18b8395025a05044ae8842872b4fbc12ac31f121a095218bc31d29e60a3c33a86f319b21b744699383063e3cfc36a86690991095666a8e031c5e37fc7128e1f110611ac2a2423d927a069c4d642318c7e01f600c838704aa01ac118801904e60e1c03e932d159a2bec5558317231a287c11e827b072909565f1807d80fa18f4ac0423180fa2c7c11c805700d617d418e82550812510c326863d00320e1c1c29581083638d401b842107f22e6cae092eb0461106e204812d022e044c7518b9b274608c6978886280fb01f40358019070e1174118867b08362b3457d92171555117600c838700fa01ac20d932d25a901f6179845d027e00641c3841b00fa2e6a032c31d19b20064035833d027604a4032881104a901f60358019070e0bcc22e841b17ba0c7466c807d067a04ec094881104aa019429284ca8837106cac042f3863a01ac1188289114a0bcc6cc4255aa120a3c12a8d9888bb0c7466c841b00fa00641c2838700d61b74137826708ba04b40a088112a1237d4987445d863a117424e958117362f74265cb6d0826431440a449d88c64d2c8ab8d5b1f0e158a231c057009e086222ec90d2b02287c5f1861315f510b639090668837190c03e4339976e26545cd855125a50a7e04f829e8617539c07442ab85d24bea12cc92525f501f600c838700fa195a126c533063d08f633d943e8427523c664417981ce097a03ec01904ee084c118817900fa006409f8d9f086d084e0bc807d027e04ecae691ef086d05e600c807d02f20e1c75f867b025204ec19c813f070a0e1c36e8273287e0a1c2c8823c82f301f4094801906720cf409f806b070e0e1436e827304ce05e41e48ebf0b2225840b68cfb197a243c3158f491e86277c55c850b296a25542934179825204ec2fd86dd06165424ada859112c233ec4588d6316722b444f982e9251101f603e801900d60e1c1c283390b2214cc823817907923afc53e932d0426189c317936e82f300641c2807d00d60e1c2c890470a6604b40a0833919b217f49b7862f14fa05e475f421382d236dc65a846b1b7105e64ca821302f2273c0f58afa842729f40b4cbb708ba265203ec01904ce09bc139807d070a0e1c035833904b20aac1e48ebf042629f4996824d006a42240b4845b09de178a126c06b05560f2400c8387070a01f41378267067209cc12c821314fa4cb40968ebf0282186436e832f2b6a05a429886250499084e75f86190dba0cbc2fd90670cf242ac20d821308c614c431286d5243a52d431784c3085a29f44ca855b15c22af44de91ad1739118e29a94c50d963d0c3338638855701ac00c8387070a01f4139826f04ce09640a0812d067233642fe84632a1229f40a0812d19b2186436e832f12ba0aacada8625049a3afa22ec1571555093622e849d19de339468090bb222207f4126829325c61df43bf89270e5e1e4c65c8ff719a9127622e842c88c700641c3838500fa09bc133833904b205040968cd90bfa542420d445d932a156c5db441b92ba037c9c14259863e3afc2fd8cfb0c56) (ReplayFast.packedGroup 6 0x215a2f5c8e5112621d22f2c1cf1f590b2e06a920080230b2c00845cd812e467a2e0c0f7295d0a9608182a48b7f044c99c430ba35e4da418545678db64bfa17ac28911860ea489184ed05e9158633d828919c2517c34b95d88ab3104c2078b16893b266c04f8a42880b0cb4202445d9c6a54f2052c0f3014910ae215855d0ab2254a215ca4512f1100e0738f80880315dc2f443958c7a28fa1b8d26506e22cba11bc513046e52e21bfd4d906fd0e1e9838fef06bd0dfe98290da86e315645d4436d84823b7c7668ed91a1a11bcaa8433f83c6331a155c6770db2170a150c4890bc1095659784fd16b908dea2c8d768463129c90e94cb2a1a13cc0728a3284571f74866422785820f543ca4153957e2ab422489e68283129c90e84bb113d04ee244858a827307f410d886a826327dc22489e8825b3e447df827e8253453c8f3866e81731fec761407d8d02229a035c6cf0cd5016e19f822b2705008e505809f169d006636e806b0462006402d8cd9063a008c1b686f104ba48bc9f08111044e08dc87587f70bfe17f409c81830c8636b42b386410c721a542b085e3246d016e12a801900d61b7402d802306361bc412e922f2b72059473b83cd26ee039c170839480b7095400c802306361bc4a45401980b60e1c00c802306361bbc0988371025210aa00cc023017201f4150805b0dde195418d83870c96006403586dd21c20d941b08227030639dc8f28fd722e61014a62407d804602e403e805a8173016c377831b070e04b409c90eb04c60dc203ec6ef070e0a84405405b80b6008c1b6831d19b2006405c867f00fa55cc46984a50d2213340e080ad0bc901f6011805b0172006447d93e1046e089c66c813b100a234c348807d0b9a48ac2e5913680fb02e400c805b00464f841b688fb044e01f4a04823104822754329858b1dbd04ee011836d0172006402d88fb27c2089c03e9409046208dc0a2858f2696045c9d188c48173016c01193e1046e0db466c801900d61b7405c8131027e3704ab9867920ce204446984a50a4a1c84a8684f30b22178a05cc05b004608c4a9b94db27c208dc1138215063a336400c806b0cf201f409d88050b82234c25d80b9099904ee0a2934b022e0eac9d1827b143e054c14e82ab126d049614494f280b7006402d806b0046536c1b6813127c204ec09482270cb9016e0a0812500460db4a6d801904621b74200805b281218dca878996867311244a84135a66e2cf2092c0190cf2008ca6d823102820ce409281350102205c32c8a7a82830064011836d29b601ac09c812d0282197411393e0862f0b842a84239819a022a0a9c7ef172645845c640198472054c12a823100320c6ca9b813127c204a410a88f10dde10aa150c26327c108e609f815382a6100c12a8f47046e08e4113831d19b21b7422e82a10cea0c5c4028125095a1fcc20d86910ca610dc23085ea862f0954150865100d61b740a994eb1e8e1174118831d22ba3cec2c78fe90d4d0a8622e82550032054c7a3823719b2100c18e86dd05421bbc3f981252b090a8618b845d080609540a98f47046e08e41138215063a457466c823106fe2014092849d04f60a8224ec8f507490c5e22e82550032054c7a3823719b2089c2018239042a0c748ae823100d61b743328317100a049430084ad0fe6215c2df950d0e1e40cc21b90a50bd50c5e9a583ab04f60c5a22ec25502a63d1c11b8cd9044e100c91586dd025a4e0c22e94eb0cb51176201825502a63d1c11b8cd9044e48ac9c184ad0b5e04e4096831d00321274131862c86ff01ac118825502a63d1c11c86b5063a45743cd86a706fe2e1c03286a08807054c18e82550d1e006437786b31e8e089c66c8805046e117433286550dba36b411c957f100e2a3c20146b384aa054c7a3868f044e08dc22e958500311996882958488bb33640968df51022491401143178cca287c78d86b285430a845ea91610e550a8635c8b6313920a8450b4153862e195412a80192a6e054c410823108b90c5e12a8019062e054ca6d806b10421f8c11382370f39208600c8513237a28440968fc127c10c5e18b823104aa006409c953708b9159e9158e7726290c5e118831712c2164441084370ff6570422f8eff0a562de45c9844916290c5e0a9806b04aa00641188317025a0504410899f0802098c29985130ace034c045894c90430954a9b80189017006418d8f3b06c9201e0c192aa8ff71aec42c415382a6095400c94db00d6100411382370d1e1e76ac28263024a1bbc18d86dd06ca0d840c18e771ec2475c8f288110e1e1014338468f84aa0064118953702a61176200821511e1054e11882550032536c36e831b02720504096806b08ba20443fd86ef0d1e1004113815315211a3e12a801929b601ac11881390f3a19d4328945313aa0904353859304921a3c0328e2c8ff74fe436a82570ff51e760a0806b04aa006409c812d08ba2044a9b831b0dba1f8c11387fb0f3a1b523f1d3e100311e7637786568ebf095c12d8fc28e572eac5c69165178d1c765458b6a8d73183435c85ed0a522e4a35fc521006d1ad65778ad915c22ba49028adc8d670dfc4c846a78d4e24f21bfc9cd03d60dfa353c91512be242c82889848d1f1a3c4f246a18bba184ca0146658cca2bba347c9ad15b208f48ec466595ea2b6471d8adc8cc32ebc02794e089f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159e9d492df09910be637783c484774bb42b382f90b21049e31e85f5085e049c2fc823b1bea2124901483581be3eccaab93ec8acb13a43ff422987ea08a22b1c6cf067e4d642b288d48687082c12d86ef0e161c3c32a882b2bb222e49ac8343205a04442b147f38dde20ac42d46278dde20ac09e82428bff1c641f341ed83da3dca168c2d12ba504963009349024916fe37888548ac319ec25683e50bfd0f1638b883487331b4c1928327205a20940a142ff86460c0434087d5223644ec14480ab078e0e64313427d8646446c89d83c50732158417f827c873318040d08811046602c4a7042f98e3e457c9cb82f886ef0c8c1dd8376846f238411b435190560e64132811906ca4ad409e886082cf16fc3f983c30cf200640b3875f26b209941a8416781c6530c1af8fc302ce53f23f9c3c30cf20064378825d260e050c2188a488aaf27545e989cf132a155c5db4211842216fe17e93928423039407183c304221c3c1f342118d32084425780350c023f0a2abc5571ef114861f29020844b0c94112449d8b7e0e6220dc24113aa15c412485931e290e6617e8307239d0e5e25484192545067e0cf8605072e0f0c1e0942b0db60e0419f865710ea04f40c881a310220e6424e867b2bb20a1c2ff90a90835127609e83c310ea068c40883c10a4212ac25680e9006e095c24e45218db60e04810928f07c9127636d838100323df4043870f0fe50e661e182fd205e12ac81090a90ce60e64566439787860eb4a1586f104ba17ec9fc830f10ea06441cb8acc833f144c36d8381033e04f424e88aa833f14849c982fd033d148636d83810c0a127419f865710ea0d7c9ac813d03461482472d30b24fd230638f88c091c31b3c46a81191aed127612e86f12a2a127498a830b823216aa17cc71f117a3df4458937905f209941bf88a70615201633c871f117a22c47b1902f094220148e648c1917a22c49b4902e915719e4455886c8d5f15dc231c4631041159e2b3871f26f2199435748b98ca21b3c3af88a691630f0c1f34861a85617fc0cf90a50b9613cc35f80e710c210ea203c67908ae1294203452184ae00dc2ff8419284614823f9d5d90fe609e2357c71f117a50947be82f907861abc1bf48aba746068c04048a78dde1b5c450c6cf0da64fda19fc119067e21d244ac32123951afe09e812b10221afa359c51310da44dc9d186d102320d8c3598f6c9127129487f489181be220e09e905890c70c9c088886290fb007481686d321d51fe6191911a88272db42098b9a8b2b00643fc86a90b2a17b44418b810c1621f444889ed13d648144f44891842e0ba451348838822103c5a447f98c0a10dc00c865711de1bbc385870f11062a3c67d804704ea22448e587f9101e28bc52848919ae623348e58a0091073d0ca4791970cd521f69308b0a8ab3156495742d589760b522cac6051346104c2ca45c58b5e17122b8c571179e564c59c402d805a00da112c22526ad21b689b921d298e4e8c81f81df103904d609a8be08c0f21bc436886f22c2181c4fd840f13e521be43791cb1431181e10b86071482474c51b48758a2635da439c679226e129c1f2486f901e472c52b486d966a103c5b3486384ba48ba1ccc27b041621bc1cc48618522553242dc05504851fce02a87f290b3291c42bc8cd14712156917811121d50ee606a83b890a71a5c8c04027850a009a128c25105d5213600d802f087a4d8a424c41d11a6129488c42239bea1b6c01b8843083a234c25291970445210632e841d094a0a9c267483d879a5352415c031064a095c8754825aa0643d2410d52f1efd04de2bb801908463dfca5f81371365205e18087d4901740347ff44278166109a403c287056d201633c84cd0cd64344056881c8fef06841d547f3840a090a1f2c3e50cd51e7625280368f2b1e7436787948bff4d1c2ff4639890618e23f8c679094213223f7cf770115115e22b87f08fc737d442141d383a6283c6bf41d3839e074c6d947dd81fe03dc68542f585ea1f523cec4a725d5172633c85c91fa250e23cac4a7243a20f48ff888c8e57260437e46fb82224a5237bc5d518f91ae617091808d6b1ad484046b78b224bb2357c51306150dfe8e7837f1f091a9e8ac85770d4d0a9614488a529c2197404a80b51f7626a422a82a48b9b0a2432e912322360ea435785cc8d6b0a3c4d446b38a2621347af46ad8f6e41a22f5c4a72996230c36785ea8d4f129c33c8513084640849d181df12e51a8688d8f71114910ae00c9065085515562fd912a88573edc37c43718aaa190c21583710df9155637e86a10aaa0f2c5d846a188560f2c5e6468f8df629322cac40f162115764ad8965081a252a190d577064110ae53e842b271a4b3c832954f0df910ae2158a7d271a0e5448e94a30d6d12761b9825d2a2a4c1c7f7442b8b2a29f41ca86f508561a843218a3e88571a3c53e938d0856127441c8a0d0d6d12761b9857727de27444908a4d093a15746b3442b88561bf2350c37305fa1a84a1b82788d43337c85145958c7e1a8496785948d4318fc329925308561bda347c01920ca246437e4343a05a14d49da8142805b00b4a22401186860042332c6db20cd1976300926a81bf145406f415580ba055232dc12b0d5902a606680a884130064104411d809e047232cc0fd1e6d18de1e989088c5b1c3cac345ff90a2) (ReplayFast.packedGroup 6 0x199c6bd840b062a0b3c4868e09199a351ca8d84d7011a394a0d1c1132612554c2b1406785263e6c0a1804f121a019a0cfc803048255443308d0f1c1e3b1476d8ecf24163a749c8805d01ea00fc03b84d706b2379c3998eb9011e42e206ec14d04ae0974134826504c6202406e94d708be051c34386570dde1b5c12d8fe709a2200c0278df50286440c518811126120d8c3318669114a1acc1e693512aa207146878e9d1c8a482c7678ddd1dc600f458240dd828e195c37786b301b906560ca814d04ba09a40cf858d161a165421b8ed908363f8427d91bb11ed065612e86570dde095c134826504c6067c2c68b0d0e16390c6868e9b0e1e03dc01e8147036e159c84c8da12b2227d403b932126821ccc105919903821d8c1c883591bca06546d8419f84ae067c6fa813d0a261b6c12e86570dde1b4ca76851504d2053411d82571bea097432b84310a5e013c41b84d0833f097432b8257033e49140e9814d0346097432b92450db61bbc19194ed04ca09a412d860104760cfc1b193ef078e041c07484ab2496200c6af89f5145a00a4581423b8482492c4019551121a383a111c24109f64c4476d41a384ba195c92282570346074e30088828347097432b86ef248a098c132826904ae05343598679246a19a426480dd84820d0412684310446042408881131f8e074c9888d0f1d3a391406e8db2833f05340cf81a304b6095c148825d0cae1bbc109823b0d7e158c3af870f1b261c2a11dc25b04ae0a4412e82130cae1bbc131826504d2090409e812b10221d7c387870b1b26200caa88d0f1d3a3a342e08e44846b535c22f41a3829a096c12b829104ba195c377826304d21b6c10981a3133e158c36a830f049a200c1998a3883470904a6b93ef249637b20cfc19f04ba195c12b88910e0619920cfc14d04ba535c22f86570dde09a412d83410d66199412087030686423c84d88a324b23f1c2b793110fd63f6c480414d817e193405f839506e602fc36c814d0aae067c32581a30d6d067e32583730b260924323819f118a17d4436414d817e193412e80bf0c960dcc11a859112c2051c9768647029a28fc1b992ed04ba192c462942b0bea19dc3af42358346097451f41a3817e0aac32583730b26092441a8647033f15c476c414d83460bf411a8808817f0dcc038871f017e05344ac81471bde23044588f7d100a0dfa0b0c21b0fd1053603883731d2102fe03880bf0e3e1002038c0bf0caa0dcc1a08071029a1e6c2c793ad028e045c0888113036e36c46f2826906be0f0c6bb82411dbe49e47a9848726be05820a6c373017e01c436d814d0aae059e24787ec829b09a4038c0bf0c8602fc32a837307a60d04162814d0f36163c6868147036e059c1e190271c1a01c46d84167828e0d7c08c86fa829b08ec05f82c506e61b6c2ab895902ce19541e1814d204e23548178309072e4e2c1b286df0df20dcc0cf8bdc86130f7c332849c82cf0dcc183830905fa19541af8119204e0cfc07281e31e66059c09e81c3017a3dfc2a4846509060c9c6878e0f1cde3b8c76780f50a89059e1b9895902cd0b16132823a8423247c48a416786e6059c108423b817e19541b9834104760f0c1ad83510f36163c1624351817e19541b9835b04760eec1e183c1204e2354947835110ea4774329810701d212ac2904351947e0d422abc6cb11410d6e11d83bb017e19541b983d30682228c1ad879b0b1e34346d88147036e01c4706435b84760d6c1a982570db6155c09e812b0fc5155e11d80bf07760f0c32a814c86a309044ea920b132905360a688750856155a193c6fd13a9094621589d484770dcc1f1416786e6059a05fc32706e602fc378823b0e3e09741e18351205e094446a85e709e640e2128c3270786409a05fc23b017e09421a8c373117909461b9825111790c9e11d871f23b5094e73384e31cdd09461848656847702fc1b983d30b26092412881b704760f0c1dd82530cae1864378825d10560d448f59027245e0c9c9d6813d01160c1c138936486a30dcc70683b51cda34341a880f505fa4d0c8178e8b09a61f921dac1c9038e36c408c8de486a30d04162d0270fc1094e1b9913284770dcc11d4251817e09242c9837307a60d0416291eb1ace0ed41e083bb1c1a03bc1a886190de209744158e6d04a60a4c17e8e9b057e0942129c37307a60d041488e8b04a61dfc3c993c31a4d0ed61b982490b2608ee11d9142858b02fc124859306e60b141a8d1330cad0b1611d83c306e620ec1a08863204e05340a18ff3009e15ba11dc37304ba39b4378882b107618641e983411d6e54541f193df02320bf49a187811bca0ed474540bf86e602fc11d82f9028d06c625585a8817f0dcc38c8f690b1a17fc41e80bf223a3df49b581b0846f018434241b187863da42c683730dde19049cb867b0c4e0d4413c40bf907a17fca77837707860dcc7b4858d0dde08dc0d88241078220ac3208f6104261fcc424830704ea4e5ca8380bf100655447378d0f1d1a35a47228fdb058a03b482e484986e619443208279251e57647ab88d4907b09941b995ac8bff0dcc2ff478988ba4c34446468584060b143c440719fbe001403842dd85ba20f220dc43717422dcc58e92131699068e11a83950d0a18f417e8f4125f2106c9c980b104ae48ac6bb81a30bea158401b45f9a14a4ea422f83ff0b51)) (q (ReplayFast.packedGroup 6 0x41472f86671cba52b42a2456f9cd612c425a8e690ac70fdc333843b1cba18548bc8e308ac301342a88247896212d473483f7048d1546229854584e238c2293c6671cb914963db84968a4306dc0dc8ddb0226206a272c8a91bb512a60c19026893b0344219445d82e63fc4a80445999ce113e9dd843382e6409ca80442982de540220dc96303de240a205c4a7262d0fae0d2828907d50c0e23c8e4a845b4c6408983030bea10cca21822d100e00da181c41f112506fe18181be87d7554c41343df8356149a1e8c615086d0f3629c846923e21ec43d285748787169497743c187e212dc8c392b901450eee0c483b58a664d3a1cbc46504164b7c22f803302da32f21cac52d087901e600f93d8802b139430e807910d600540039413089d0dde07a8feb20010d26674834886e329f455343078ede1d940858197053f165c1204141a05e0faa038c3bb06e650941918e3300320eec1cb8071244606741918e33205e050403883231c6620ec964801922da0a3c1dd8377029a04bc84087f10a4a107c32b4141907628fc1bb83bb259220ec1b9839500e250ac1f3870f053e17d432683e502810a7e1e9837706460eec71992c910760dcc038942b07c606dc00c814d13aa05cc1208eb91c1e195c13682750396119472292c31a1d01c61dd837300e20f8a0a0c9d50ae23b6a038c377072a0dcca13922307760a7c1b8807102823b5c92d8d6916da12d476d4071a84e0ddc00c8371060e0c8c71992c9072a20ec8b6828f24460b5c8b48833070601c45ee86072472104c4374371860e0e54a13838304da0dc21c1c679113d0a7e136829e82830e0c1ca837310764b241da8140853f16cc18382e3072a0dcc964916d04f6509c1dd837707ce1c3c1da866b0d12227c92d8371053e2874a0186a2853f0a7c4a28e38853f271414f8b5a876b1b3c36485a920fd0e561e0826507820ed41b983231c66488c1dd839487830dccaa243b5864638cc00c83bb072e488c0ce81a1064638cc8b68373051e40bc254803704ca04bc4ac4397a71e05321cac95906be54c483c84ab205d0e0e83c826522410dfe09e8df486db161c976436383ca3cba1adc6f90dc62c821a8cf250df10a768c69171053908e600d8238847f1be43708b36845b08fc1168036868705d4699433f8c3a13948fd433980c6024c26e874e864f0afc3f443179a120c5668785991985090e53e89d4840b081400c824284630ef41d341418cf208c40a0430ba2761b44a6543098852281217dc21700322882179c4b91e7241ca169ca6b26b50b1626a84b31ff50ac61cf917e849b11fc96f423d8eae1eac2a084e328c21de211dc03f00ea34cc07a8dfc844700741c1420b88c2117c06a949283a71bbc22c416180ba018c68340dd85e6019205cc2bf02c1019e4a9898f089225e2032c067029a0d0405c80650c321bc4320882b049239b44628c7f0aae218c2df8ff3064606dc06e8da1029246149498ec30072390c6b387fb0962074c9d68d0c83a750bc076940d0ef90376816820b24ad019605c8067029a0374124865700ca231463f85570bf2534c0e98da11d861fec33f8ab12b2201243f741d3868240b419f835f0aa2423c17d808b0fc1037605c8067029a1bbc32888a71056074c0a380dd042347ac0cad3052759037606e86510dde20ac0e98b0d1d9a368476183ef1cda051c1a081952b223474770827d25a20c5c1af83870615074e377870b0e1e21f429a81a3112204ac82c8f9921d60c8c0e9820b867e11747b6835e83a70fec1e8867101ca44c447241a3a9ae050c51893528173019c2c986ef0b1a05340d181d3009204ac04590eb01a6034419180b883a7068c2c986ef00ce3d5c02494d72509068e0a680670b26065436b81a2832b1bbc415865110b609e445788e5204e1f647f140dda91e118492280e701ca02e61e688e480cf019c37a859324e209a4686805d04ca3a6c1318c7f04ba195c0a680b905261a0406e82b9038238346f28713076a023c76c86ab256e3b8206ec6f50b2649c4a7440b980ce1bd42c9927104d234341318e43007a099474d80f704ba195c34d825b04ae02e40db80dd1b42426422f959100ee1cd439d87410f2e1e0c7aa8d671d164a4c105811729a60db206ecd0d01ee04f444890f525be0db48dc82910f223a2a05cc6f50b2649c40a694e880cf019c0a680b904d219442c9824906023a6c3408293118a1a6c12e825b04ae343407b8065210e17e491594d30aa23adc16082ed0f261cdc06e8da11d86564401f807681bb095c91594d322aa04ac7cc85630f1219aa032c2490b260194a6b845f1d9902e613480670ca205341248593118a097412b80dd10b6390c1088195086e02e20cac593067e3f1a06ec2490b2617e476680651122216c6d08e432b222c9459840658492164c706823d2b32019419c863680cf065406e825d0cae1bbc134826504c6019c2c68b0d0e163b6438784fb05724a4c0cfc1111f8d019e0a6825d01ba019c12b813d025637d401b819f29a6158c2b0419f84ae053412e865701ba09a4033812b027a00dc36b8223033e43d40d1c70303fd067e37786d71b26416c1ab8fc680cf098c132826904ba195c37786d704b6051ca6b845f2496200c4a9819f067e019c81f88290562068c4528143007240fc41494d72496051c8aa833f0a26200c1698cc50aa2) (q (ReplayFast.packedGroup 6 0x39b40058e6b01d606647328009096212d473483f727920f0c2cb8ddb0372071c24581970212042c6cd817f1fdd122e26b80630bae1dac3b487630f921d443b6946b05ce07da004ce6b09ae37ec0078e6d0016151406889ff0f861f043d787b90e82122c004844d0a7a149e81a8d9a891704046a78dfb01d603440518527036e113e0dc8597048f44e46ed41999bf604046a785451cd603ac25c804313fe1f0c3e087af0f4e1d049c288010146366c28f81b7199d003e005800f1cce113c6a78199048e399473584b90ac5091e0cc844f1a9e39ac026848b048e06642278d4f001e399c00585639bf639ac26b854501d6034481f92430b9e165c28187c10eca1ee43a08527110e001473485a50a4206247f88ddb1982065a0ccc00b089e003c7338dfb020f353c673803b1cd6135c2a4854501d60bcc083845d0e861d9c3b887bb0f860b8c9dd873308b239940cc8503202e12c425a852d9bb60ec69e78e688333023473584d700c603ac2e78f510b2e149c25a8e690b4a376c0dc81c703e606641d887d68a4f03ac06880a3110e154222cd3bb0e6a1ddc39987ab007612e49ee8f6f1001113e00585450202339c6fd845d200239ac005800f1cce135c2a280eb0e661cf43e4844f0a1211462e7903e889f1eac005800f020211740da8e651bf6040c72f8ce71cd6399c26b80630a8a315434d869d1ce212241028e632152186431290130a5a45247344205875a0f5485c83e310c906d66fd81031cbe04046738e6b1cce135c031854501d600fc88380750c321ccc39e87370f6e1f240da869b0d3a39c48548e6303965204a4484511cb906d67358dfb0206397c26b80630a8a03ac9cf85091cd2173c45a8ddb011e071c7d8953f0a4d003e00580d518aa120cadf90a48017002c7358e6f0baa37ea005ce6f0016399c0078d4f1bf6081404680631cd613642a280eb039a06d472c874f0e9a1efc1798fbd0a06339c25884b5097204147348e651cbe01342468562836b081473584d90a8a113c67381051cbe0b0415e8e631cba11643e187c10f5e1ee43338e6907e612d49c09187092a15046ed85971b360e840da44598a8a39ac0758503096a11463338e68889f073473584d90a8a03ac06a82f30f861f4428184b1096a12e47348e6527961e2a179c06d0a8a034422742059cd613642a280eb040a39a41f984b50a061f043dc8496840b39c41028e5f020a339c6fd80630a8a39ac068845905e623ac3e1844f8e6e113a179c2051cbe37ec0e6810519ce39ac26c854501d6035434582f31cca11443e187d10a0616ec25885970f1511462a280d10f5e1cdc22893bb1b3605cc81344599bf60234735854501a239643998458840b02340318e6b0a8a0b0c34e86591bf5033e0b98118801f002c73380631cde151473581031cbe37ec0078e690126033c73882c30d3a1962067ce690202339c7358e6f0a8a08140678e64840b136401f92e0819f39a40498dfb039a040c72f810119ce018c7358545040a397415e8cff019e1962102c0531cd204046738e6b0ade17fc1538615040917fe673865f1c6115be73584d90a8a03ac399873d0f561f248098509019f186434d84ba801f37ec0e681031cbe018c73584d90a8a03ac007873d0e6e1f24a9f8f2b0a4d003e6fd81cd0206397c0318e6b09b2151407580cf0a063cac2588e710cce397415e953f001e1ebc2b7400f9bf6040c72f810119ce018c2a280eb001e00241f7874d292e39947de8e6d00a612242b1456f8a8a39ac0818e5f1e5639c426c80eb0a121a6c0808ce70fbe186425d40cf9bf6040467380631cd613642a280eb0f7e189c2ff400b9cde002c0678e690ade353c313c1030c4d15be737800b019e39a42b78ce7020a189e72f82c3057a149e2938e708adf033c73480c51cd613642a280eb0ade1ccc39e87cf0f92140c25893cb0b8d17e60dc8dda8adf01b42a280d1089d033e73584d90a8a03442b787c30f821cdc3dc8741019e397c081810508b2353a067c5451cd60b0415e8e631cba17e46a780cf1cca4cbc8c58ce6819f233c65485970b3206dc0678dda8bf315140808ce7295605cc84e95008adf151473580eb0a0612d42598d4f1cca040c72f82c30add002e7358e6f0a8a002c6a781010206339c72f86271e5617e47388e6928f20b14732462799ce01746fd8e6b09b2151407587bf0bff17fc7d181732a02181e08c8dda8bff01743e187bf0e6e396400180748bf315147358f2b28fe39c22fad1131cd9002e0058dfa8adf51e4738400b811a39ac73784d90ade1edc72c800b0bea39a425a84968beb017467380871e8515be2a28e6b01d6035439987bf0a0612e425a8e651cd2444c7a18e6d0902339c01d94948a8b39ac06a84650a8a39b4239846d1cca422c733456180be366a2a8c5211cd115162a284652962151406a8e710aa2444c73245518ac239bc73584db01d611d467381050202397c6a78dfb0d3a12e42a885d51c9d158673584db0a8a119407580d501a212fc7a18e651cd2116c23a8093096600cc6738105020247cc6fd8e5f1a9e366c2a882c300be07247d5454588ca39ac0758e791cce0414080806309ae119c72f8d4f1bf6399404685610e82151473882c30e9a071c0e48ddb1116366a2a2c1051cbe39ac26b81011a9e158439f87b71f9601342b785451cd216561f984968a8b) (ReplayFast.packedGroup 6 0xc068811f168606b473183a30646076472e80171a9e04040818ce71cbe37ec9ae85d507aa1dcca5281730851005e0018009036e2d0c731811f01a206b41d18e5d000e39bc0ec8e6b09b203ac00b8e5f020a339c02e82f32901005e0018009036e047c06881ad074639740488b431cc60b1c0038e6f03b239ac075802519ce37ec2ea801707aa07e40b980491059009673580071cde13642a2803b291900266fd800f1a9e39ac0038e6f09b2000c2a280eb0baa07340128e63241a366c0258e65010a16e43e9877503ea54040bb8008810b001c73780d50a8214ec2fa8e66809712e495d8ca8804b001c73781cd1cd6175400180eb01a2005c0fa89ef02e60f5472f81052a02046c0b54017800e39bc0e68e6b0baa13643b687cf0b75003e73580071cde1364001854501d604040818ce71cbe37ec02e85d5001e483473183e307aa0b044f7876d040a53047d188691bb643e408c400f9cd6001c7378dfb0baa04040758d9b2a0253fc3b88737002d001e00185451cd603ac6fd8563000e39940128ce7093a08ec01f87330e6a1ce43b187410ee602146ed800f19524dec0fa8d4f0b9e040c7a88e5f0b2e0f540cb8e630216122a007d2430096353c0278003022a001c7328025093a06d42a28ce704761ccc3db800f1cd603342cb88cf1cd20ff47ec94690286548c8aa4085800e39942a28025093a339c11d87330f6e003c0018e6b01a2047c0d788a90775012e0038e650a8a009424e8ce704761ccc3db800f1bf6000c73580d1037214846ed8e69023e06bc2cb88ce804b003c0038dfb000603440808d4f004a06e46ed811f28b243dc0d78049029620b40c49154804b001c7328e6b0202353c00780031bf6158c654873f0ec600949068b432486366c4188dda804b39ac0808d4f000e399465487450ee6041472f800f000637ec2b186d10d9a151407580d118aa398c1f1804b07aa02144d381f3004a0e1c6cd81571339003e00780a5020f04040e140a5801e376c0db80071cca000c6fd85630a8a39ac0758ce7093a08ec01f8c9d0e661ce49bd8d4f0ec61dcc08181f51cbe173c1ea8f511cc6165c90681970216366a007c1b7000e39940018dfb0ac61b4436686d30a8a39ac07580d318aa003c673849d00ba08ec64e87371a9e040c0da80ab015a397ca6891df1cba39a426a953e801f06dc0038e65000637ec2b186d10d9a151473580eb01a2315408281011cbe353c02184b9195206643a287470e921dcc3cb87c9205639c41a48e6307aa0b040fb81f305de05cc27c80250ac2403a003c003001e339c0038009801239b2025ce5f1bf6398c1f1901a800f003c67381011a9e041472f80031bf6158c2a28e6b01d603442eb804b036e06e42908ddb1cd20664a2c84d5014a0e441d18001000e1e3472e404b820e003c67381011a9e000c6fd85631cd642443ba87c9040e012c1fa83f71cce39a425a89fe840f39ac0838dfb0006158c848876f0e82175c0078ce70202353c0828e5f01d638740518207096a0fdc734456383960724731848ba41a366a025c1011a9e000c36686d3019a31540208e31022a012a083cdfb00061b4436680d118aa05cc0bb80251b35003e6fd8e6b01aa122c6cd800f1cda041c2b18e66820f14f4440400f9bf6122c6cd81c900da127402e80031cd603ac25f8e6709ae041c0818e5f001e1cdca9f8e5d041e15bc049808f1cd2376c08f91828adf000c0368dfb097e399c08381031cbe01742458d9b039239ac26b80eb093a003c39b953f1cba1b4c068856f1cc63ec4738839d23ba43ba2b7c06d1bf612fc73381070206397c73584d7093a017485c8733002d122e00180d1023605c418d8325064648347318fef1bf6060c8f08e6d091606dca3394c92485122e0e588db1cd50a5e62a8173004a5402103c00301a60334149829b052e38c472e820700b23eec14843bb8b2e0eea0ccc0030da21b3436980d318aa0a4c14b81988777233c7344199a9a2397200bcce7001f1514800400b8032052a004c019022a0eea001c48b1cca003c736800919ce06646a78dfb02f639ac2eb81031cbe0174005854501d603440668c550ade399c26b80171ce20b0c34e8f2b116651943df8d9b000600f485c87d7216638c473181c702220d746ed905b1ece168c9c34017801e39b40048ce71bf605ec2a290011cd615bc73384d70332353c2458e6500a6003c736800919ce37ec0bd85d70206397c00580eb18aa1ce439e87730f92338c34d8017293a398a00bc0d501a2033492194cd20fa17a4312871f20da168c00b456f8916399406a856387ea154623f845a8917003c736800919ce06646a78dfb02f639ac2eb81031cbe002c2a281b504761cf43e48f2b058a39c473483fd0c56429a1d8c4d51cd106666fd800919ce00ec0078e6d0016151473585d7292e05ec39a87390e7a1d043b987c9202e376c0cc8e65091612c425a83b08917151473580eb01a2028c28184d50aa106660048ce7001e39b401d8545292e1cf43e487350e8239ac2eb800b01a232a416285508013003c736800b0a8a39ac07580d10202353c6fd85d70332399425c8009036e06e46ed8521227239a42cb84d50d5a233a004c1011a9e39ac0cc8e650972002473381051cbe151465487490f9240ac738848729610666004918b1ccd00260808d4f011a37ec0828e5f001e)))) (q (q (ReplayFast.packedGroup 6 0x453c7378e6b1e26174418141b5819e06dc0cc8ddb0006000425f90df030639bc6738d9b1bf603d487381ada0d61ce407a80031ffa38c20ccc0cf032f015c8308097022643f41fa84390d06065c0e0863d2891065e02b906107ea10e4341801919e9033e0018e6b019e39b40cb81991cce06b46cd81af036a06e40c7894883a314ec0e841b98332399c0dc83f51cd6033c73681970ba2074684a8e6e837306d46738e6b019e39b40cb81991cce399407080031a661cf43e482c502cd06d673580cf1cda065c0cc8e67035a366c0d7805f1bf603f42eb81c910fe06e473281b507fa037c2628e68837339ac0678e6d032e066473381ad1b3606bc6fd85d710fe072407e805f07ea06d613a8cb71cbe39c479584db05861cb20d7c05f000211cc23c8e6519ce09c413a947926d638c472f8e71026637ec07f84db05861a742eb81c90c36353c88884b109861fd40498e68835b065c0678e6d1cd600040d6847919ce05fc9b541ad819e39b473581970332399c0d78e6f0ba2000c4a481331e8606b20d7d09722aa3d3a0d6ce691cde40845919079271106660678e6d1cd611b40cb8dfb0bae2cba0cbc0cf1cda39ac0d68e6522aa06647338491032e047e29e811f02fe366a0ccc003090e339c699873d0f9203841628e692752171c31584b11ce2136c7fd4197819e06b473284651cda39ac28f8003032e399c2438ce7033234ca0cbc1ad1cca11940678e6d1cd6147c00193dd032e1ec20d6c465019e39b4735851f000600042118419091a11fc6738e670346353c4148dfb0266175c08f896e8347000c9dd87390e7a1dcc3e481a30a7239bc6fd85d7202e27fc6ed84b5078639a20d1c0032776066639c81978f4a03842b9411f8a7214f47378ff11b3503862eb8dfa819f39ac28f85330a5e399406780e10962047c08d8003007e34cc39a8777100205b62418e66819f05b425880ce82db39ac2998e650236147c0018197031205b20cbce6b0a66399408d851f000600049b5816d99ce00fc69987350eee200420a816b9cce0fc40b3cf431cd1046e000846708ea399c86f8ce681c30384001857f12f103862998e651cd6147c00180cf08ca120c73383ef0236059c673803f01c234ca0b3c52f02cd046e2998e650906399c2bf852f000212e42598d4f105237ec0db81c11bb6046c08fc16719cd046e0e380fd000634cc39987390ec61dcc0fa85d51cde3fc46cd853f0b364f42067c5331cca39ac28f80030002033c73390df1e86339c7348475007e34cc25983f101c1033e2998e651cd6147c000846707de033c0998183031220a46cd8dfb19ce353c01f83430972038690d8734819f000c00089410b2613ec25c8d4f009e511c05e40a788e250a49dd40a58e6a1ddc4004003800637ea050c1470286045c29a4085896210da034c1110769001e7a4845e800705cc000800319ce001c6cd81771cda0124247808a800f04440b9800319ce01240008019275a022c84e816d262a059a001c17300da5404088845d1cde000c003816d02d604642df80e51bb641ec9d48e651cd21664012c4df1cd5001e001806d02f639b422e9501022203d40b98e67004a376c03480070012147c2998e651a820fbc00c8143009e353c0dc89c3008312e473540098032051a003c01903c20e9c088806d076a39946a0816d06824c5499392951bb6094c73781c30a3e06dc0f08e6301c6399c0e680f500ba01b40208009000e00fc0f080e501ea021439a8076810b00d47318777100212c4257919d1cd2397c1f190088083399c01f80f5008101a603684328083442c85b402580da033ca80400f896a140a001c06d02f639b422e8e6f2a02044407a817318aa1b4c36686d10006353c01d802506820d5419183250636398c1da8e65008201a473382532ab6181c01d8e6f039a03d40dc83c11cd2026c0c88e63007639bc02e800f010a002672e82c70011021604682910cce0a4c73880a1059e3eaa034c11118aa05ac08c80d71bb606e41e08e6907fa4ea47a18f670c7238c433380691cb9010608883b51cca11d4735402580da413ca80401780320522007cddb1cde003c73280570a6605247ec83ed07ee113473487ad0b321ee424d400f87de40a4226400380da05ec736845d2a0203d402e81730006411c0ed8ddb011e078473180e3009e025473781cd02220d041918325063628c40a1814907da06dc0708533000e3974163839300122aec2cc8e6907fa399c1298d410e6100261c9808f0b6e0742003d0e50521000e36886cd052d000606680d100061b340008d4f0202003c0db800702e610a418d804f0345001e0008d4f0202339c02e81031cbe001c7378dfb039a39ac2ea800909b2000c2a280eb01a2009472e80170526400411387330e721cf473187730f920ac40fc88eb1bb60b9c7d1402580ba073426c953f0e6e400200bc0011a9e0404673805d0206397c0038e6f1bf6073473585d509b2000c36886cd0da603ac0698c55041e0a44a68839d1bb6398c04783d51f39003e000800f1a9d00060038e6f1bf639ac2ea84d90a8a03ac04680170a061f043df87c50e821dcc01289ef01460004020803b1cb238c4673826b1cbe0b9405340259bf6002406881b70372091a00bce6b097239940048e6b01aa12c425a878b1cd1002600380030da6165c2d58009036e39ac0038e6f09b2) (ReplayFast.packedGroup 6 0x3bc6738e79200103be735804b1cce135c6fd800f0b9e000c0db80fd0002045473685e308da03bc6cd817f1fe1012e0208d4f009e003c00083f50096339c08a84810bc6022c99881330c7a4182025c0411a9e37ec0e08ddb038e003c2e78003036e39ac07e81f50ee21cdc025900081c312c426183b10a05012e0208d4f1bf607046ed81c7001e173c00181b71cd603f40fa877308f239b429981ac8083003c0db85cf013a0104732804b19ce37ec735812108ca038473c84790e1e0fd4736853321e64d9a090c0ed00064eec11487391cde1dcc45640e18bd2179c25f8e78809737ec735800f008239940258001022a39b404e81b70b9e000c2f181c303be0384733846d09ae149c077c1c929fe14f40b5876c81c3015c24081970266022a020c041009703bc6fd4041836e003c2e78001008239b407090df041e39ac733846509ae012a070c1b70006339c64e8e6a8083102462a854901c2366c02080cf19ce005c0bf90470aae14d2067cddb001e173c001847727761ce43b980c7a02e37ea020c0e11b3606dc0638e6708d20fbc02080430006033c4e18ce70a3e005a063cdfb012e03846cd8111008606dc00785cf0006000462a80c70962028c3a2877303ea07340e58e6f1cc613bc8ba909d241a0d749f3812f253636b4090913c818f37ec02181b7001e173c001804101461cfc3a287b70ee607d406381cd1cde477ca438e6881c306dc0708745195239aa070c1b7001e173c001877329fe37ea067d3bb01da435a065c111003251a2007ce6b019639b4070800e804b12d46a7400f82da39bc01280cf1bf6003c00b82071b3505ae3d58757089a004c0ae400f9cd637ec07e816d1cde05ac732805701960094232800319ce06d41178d4f044e4eec114818f0e7a078c3e485211cd21354007422f81fa000c0008829045b12c42618e6909aa427a0dacce71cd637ec0b68e6f02d639940128465036e08a40da8d4e845303f4001803b27761cd439c87410ee6028c8c49017096214b20dac1b719ce032c7368e6b0382376c0e388da82db032c7368e6b019e05b40db81b51b36005c6738dfb039a236a0dac16d036e39ac0658e6d004a119400181d70a7606d467382290eae05746fd80051a3d06d60b681b71cd605ac732802508ca000c2408e67036a37ea114c465000603e43998ffe82db032c01280cf02da208c0044227819e000c9a585f9120905b60b58e65019e04440cc416b819639b4735802508ca033c001816d1cde174426c8dfb02d6366c00b8ce71a663f2439e81b70f9207e47fd416b89b2174429d85bd01fa000c3e687d30f8a1dd4281816b29fd05b66fd840901960094067816d1b36078c00b94230921005e088804902fe005a0b6c02502da339c103c0890392032c7368e6b019e000c00c8147275a06dc0899091060e376a0b6c14f1cd6032c73685d701fa033c001806d1a66063c39c877329fe06dc00440cb804a032c0b6416b836e07e2065c0250912032a085cce70006418a065c0cb0306366c6fd8e6b0312339c44085411cde135c07e80250a92119400180011cca00fc69983ef220e1ccc39a87370eae11646a7810b1bb6070445a92591fce20a2085c8810a86072402e80fd011e042c1b38727063217c431194990689032e735802502d6032a102cf4d27b906d607e85d5047a1db4a7f416b836a05aa0fcc001096212e40f9c8291a9d06d600181b51cca34cc39e87c90e721dcc39987630eae01b46fd80fd004a11940678001036e32746a781c11bb6023c0e381f50baa39bc7f8858f1b3607e476a93d1040a4e7c78e41b5891200920b5c0cf0011032e2478ce6804b37ec0f980cb036a0092065c0cb1cca000425888290082353a012cb210196399401283ef02d5009601280030002083c67380cb1cca00fc07a80750e6a1ddc2a48f6f082907ce0008025041e339c0f980cb1cca000c0db8e6b040e32746a7420f83124daa103c11b036e000402781c11bb607e404781c7167648cc102c0fd0006000462a8ce700ba00fc699937b0e661ce41e9877303ea13e43eb82bb05ce397c18682ad22b507e6a3a8fdc83e70094067858a836b00940658e65023639aa012c0cf004a410473640259cda032c73280cf004a2c347358473164206d408f8e670373190485241b58482165c0018ce71a661ccc3db88cf1cd213ac56d85ca804b39bc37a8e6d1bf6032c73280030ba60f347338f431cd206d467384772aa2165c01241b5819e2c340658e6502fe366c735853b08e62c82065c1b5019e39b40658e67081239ac2368b210a6e37ec2eb8529161d06d60da84b1019e16346fd81831b36000408a8ce70b16032c7338e6b1cf222042a08e6f037257341fc83fb10da515a0dcce671cd6135c07a80030c2a38c49ed87330e6a1edc3a085951cd2452445a8d4f2762376a0dac001022a033c2c585490196102421b8e6b1cf2191429588f6822b062444740cb80ae033c62a90610196066496f85f326121bb4820955c800f045c08a83f518aa001a0ccc01928cd032e067805707ea10e48308ca30196033c02b90610c220fd462a93090c5e117a065c0cf00ae41841fa822f087208b40cc8ddb011e12c40018149036a39b4a3c8e71037205fc13a8dfb0c9642546cd8e5f0ad639bc02f82c3019639aa0dcc22928f238c473683f50962339c01e863d212a)) (q (ReplayFast.packedGroup 6 0x7040a1404b81620ad2020cd75247500969b88d10801f05cc586400b91c642e43c74007a7360902001cd33201a0b12000c001001e010400380251cca012c73380031b36044473581f90016333c673811b01de353c26c84d5012a013c92c94691cde39a40a283fd06de0982005d1550bc6078c7c140039cd6002c67380030096399c0128e6518aa03bc26d86331ce1002e0018007004a045c29a8041001202240258e67001e001c2f184ef2161000e0128e65000e39b400184731cd5000e0a7804b1cce00940038041001e31540058ddb0006339c02480190286052c29a86cb0da6178c277808929f1000e6fd80251cca001c7368041001e173c001800100da01d40c787390ee6405c6a78095009e496441481450286037cab4805a8017002c00385e3001d002e0a78025000e010416b8cc50a6a029c0c780490015029e0a3814500aa3d1a03ac03f292d012e0128e65000e39b4020800f0b9e000c234804b0a3e14d408b80751b3614f49df87cb0f561d5c11e93811daa39bc2728e6880eb003c0258025000e14d408b91550a3e39941f78e6d08d201042e78003000241e46fd8ddb1be239bc7f7817f19ce00fc07a80750e6a1ce43bb87731002405c25881f2809701040258d4f014e032c6cd40a7814e0004020804b1a9e4964343800f000e39b40128e6508d2000c29e8b211cd6132410280091bb6044c45490f88097012c73540a7800e39b40128e6508d2010400180011052353c0638e69096e033c6cd8ccf19ce43649dd80a70e6614e43db8e6f110e37ec0f1844e819f031c73484dd000201044148d4f004a399425b80071cda11a400785cf000614f485b90230f62165c7a587a500123b542ba8ddb14fa044c89c95310365031e00080411052353c22180071cda003c2e78003019e366c29e80c704a637ec07093ff1bb503864d79016819f001c73680251cca11a40208003199e339c9dd87330f5647c4737937f019d031e0038e6d004a3994234800f0b9e000c29e90b70f621e9421585748097001c73680251cca11a4020800f0b9e135c0fc80f301de140c67387c3002e1ebc9c28d9a804b39ac0258e67000e39b402080030002135c236810b004a1f0c3df8737022a39a40638d4f2776339c00b8d9b1bf614f40e4816a818f130c41440258096399c085811f000e39b423684d7001e173c001812119ce03e407080250a06353c73484b127761ce43b987a5085615d429c8e6f0786031a090c04b1cce042c08f80071cda01040048dfb13fe12c40449366823f010400c901e804b003c2e780f901c200942814115800e39b42368041001e173c00187af0e6e4e0408f8ce7277637ec1178d4e8217001c0208001021600cc1fb80df1cd244446a784b502360454673410b8a3e399c0038e6d08da045467380f9021603e40038e6d08da135c00785cf01c2140c6a784b10345045673380071cda11b408f848d1641012e02b80071cda010400083f5009604546738481011606640bf8d9b03a239ac0d78b20822b39ac08a8d4f00960fd408d84b51cd213a42a8411b8006001c736847927761cf43e487390ee603b4020800f0b9e140c26c84d51cde39a445480c7818e376a08ac0071cda000c735811519ce03e423c880b01c104560208e6b07ea015c02580950002001c736800f18aa1204045819902fe178c99f85311b364cc40d785fd22563afa025c3f500ae001c7368041001e173c0018001006200ac08481110226366c6ed81cf0096353c4148e6b022a07440ae87610f920384673808b279a178c21e863d266103860208e6b000220a40038e6d001e173c07c847901c1045600184650902339c07c822c80970fd423f81111b36044c6ed81cf0212001c736800f0b9e000c0e8815d0eb61dc406340078236001c08a804b1cca015c29983f520c24d9c34190f2809739ac08a811b0002003c020804b19ce03bc26a8166800f39ac0078001008220a492c811b000e15dc2999516800f003c00080411052496408d804b19ce001c7328fe701de136473785df1e864f542c28146800f010408d847d000e066208dc001001e01040258ce70b9e399c08a8e6b1cf2135c07c80ef1cca14cc08d84b10a06042e08587c2823703bc73280f90082003c2e78003000244449b38d4f07ee4eec734873d096a524208ac00f0aee01042c2800881df010400785cf000607e4699900d1ff5012e10781890aee0022020c00f0b9e000c00081b70082353c0e08dfb1bb6071c0258e651cd603f40fa87710e6e34cc67380ef1cda123c10740ef801e01046a780ef0006012c7328e6b1bf607046ed81c70b9e06dc07e81f50ee21cdc6998ce70eea1f243d7876d0a9211cc2f1811b022a399c08f93dc822b04542e38503096639a208dc0030096399473580411a9e37ec0e08ddb038e003c2e781b701fa07d43b887371a66339c3b787650b2e45549e880171b35045626d84d51ce2045473440ef8006012c7328e6b0082353c6fd81c11bb6071c00785cf036e03f40fa87710e6e34cc67387750f921db425880ef1cda178c6df84730a06136c738811599d2199c73182811cb903be001804b1cca39ac0208d4f1bf607046ed81c7001e173c0db80fd03ea1dc439b8d3319ce1dd43e4800121be046ca0c8e66809701046a78dfb0382376c0e381b7001e173c0018e6b01fa07d43b887370096) (q (ReplayFast.packedGroup 6 0x1084020430b8a2a4132183c6831d55003636186d92345002e006800a8607003419f414f801a053a0aac00d02a90c060068f9e85f7003496d42f3801a42e2177c00d1cb10b960068ff885af003432c42d1801a1d52163c00d1f410b160069010856b003495b42b1801a44320a8c00d02a10ab600687f4854f00343914297801a1d32148c00d0fad0a1e006874e850300343a9426b801a401a130c00d1f5d094e0068f8c848f00347d4423f9962225a11ed27d146908ee22a94cc83ff1c2440141f98af2073a0ccd2551786066432a8b26833308fc5e181f9047606641298ae4833308fc5e18199152644145dc8247178208f40ff8b7f02663c3c4df4253847e2f0c0cc81cf0b022e7c7ae8b7e848f08fc3288bc2833306645e1823f847a1bf20ccc19916fe07fc0fcc64b177506660cc81f917722e7c00c897d11960e2c8998bc10a0205345498157208e36ba0ccc199255107e62bc81f883332b9446582470af208fc3258198847f15e45dc8ae512fa07c45cf86d71526055c823823f20ce1c1c6c3423f847e2ee2123c69b00322e7c36b897d047a232c0fc8bb900ca07c4549824702ae419c82387051b6107e632092e5173e2efc224897d047a2a4c0ab81f8848f2ee45e0823f847a4a9c5aa423d847a25f42ad8b9e847b08f411d8a92847b132c5e191051772154c5cf423b8032470c52741ff803207fc32a823b0032293a11dcb27082239420ffca4f20ca2f0a0dec89d21ba0a6471b40c38e1a0fa483a40bfa52a051a049d42d067a420a048c019017d023e0f88b88811b111c2258b2080af131c0e181130769003600686f90dc622fa006c057001a08ec43881bd11ba0cbc11e88fc801b0034409405780322112013c5771049003647e823b047e0034438882f011a0244328912911f100360068247011d003612381ff0126206401392a10019009e0ce9318801b024c98c80930dae419c0ff81b7018600340468091004e0e848938d5525b2094c6a88ca70e0e351469c8d211aa5009e01381a1012645f402b944084a70234048837d1aa1091e2058093a88e091a047c8c9011e024c04885a10736217a0d3c0812995031e05580b1016e0fac0ce81a10512229406381a701020b420ffc1ff0e2a02dc123c8dd1132445c47c41ff8dae07fa11fc019047b1104433423b91fa00642208fc484130a2433d88c3061655ec33740b38cf2132426880b3041108be41c80190d1e294a0fcc57903f108b633f86b08453026404d80d901b6431a113d21114a5041e083808a834f00d433d8603050e069a107c0371f764fca104c09b0f39069e336952d0ce103c60d380f0840f3a5c75883d51c1108163758bb68143012405041cf8716073a0fac9211ea624ca0e7c6510032073a0e8c417080d073e0e88f69144619540e882051242192c0e781d10e32293451c81f50e161b24365877b14aa081c52985010aa634b4521887324f2090478a420783a2295452692cf1eba291a102c1d1039e1dec7b48655149a28e40b981570892156c0fcc397208e37220fac01914ba07468e181d0835b06b49da41f39e123c5c30e8e7e83a3192c7b481d10812073c8e58aa083a31c6438586cb1ed2470c54681d1154207cc32a8a7083e73d740f941d1a3861c647b48a8d039e1c2c365877b0c9229c422481d10a9a07ce29a8a8483a3466c766417988be118401a8178839f192c38c870b0d964bb40e7877b0caa2ec45eb8bcd166e154c46685351729073e0e88409039e1dec3258bd7101e286a0e8c71922bd073e00c877b14b1071e7a98ac2836b367430e8dc68367106c49a41af80b208220d6c03100564f3411140658dea19541bd864b00c9068e00c838e83330dec00c865501b901f610a807c832f0fe41ca416d8d0e2102054c6e1015105aea26883482cf1a54a5b415d809e483a0a7c03d1ff1052e3008456810317ec0404145823e2cca097c03d11120c9a08fc64b023d04861ad8b3c823f2cf431e823e82374f9c3fc41158846471c2bb8401236e144cac192588047008c4de410b957a24c40ab8a6081e756545d340af815e2762077ca5b17b103868c9851300b64e8a067d1bb0a56103459040cba0321ac2054c6e7176d01062fb8616803b0074020871b0f2a129c054903f070502a6020871b268a19fc25380cb2ab247fc14780a9216901a60c18068819719fc2538385168a538c33783df0352231c85a40af85f62a7a020c4a70cfe1c4c33f84cd0d8a4bac36d86dd0b5e06aca34401d8cfe038400e91ff00820c0406582b9056602bc40e86b08197007433f80410e2619f49ea80e101960a9c26640cb86021b1c740867f056a0e940578f270d61010600e871b268a033c07080cb016e02d402082d7000d032e180867f0e364d1400e80cf016a010405b80cb208a4a2c00c81ab0466107480f40cb803a1c6c9a280cf016a01040d580b70cfe0a1401b9329083a006475240418b5e1b4c9f9922a803b038433f85a5093e007406580410e25032e36383011ab60e9c1d58f2f015e032a020c301003a128c04d867f04660ae49d380b5050a00da00ec0e10946127c2d2809b0cfe00c400e832b1b1e356c1d58f2f05ee02bc15c92bd00821c6ca664041803a19f4329804081c321442f540cf8cfe1332065c67f056a0ae495e82852269031e34b864e814f169c7964075832247da02dc04f0226) (ReplayFast.packedGroup 6 0x327c15c8bf103021f042af82fb0a0506067de827e82ab0de45ff84d703b603bc5f782bf00c203fc04c8bfd07e6055444287af0302063c143415598021c34362853d0a722f9c601917503c613cc2f485c48277026408f80ef08fe2fec5f78bed03fa076ca0d95a50f0a2f943da813a8133076c07786d90dae1b6c232815517fe2fbc04c8bf9086e12c41108bed0cae07f430c941b2b4a1df45f287b9280a503c5fd8bfd09ae1652110c155282902660aa941502aa2ffc2338bfb0db21b5c23286570c56301426d861908e630040ed80ff01de2fbc001827917da02640c782b082ab11940ed80ef00061b6436b943102aa317c110941f192e195c30c8c7d04de02646268c1f283a3e943998ffd02ea30e2110c15508ca08846488471192e093c1378c7c849f1b6436b86570c3203bc62f80032862076c36d8c4d283a3e943998ffd02e61642110c6d90db610dc0778c5f03b61c441fa9405247651246088c4d0c3256920aac46503b603bc36c86db08ea11bc0aa8c5918b610dca02906b28f212c46058c4118ca0b0c34e87b282ab11bc23a815504de31dc36d906b18f105560ed847508ca1b6436b86db0cae08840aa8c4907ea5732110c61908de11e423a80032862119436b86db283a3e943998ffd02e608842c88c8c844305cc36b86db0362164464941b18db61b6421b87110361076e07780030db21b5c36d8c6f17e6314ca1881db0e663e94110846508ea11bc6358c6d20d651e432b8c4318e64eca110c00318de2fcca1881db0e721dcc39a87410e663e940778c530dae047c1508221036e31a41b7899506ee310c01e81fd054e0df4976907506820f2c12742a780061b6c36e8489090631ac6368ca907de3034153810925250dde001826f18d10dbe001818b030231c460d90f1186108860018c6f17e603bc629943105421b6c36e8147000631bca188c69031606046388c1b186208840e4839286bb1b6c2a742a183b61cd43a0817300061b6436d86dd2132051c0db82a1181a00ec65480a318d60bee258843e854305cc36d86dd00064a4c0888c3102ea306a0edc0030db21b6c36e94b318d6076c824932f1ffe310c606817318d2024c84c8147016e10fa0edc003296631ac36c86db0e221194237843718da06c6a0290f2835310245ff80ff0886135c83984910f5e061ca9f818f97ce07245f5414581de000c5ff8c5f18de3134a188f97283903be077826718f903be1338263000602fca1881450db21b5c32b846501de3c7c6348c450b82319a077c42b0db21b5c32b8465188a412439e87c90e661edc01e800318d2095c12d86c30e1a1c445f095d901de063c34e8c8316e2199c27981b118f63204a448c77054227520c7c6d90dae1b6c5cb818f17b103be36c86c30dae1c4436e82931f8601c402282e901dd011636c86d70dba0114577418fa00a032471d850482bb1b5c36c8bd90db61c4436e939d10ee31dc268871c828b02fc318864304ce05120aacc4b189905160a2811e8277503c9de8bfc818b314462390a9189d02fe1338bf481331b5c36d81870b21011610b8a28802b00545fc804517d9000e1b7809900061c447a180bf21e6501426440bf80061b6436d843704e631dc001811f04e611d463e409984e631e41398003023e11bc63e4015807e00f462440038006026438886c3013619c2001c26502aa02fc0b984650e1a1b5c36d8643031e09cc32983e707220314ae1815d0276120c5fa8c33000231dc63c8c7d002a320c85484ed190231ec2ea8002818b02fc0c7827304da0554232837503b603120c7c089017d05561368265017e0224139817308ca1b5c36d8391031e04ec24181a903b60554619800117ea311463a8c7918fa072c26b82fa82ab30cc0008bf5188a31dc63c8c7d03fa0fbc42e84d72a720554641810910f605c464085411839076e36086c709520d920d4c6c10d8e076c81281730352078c0ef8001188a309c63a874b1839076e044817308ca07841bb41a9835232020c7c6c5031e03140f181db03c205942d58383070903161718fcf071e0d041d68c3300022fd46228c7f01ea0d740628c7d07270f5c03d43918e1a40ca1c7c6c10d8e0d847e740bf8dae09cc3218275147e265405f838e86df09cc13a8bf4817f1b6c36e836f03b6044405f438fa04e0dba1c3c2ef0e6506c636281b0870b1b1c36b8c751902356c4ab41a98d8e1b5c1c28c75075e0e9c0d48242870b1bdc619437783ca077436e8bf5186630746408c2718fa40042ea873314a61d5c8e18fa682bb0e2417e83d302e61c34362902f038a0f9ca6681dd0b560e0c61e8c0318520ddc42781b702ba304a1c1c6d704850dbe1b78c1c82df05d40b78c1c86fb1b6c395436f97ea05d4619435d83fa438c824435b97de2fec30e8c04828b31f42378c78824300640a6411f86b62cdc1ae812115a605141b783230d42047c9b98b3286df006451c8f53156505165388019238628e2090c1210e32051436b871286bb047c599835d003228e20a2c0191472051433d802913e90d7692f89f486b7190409040ab815602c43fc832327ce44ec6eb81a1102108f611e8a5286ab3d0c3ff85fb291d0d261bd80dc868b026404d90d086870ca4aaa41b5836a374219fc61d000106f644e81bd1a96355a19ec1fd04d50cbe6958dcb02ea389a18dc305282d0c661be81628083))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c06140c5802a194c03d870d0dae1b6c60080c38bce162a05fcc89191611bc5fc4099857e02fc5f74093800650c407f8bf280f71c342a485e1280e0052022c653023d005604c8015000650c403d81731ffe1cec3cb810d07120de4064811f03b603bc1c886430126030c062869d0dae1b6c36e804505d60afc1608c6518ae153c113818b215230ea022c6d9008a08bc57840c581de026408f810d00f60de41c483910126030c001812d002a50c40b98fff0e761e5c0ed8c5f028a0afc09782eb0dd21be402240938132047c00180ef025a190c03d8015286205cc7ff87350e5e1ccc064805d03b60ba4062809318be04bc8e18cb88127076c0648099023e01ec1c8810d06f20054001943102e63ffc36b805d0e6629f417386dd0126089c27c81e90521024e36b8099023e000c077812d0c8601ec086837903b6032400a943102e63ffc39a872f00ba1ccc062803d027629f45f08c2d012604ba09dc2e9043a087c1008332818b0b9c6158c4d07aa1a7417780c4825b09bc08640c38dae1b741ae8a29206e2992049c099023e01ec06481db0dd203bc61682bf0d3a0054001943102e63ffc39987ab021a01742f691cb0c42102422184d727ba1244148818702b2305203dc10d04de04340648003002a50c404c811f03b603bc36b86db0dba190c03d8c2d0126310403b81470e661cd40db87570e821e0c605929300b604446128c1906ce05d4aa3407b8db61b740a382bf025a1a740019431023e1b04363870d0dae1b6c38886dd02aa30ac628815d07d2030c623836903960f54088807b252605249a78427181204ec7ba8ad882bb30ac02e8fed2152305c6278387200505560db82bf00ba000c36b86dd209204bc39487330e721cec1a087730f2e068c06183d31fda0bac14a81551a7630fc6038c2f0cce42a461b8c3d2342016c6ec4155982a308c17790a9184104b600186d70db61b7462f8c39189a051c01e812f036e0d040d180c307a63fb49e38c1e821b04b439d87970e6603bc0ed8099002a03240018279023e190c63e869d1906000415f943100ba1b6436086c70dba043461982eb05de0a4c6409083215231d41b08e130ffa3072096c0ef03b6026400a80c9000609e408f8643025a31f4a1886db0dba01dc7ff94b3007231dc244819f029104b6001943102e63ffc991873b0f2e08540019431025a1b5c36e8001057e0bac09d8155079628a20aac6d90dae0d440148aee82771b6436b8be123a22bb2096c05d021b0b9c174873b0f2e1ccc63e8c330d3a0bbc7fb8c83190242a463a40c980060054a188099023e076c07786d90dae1b7452e80c904f208543218001057e04b436e8003264631f402e82bf18660b5c6408a5d021a04ec1ea8c7503ca05bc81b892a821b1b5c36d8af915be24ec57985691ee9032636b86dd14ba000c00a94310132076c07780c9057e04341e9837305e20dc43c98737209240da086c1db01de026400a80c9021a41d409dc341025e1b7419b8a5c821b000c00a943103b603bc04c80c9057e05cc7ff873b0f2e0bb41bc810d0dae1b7452e86d9154e20e454e410d8dba297400180152862076c077809901920afc0b98fff0e761e5c17686d9021a085c5ed410d8dba40dc52e40c9800650c462f8c2d0192043401f803b0126316460581730316503c7ff8c6118ba1cf42eb84d521a9043603b87330e761cf43ab87970f92238c4758c5718c604341bc887b18ca0b0c26d8f2b1a4a07a4162410d8dba297483a8341069a30640e4817502b6043419940c9985a000c38683d306e60e241f49435012601dc39d873d0f2e1f241788d2511d603246328c630a12114479340938db21b6c36e8039007e00ec01e8c59181631040a4814700b6024c98c903c825b05cc7ff873b0f2e0bb41498a3f17b205740fd922528f9005609680150132047c38686d70db640cc5fa818b0a963002096c01502762fe40ed80ef17de0afc0308bff01fe026436d86dd2132051c0db812d1806060460284db02aa12c425984b917fa2f9497783c32526165c5f4810902224f947c54181802a1b6c36b818f03020964600418f81322ffc0778bef00c2076c15f8015025a300c08f8bfb0c86135c8548bf700162faa0c0c0990906047a0aacbf5002a076c0778bef057e2ffc07f80990db21b6c3cc850505261f0c3e380930efe1e5c5f682f1064e0f4c1a09074825b0b5c5f5401597fe04ec5fc801517fa12cc38884c90132047c0ed86430d3a30140778bef057e0184001870d0dae2fac5af8c0321520fa4a388ad707962b6200ac099023e190c00a93a917f5005609d8bf907de2ffc26b81550e2204b426881db0d3a30143338bf1282a03bc00a8bef04060afc03080ff0db61b74949805b0212044465682c682ab505400180ef04f2062c0968099023e190c388813b063d04b604c811f0c8604eca93812d0132047c0ed8bff0d3a30143338bf1282a2fb414a800301de09e438882b302762fe45f780610dae1524241858517f6500c7ba81a8825b05540ed8bff0d3a30143338bf1282a2fb414a800301de09e45f79075068204b20aad41517da076c5ff869d180a199c5f880ff07a61e1a09dd4150132047c2448c0102761c3436b86db0dc904ee0778099023e000c23f813b06b62fbc5fd8bff09ae1224600827903b603fc36c86db0e220554a07866707ee) (ReplayFast.packedGroup 6 0x15fc29a850b0332166c05286a713a9029603b8137022901de06f80790266411c03b857725da04fc0d183c912ae38146d38eb702ee07d203bc13301be1a9c03c8241048603b403c8a7d0006108c03c86a7048604fc099904701be0664232906701e626541e982411b6637141f0905f1b4a36f46c8807704ee32fa03bc1cb058203ec0db803f02f601dc16287390e761dcc3cb81f711c613e405240ed879203b2079c995021603cc7a98a210a8e292a076c1a312ae3ae206fc0df084604cc09f8219025602cc02d834281bf1a9c21180ed0aee04548e380df0d0e52fca7d851702120472078cbd31ef2273a076c6790d4e09040cc8079084603844ea80f701da068c0788e0e81ef006407b4109a6c600349c140f78006038435389d50212535c3898423021e0f7407b84d0821f01e482386a713aa09040b48db28213108c353819901db15fc29a850b252d038603c8a7c814b27542ec4087937a07b455e40798856108c33c9363003201e409980a50aee471c44883990d96043c12b882b0bc6021c7f881e52801029600c84230cf24d8c03c8133029a195432980030859021e2118277063d01e600c8423010e1abc070865500f2042400c84230cf24d8c043814d132a03c412089d50032108c052848f014102962118e210a3e12c42328cd7007e029402790d3025e0cbc40087a90e7a51ec71540a59c4200fc25884cf1a924ea499780a51c4d01e60018019010e01e4a6b84230cf24d8c0a686550682119430c85fb0de20974a2d93fb0d5e09044ea8055009e03c466b8e011bee352407694a68213000c32a8019084619e49b18087029a535c4ca851f0962119409385490aee14bc0788e072af2013c0a18555021204440978e09025a01b40be412f88465042096cccd007e361c1a088010f461d5c84282412415049e00c8463010f108c33c93630afe4f3406f8087044a4964abc40878846021c32183b8821f000c36786cb0032108c33c810f228a3ddc9e9410f8cf214bc21190270032043c5248820821f1b3c1a287f106fe03a412b828b0d721f9a086c67b19421fe4144811b1e4e2a0a07bc04f00b63ee2065c559023d015e00180570b85032600192fe818b200c08f40c38ada047a013c13d004d02fe27e811e8127104408f40318cee049a00ac0031e6100363018031051e0ca41a194c723d9000e00a800d0112000c04986d70db609dc243864304d2320c63c833f12cd003605f8c7d023e000c236847318f206c463b40038126000c38687110d62003400a86d90dae030c32b827704d209c430c80c9030a31fa061c015091e030a006c0c3018a024c00a80030e1a1c4424786b10126005436086d70019031606280150db21b0436386d70db61c4424284bf1e86047c2648591031a09a41b28a7d0d7631da062c093002a000c36c870d0dae1c4435880c5091e195c13b826904e218640498003188a320c60e8c8118fa31a400082c309ce075c07f833c8193005400191eb188a31a400095a5181d0316062809300061c3438886b1002a1b1464d8c710bc2326464b8c930d3a4d34aa585a8818b110c04980030e1a1c4435880150d821b5c061848f001b09a400640c3802a09dc63f4093812602fe13b80148127005436b86db012602fcab78015011231fc36b86db0f3502fe04980bf296231e205fcc7d0dae047c36d846d0b1631fa049c0bf023e000c6348c7d01fe024c00a86d90dae195c13482710c3218ac0008c4518f20afcad281fd09ae11b4607826b18fe47ac0c28c330392307205fc0150e1a143a049c0150e1a024c24780bf18f218ac4bf40bf80060054049848f023e31a463e80ff0d36173c36c86db0e22018c26b846718ee187c026843d0962043c61983f70a0e13343df8ce905e631d2049cc7d18fe02fc0498c78817f0054a3c848718ee0266239811e812711b4022407b8382407a00ac0c3018a01ec08f801508e211e4648401580f6047c00a80030e1a1c443588bff08da11cc5fd947917f101ee05f80c517f6047c03d8bf908ce2ffa03dc0bf180201ec36c86db0446024c5f3946f1fdd024e36c86db086e02fc0628bfb00c6000c5f980150e1a1c440648053281e1ac45ff843d0126505404c8bfd09aa000c5f986c30e22032c338807b0962005434d86c30d8e539400e8d5b0b922fac2e781c90559032e03d80150d36000c3888293167e0acc12981c51039032605f86d90db610dc258800317e6005434d8be50192301416187b3282a2fb2064cbe50db21b6c21b84b100062fcc00a869b0e2213341fb923b17da1ecc15e866717e102fe05f80c5802a000c386871129621ac205fc11f0db21b5c36d80c5017e1bf435d40bf823e1b6436d8437017d031608f80c5019211d42358c90819302fc08f40c58192324c36d86d70b161b6c36c80cb018a323a065c07b186a173c648801500061c343888c6d01ee1b6436d84b100ba1a6c24984d51e7a336c3e087bf07da1ee41798495190a165c0f280ca81931b6436d82230e22213402e811f00f60054001870d08de08b461c80c919b632541f684dd025a3134086817302ea3fbc60f412d806a30e40018c6f00f6005434d86d90dba4e748a6800b1e4e321a086c00318de12c49f880ef8a4a1cca064c6d90db603161fb95cc8187194c00a407b80f60054001870d0e221ac4329811f29620314a19870d0dae)) (q (ReplayFast.packedGroup 6 0x1f40258343003a066415e85df056e070ca788047017a420401b92e30222048c08a8fc704d501f636786d1116e0af2035c07d05660aac15e84f300d5031e14683ab07521b44a1e407d80960d0ca7890811f7600dc1d581a9207e0d8a025c2af05620af2013c1911fca069200ec01d0192009c0ce81a100fa06bc09d867b250e4b6482a804a80fb446c00e831d03620c3c01380c9023a482433d9287018e5382013c07d003a0324aa9801d0192009c085813d02564a1c1448d3d05c24322085d3190215009e00e80c9250e03441e381e1263253c4013820f0256042a013c035003a4c640649287103e09f40858027027e04cc9b5826b0346178c10195070156489a085c81f04fa00640d882571ca207da05bc1ff040a47f203ec2890751007614480b7028a007488d912307520c3c3488693033a01f414840b7816e080c0fd822f04320c8414481db0cf61a7c930868905c6012e0258d3c816f0a2433d80b7021e050c893872102160942190c21909fe07ea162c3211da50aae0d282c48287005438a801d02850a9e34384cc8533039406a80db0ac9084600c81b104fa015c992818e841306347b741f9803207d60d581b0831f00a40dc40578012015c1b980bb003200248e181b0815f0064145405780ae22f2037cf530401015e00c80090362002417e805723863d4c19b863d04fa02bc014883b03e900b60d8802d0665015e155800905fa006412c81b104fa497c0dc401f84121572004c64b0caa07e4320838b00321c7c2e78009036e46bc10888bd284a3df4085812100ae18b4823916b054e10dc81781a11fa6084c2698d7902c2007c7038d051b52489c7638e8525260724ae5818e803f00640a491852526007c01c92c7000201bc679802519ba329414c87da80df0bfc704806f1b5500260fc80088663024c7ad432f84fa0ca601481b08537359474c829b1c810c8676d85991bc50c7e0fd85b503fd0c6e05584c08633067c0cd4313a396096208fc47b023d0c46222811e8617119c08f430589ee047a180c46d023d0bfe235811e85f711bc08f42f788e2047a17ac475023d0bce23b811e85e3140408f42ef88d2047a176c479023d0bae2ad811e85cf112408f42d78aa6047a165c5970a390b1e2cb8f84833316ac0cc42c58b5a066215ec5af03310ae62d88198856f129c0cc42b389560662158c4ad033106960d28198855f14640cc42ad8a360662018d443006104ee650813a854f03248e7416f87f205ba152c42106150a863778318852b14548fc41d18c020742128d27505e90826302832083d3472c13e41aba38602ea03acf0100ea0f620c0c0190361051600e925c821b34b408f40ab881e047a028ce090e123892022c411008900b6189831103d1007608e82890d02051465083c706460eac0c8801d0faa0c1417b90b50cde124c255819904a2167a00ec11d05120074086814506460eac65080ab0cc20a54028903f030240840d584ad00590606144814506460eac1e39386828b0a2400e810d026e1a0422a92e3102e025414a8181041205142574295a44219820a2c03300420514ae8410d826e17bc12c8077021a0854323916104f900761448681243e007414486470bde096413e85ed042a095c30641db86561fda00ed4f50ca60074323827c803b047c00e81990512047409b85ef03b60962086c6810636043415241db875a17b4302860908222e2413e929f15be0f640ed4291866206c2145c2011ea606c2142c83f03310a0e1749301023d09fe014827d88562f72135c42b132908162158204815f10ac05740238856008a12cc42b17c104d6215813484af10ac20942538856296a127c42b0ae1090e21588d6848310ac45d422f885623fa116c42b1765089e2158a4a844b10ac4e642218856284a10fc42b179d08762158afa843310ac5f1420388562db2100c42b159907fe2158bb683f710ac5e941f788562e6a0fac42b13b907b62158aca83d310ac53041e58856273a0f1c42b1415076e21589b8838b047c28085530bb906fe787811e837310ac50f41b18856297a0d7c3a1215d06a69a38198833f144c0cc417d864601e209dc2ff04f9042603c8dd729964ccca658289021104a62fd834501a6038c141885281bf037c09d411b856e0a148be841d02f904363438ca129be0a2408d810d0cba04a4250869109e9066e2d4819882d3331c0cc4057839e047c0fc836d00ae08440b44193881a047a0c7c2c9060106362a6811e830f07ac0df4181834a0a241f583a921860b2c1de417d886241620b7c5312b9905a638b85e708ca06e40ff415d99f6124408f40b9a38602e2052c0a52495000e001840482b3000c0d7415580061f8a0a6c0032a1505160018f648287000c2e6413b8006155209bc003070104be0018842825b000ca7641278006423208ec00303350456001834e821f000c833410b8006348a084c0031d0503de00193c081e7000c8d240f180064c22076c0032431038600185c281bf000c8bd40b580060aba052c00320b5021e001871280f3000c36a40778caa01e453e801900f21a9c0cc80df00ee02940799211016a1a9c0cc80df00ee03844ca80871e3a124c21240b58d4e066406f8077014a03844ca80f300f2108c19a868709a2275407880b50a922082070c67901c203b2079ca53133228940c98a4a81db1a9c21184c90926) (q (ReplayFast.packedGroup 6 0xc29981ce80832e144c34035a8aa0312018cadf011e06ca013c003039e2432011c641000500767858f1505ee34c200bc651000500360018579000f4cfc001c019003a0064013800d0006001c32380170612080c0dc82830431005e10a83370361000e00b8023000e0034217819f27da568c001857b236e177c02d81688007000c3904017802e06e40118219000e3c8c0598202802f008c00b81b88047191c0034017851600c4006822d002e0894003816b0a9245dc10f93b9004609aa018c007001a10bc0188215140900c61748007001a0a8c04e8306805b3d0c18c401d8362000c00e806e804f000c10e402383d6184c0c38a5c80430b0407f8338800f00c405e8003003a0802001c00d0082001c00180190059000e027802300060034013807703f607fc10c82d705e2059c2ec831f0041009e048827d004e008c001820303720c840f2809f0c860c6a003c071000e19ec00180230c7a09f400c803514ba094c7e681ec806b029c00c80030c7a09f41b9825d006a04841ba80a9044e022452940a98152022401481e281532b0c8e082208113003417880890b660c7ca3b816881130b5c2ec4035801a0904425824319e20bc476d4007804600d400380a7049d001e001800d0112067c054831927d2001a054c00d0006022404d812104ba0dd4a3b927b02d102261b98088814f190c00140918c7a000a044c31f053e3b6a01ac0030c7a46fc048800d000646fc12e837300620dd4378816302ce04a40a0816d046500c613e81b900320ca2011c63f0007000c32682110006194c00c8003001a193403b80c905fa080c190821903fe06c4011825904fa17b40549161042a029c7da90710402027413d903b097a3f5428585110175008e001864d04fa006433d80c68007000c33b80348007003443c80028043067c15b80070045000e0068003004200c42c9816b0cad00c6001800d0062195a011c2b706310086006805727720842001c00d0006117c09b8021259e04dc127800308be00841c4825903fe0b9c765402180ae164c124824f026a3c22001c00d0c02000c01080230afe022415280c10cd60334076950c819b1a4432b40c180420034011857f0006180404482a5006902268cd8461053200d633a86568047003428a8535001a108413e8409062500860108033005e00d400c800d02421bcc0aa80890659000e01780190046048437980030113009ca6b4023801a0fdc9d48023011215fc0ae402387ee008c09b8d890cad008e1fb800d0a2a04cc1c480cd094a0ac414f831f2752008412c80c100450336ab0805680473b3c6b482e7004502fe0718f6a815f48b4022c0932b1500360578019008a003405f80c984fa031e0c781b0817f07dc32681ff05a63dba00bc679002d02f67a98180808b07dc0228019017a089c28685230ca6063205ece51008b07dc323804504f902ee0c88493057902de173811e8167193405f40ad832216cc0b440a78c163754352408785ee388a040d04b19a60c04668407d858a01e618b82fb1d9e37842cc8ec880b3185403c805900321c3c34386bd1b6901e613182a100b2020403c861504c60a8419291350dde1b4c153815880f31854377816f00f101d65ba8bb080ab015468282fb1d79015618582f51a0d013e00c81b1003a509c0d5401d801a047400c81fb03ea087400e807503c9003600e81f9064644ec00694e102260154027400d83f20074006404f864644ec144924923ea19ec1148811034e576405380de801b0c8c89d8289249219ec1148113024a013c01b8811001a5764378810880d70bb4683404b9d82342c17f8eca80834b3c02b4027815a19dc00bc1f90032005c0fb807d00e206c4035821c802f02b400b8215008246bca398617086a520c025812b010d005e00c80b301c202b432380170322012c18f859d14a6009c11340b3815a191c03e81b1043a086481b80bb064602ca056c019015902ce174829c815b0cbc03e4087806e0a3cae8867109da211a03ec01d037101ae13f804b00d6191c10c406b86460ba48c683ad074e0e940c8827b222a2034249827d113620ca025c1a50095005e911801d0686012c00b80d529e2473c03583a7024e059c8d7829f063e1bcc03e812b0246163c3cd8ede80fb00dc09783f90fe101ae0b38259235e3eec3f88409083e07a200bd223003a012c8d781c329e2005c249806b01a202b40808635108e00cc03e83a7024e0c7c0b8808680fb00748d781c329e2005c0358101009602b442380d10c6a040c249807d024e0c7c9068087a1d2482c135813303ed01f618783f707fa057491183e30316164c321864d04b209f42f680b680d70d0c8d380bd04620cac059401780960a7c8d794f103860d0c0258017020201ac093807d0d9e0dfc08b950d05960fe41ff815d0c86162a03ec0c7218e0e74a78804b235e01f4088812304d60c7c905407d825e2044a8686290cd501ae8d781c329e2005c056834300961c941d386b50da20cac18f806b252a01f42c9814b0cb501f6412824f04923c52035c3a701a2070c08183e30696062c7bd4017803a46bc063804b01d202f411883bd077e1b4c1958fbb03ce074414a8149002e13240c1841f20c20c7c8208f0d1e2a0bec69a404b8096026c06680d701b2036c94382ab01c243ea025c08700d603841a1804b00fa0ab4a78803680fb) (ReplayFast.packedGroup 6 0x1604021864b04ea342c0628efd086e3594258822b219a0a4c39982d51f4a21ac76e4037800209a40018e4100d2002c2c080431a16017437f82650c82192c74c87dd27e21ccc39a87b70e82011c76580c5044610dca2a84b108a6359404a80531dfa00dc76983ed09ba125a023d1971e8605e40968edd1da6096c1068353058613846d781d51d69002e00186411db2002c02380a11a15011e004800b04d200041388e41008e0d04230845f01ca115401981711d59011e001800b0ca202340578edd059a1fa423080e504ea3a64023821b1ac902be2788698808f02540348083229e117ca4788d306aa19cc1548046811b039c230400b80063b6476582f705de342c76082751d320234325826904e23bf40008e411da6002c057832701663ad417082d91dba3a2430e901c815f000c7658ed905ee342c034864b04d209c472082ef1d823bf4769800b01c600040fe81ad04ea3a641a08e0b02e203ec0008daf1d5a072417083031db9002e00480b90682137476c82f71a1609d474c8001057e010c70580fb001636bc756853d07b60f3c0ee8de28017002407d84dd03fa0afc03188d11d6a02bc005886b0d3d02e676c82f71a1609d474c800100d20c9c3c08f4b1c1651b40bf8dae81670afc05780b181f6382a057c77f067202ae0e58e0a811b000c76c82f71a16194413a945d1aca3a6403182711c820a6c1348001057e07f4ad2821b0fd221ac0468edd01560b6c1708e891d6a08dc1d98786815700241a08001057e1a648a884551db63ad40ec901507aa382a034c00300d23b6401180ab1d960bdc1778d0b1d8247ac16f82751aca1944134827109763a640008e4102723b72055c0230156082c68540ab804601a476c80a185e64b7c7604069800600640248ec100d2010c3258641214a453c76d80a10af20cea050d16f003d01a600c80431242012406291eb04e209d46b282691c823a6405c800080930ed46c980030dfe184407840439c16024400c80431a1605cc0bd93951db201a408880c51fde3d0c08c84a9058a03940b4909908b5010e00186550006006402480a102e6010c2bc93ad028e044c0834043800605cc055804924ee3a648f58d6526d603ac6d780a10b1a14cc76080430c8209a4138820b0002390476581fd2b4a0afc10d83ef011a054412540ab803205cc05080a9800604449d6857d204e03449b540a18006006470581731db205dc6d79027208e4cfc06b8064805b425c01640678006194400c8a5300ee2f2495280670142102403b8bc917a2294c05480ab04aa203c50a8215015e02c435282e3294102be050840900ee2f245298067015202ac4078a1521124ed421d8e3507f602bca658ac2815f02a4033807702660024001898717522bac46f834706922a62055c40911be183c10a8217142a046c0e340a180122f4403b8bc915d6294c46c80a1142a085c93182e90c260f5c79182cf060a0b443d0860b0bda1a32050c00317a201dc5e48067015204cc050917d04aa2d740559302815301dc5c48bc90126000c32091cb1799019e52989c700ce029c72a818d1751019e00489c715d6294c0548066815b4b7c97340a9800619045e6864b00062ea417386e711be16045e491cb0bda497c2048621142a14d434485151b02480a033c0090152243403380af015a2f3400188df23862a6431d8348815b02842ee82f1176a06ec80585db015902be0018641131d0286050897905ae261a050c2eb0165019e004890d0c3208d405780a100ce0b9c059c0c317510286004890d0c3208d405780a10166000c004823905be019406980d1020a0f3c13b8206816733441768e22814315240508e1b05e63342057c05105ce2ed40448ba880a3014400140a9800602a449080b303d629340118a5901220bac17380ae8167002451540a98006190400180a90c962952054c0030012296451580b303de294c05480030bda160436590a0816717b40598a530006160430484090a6a1b2c054c38d015102ce00b8a5d0006293432a81c4815f08d402840a9878a000a053c00916f6015c5c4809115be07bc00181c50ca22e6202bc00300ae19540018019148e2a143258b8f0c822e549128a07014e04345a440a780061c5c00a40578006006402b9105028d015e0018b890ca22dec5cc80090006195416b81bf15bd013e1bd80028013000c1c580030caa029c0278093001201dc8b28bac809f000c38c915f009e281c0548023009e2e5492f8056814f000c38c915f002e013c0118057014e02bc5c88a0300ee497c5c540af809e029c5bd800300120bc4053804f0046073c2a480b7172902a63258b8e814f000c0e785490a550026001864b000600240278b89039e1524104852b01262e8204fce3d19ba0bd4720409d8126472a02bc057003201dc52a400980060db4004405780ae024632a800280af000c00c805712420db452980af0032013c52340578006013c0e7817300ae1632047ca53152a48945e2408985e21772027c003039e14cc02740778c96000a027c003039e013c13a87092b59013e0018641039e1c24027857d06d6160411a80c480e31184062404f80061c640e787090afa16047be936b000601c40e7857d009e1c2432086ff0e323df41b580c508be04b40a6810f07ce457c1cf91ce80e3000c0e78581235e0482037d0a50189016e0d282bc809f)))) (q (q (ReplayFast.packedGroup 6 0x33e4273825b058600d41ab8359199a04b468180fb039a05841ea82810f3e0eda01ac033015e001c00d80bd02e632cc02680c508c204b4a47821305320394191867b006901360eb805f0586139c019834125be341c2a0815f0eb61f741434049806602bc46a8cf706be05f407b4043864609a41b24035806602bc06f80f2805f006c0c48006805709a49be401b8122002c0248605006602bc00c882b006a03740218097003600ac017809b047247a403c404980ee0244019801911da0372021c0070b1a00cc00c8169012e037201ac033003233c406e4033802e001c0268077017a008c05c804700662ec40298bd68067010c03b8007009a011c05e80230066012400580c5044605c407280e31c261a640018035000202e403f9206806b008c0218007009a02f40bc8047009201dc028817101c600d412f405180ee001c02680bd02f2011c0248223018901368238042809701f415c40498086001c04880488067117c230803301ca05c2024c1852755010e03b80910096010c033804903e20134962801700ce0144554404d8086024400b804b0092019c0f880070a9202245da40498122001c0248bad0a9225e4023804516f5012602c80430122019c0268023000e1524173805d008e262c4979225122e005c4c9804905e21a1c05b8567081245f40638e0880bb010c048805d002e019c0288b9880bb010c048916500cd0166048804b0086001c2a4801914aa288c02c8921008e216202cc067003207c49628a4c809b0244026405380b2024c0294059800e15247ad805397122e44028c2f1001501360268023000e15245eb898f008e2e541988bb0809b012c0118043154a2ec403381f12589012e05380070a92012c02c808d017a011c19880a080970174011804302ae001c029804b0a8e46ec05080ab033e0b9c0788daa8093001c02380ab09f6002a021c019000e010c02480b9028d012600380bb009a006405c8048809b008c003804d017602cc4bf404d809a001c05d80c4809b001c05c80bb23d6010c00c8194800f002c0488006802302fc8a8400780ca01dc0118017003201ac00392df00a2013418082ed0bae341c13a82691d2e00040308011040e038476781cd00c6035483e8ed080c71a7404782b480230044053404d804601ac96f805101fa019403b80171d9a018c26b80ff04ea013413882691d36390c479800103fa12ec0458173035a020c83e8b711d6e4c4c74581cb1f1d020e07284f301aa05c476f8eb71b6215043ae406b804601ac7618e0d06163b348528edf0bc601fe2ea806680d7008c04c83011d7a118485285e302010196011809101ae01fc032809906023af4080846080cb01fc0328023012201ac04180c30e1e3b0c1858ecd08c2453ca4780db01ca1ffa03fc023012201ac134800100c202bc032816300fe09c413a8077002e030c3878341049a014407e80f509ae0c0474d8e43057e0c9c3bf821b045220441438d67039a3bf41f28ede81eb03f403083411d2e38fc15f83270efe086c6b08efd1d92135414381c902fe36aa035c10301fe09340358ecc80cb035c04880230032019406d823901e9040e081809905da3412081cec305ea3432080c3011d7a13bc76285d100cd03fe18082fb1a1903d607a8d0d05ea0bec76190771d9903d604c82ed0602341483b8d0681e33d0c852819a810f03c404382ed06023452078cd171dda0bdc77940879a320bec77740519c1a0c04704400380060bb417d8050803b00740438d2b060234d2043c2ed05f63c32040c00b04de005c0038689001600f4043869f00ea0204053897503e22e92043c00b1a5e39fc7888dcd1cae3c2426e82731d520afc123807481030bac16b898280eb334c0438e28806300c403a81f302ee06d2018cf1502ee373a004c0090061000e040800281df00240a940ed8012100a075c009035d0386004823a80cb019400140df80120b7206cc2f90005035e0e9800281ab002422a40d380122afa068c00913cd03360048e7a819326ac00140c780122432061d1d7000503060048f6c817b162400140bb8b06000a05cc587000502d6382800281671c5c00140b18e02000a057c6ef000502ae2be8002814f002457140a180122b7a04ac00907910236004893e80d31c24001405d8012299a02cc00915e1014e0048af68097002457540478b02000a021c579000500fe05389b6807b0e340014037814e240a008c2d700cd002e001865500060064034800b0b0200dc008803d0ca2017402587030c960f44a2a939d016a016201ec0372a86000c0238e99016200f400082bf006e01a40058581008619048358461214a3b042698edb007e0b940e68e0a802300dc1388003008e004401b80690016160400c87030c82192c23080c507a2515400a939c808f09b401b40118012134c74c801108aa3ad2008c0b1007a000415f8061001601a402180ab050e00440c18dae807b098c01bc0030ca2000c0048037048a017413c8641007a118406d80e701aa023201ec00300ba192c0058e411a1600f402380690b02031421b80531c150236072830d0cf60d5202ec00b031201a2029c4b11a163b4c76583f309ba010c07a80ef00e5011e034800b1e863b2c720803703fa091401180471d3209e40c28daf1c16072407d83031dba50ec3338eb51afa3a22023c003001201a40058f431d96) (ReplayFast.packedGroup 5 0x6019800101b2001c05c80bb0032008c03b800b0026006c21b909908be008401280931d7a001409889f8800b001c05d803300ee036421b80230a920064002802900aa28ec05b8a3c804b008403b801b16c9008600080070176002c2a481930a55006e00080b3021d002e019800101b20064523800b00270324000401180ae26ea005c0330002036403b8023171e281c92f8b94800b006400380b9017647ac13a827104d206f405480488003008c0198341000e006c0b980bd008e005c0008077000a002c17d80f900424b7c21b8dab0962009476880111d9e00ac26c81d700e60b9439982bb0eae1edc34c815b09da004c24b8ec8804b001c00d80bd000201dc02380050042088ca2a92df00160bec00c8025053e00bc01c803b087a065c71a8d6100f60af2017c01b000200cc00380bd00ee001401092df004a0a7c00584db008e10dc25882fb1b5603e40b9834100e6415c3998de10f6e22d424c8ec8804b002c26d8033000e02f417d8dab01f2011c0b983411d9e075c012802b20ae0b946f082c901d63a1a015c22328aa002c17d806d000e006401c803b087a065c71a8d6100f6012a012c00b09b603e400380bd05f605cc019937d1d62098c167814f1c7d008600580f9000e02f417a803300da05cc05780c51b521184a58812d214a134c76383231d8a03b40eb937d1d5e098c167814f013d001600381830035000600b80070036011c05e8001053e4294008800b004213ac0128d0700de342403b84370962221c3dd87bd0eb61d240c1807700660d040b98cb31f4e330c00380bd008e10dc2588019199a03f40e495cd203e056c0db81c1000a028c65240258002006c0038033015e0614012804301810096003801b030a00ac0194021806640fc0058cf1017e05cc07494cd02ca077c9be826900660d046888ccd1a0632cc66184db01fa0b3c2f24001800e006c00080251a1e060c00380bd232e00cc68384e300ee005c0238173068232cc0eb854102be2ec43ac875b06221ee4010943b1a1203140428496804300cc00b8d0326fa096c132869919f2002c27680211a11009601980af002e006c003818504d2235467b835f02fa03b483e4001805e09c40178007003602f40b98d0f1a22098c1368cf9000232cc01a804d01ce01c2000c03300020afc03080af02c6344468784e7000e02f41a08165199a03ec0e6829704c21ee40128f43049a117c0968d091a0a0fb4191800b096612541638314805f00cc1a0802f04ea33746878d1104ca139c000806103fa0b34125877f199a073414380fd001500be003801b005e0624688402f800e006c05e8033015e0d040178d0f04f2)) (q (ReplayFast.packedGroup 4 0x1403b8e55171d00260008077000e002c04e80a1001a2e241788f230bba07c40048911101210dc00f8f02801b000400692251509000e048800500064bd404e80770016262a007c00b1325000e0008077171e497c0008077171e009400d809100160034007953b0006202444a400d8002004450388090196472a002c0010122002c03b892114aa291c97a8856800700dc000c091001600340008021004602b40178027000500060068021004602b403b802f000200ac0878005249a05bc009829f00b5004e000802f0042008c056800d005600140148077021e02941878003249a002c00390470026005c00c8285003a00b40408031008100b6199823c8003001c0488021007600d42e78001012a00b414f926e805b0254016802f010d000601d8039005a00040178032807300d406982d70b6a173c14f8e2d006a034c16b8001005e374c69a8175007100ee01a85cf012a14d40cf802f053e49bc06982d70b6a34d478382f51e2900ce069800b0046006c00980cd01a203bc175823f006638946e487fd1cf900e600580cc806b0034048806680670b9c1758d288003414c000402f84ee0002015c0b5000100a60588000804b09bc000402180d2000200dc2730001004e1338000801700f40004003800601d2003c04f00010016000806902b9) (q (ReplayFast.packedGroup 2 0x24400b800900062a7454085ed012620548678a77002a275a001c0090006009400d8017012201dc002800d17b648940228001007e2024501400d800200340048003002e024403b800f1716033c5b0400f8002005c04880090d52000c2958b98801b002400b800e8013000c012801b0122008400280090002) (ReplayFast.packedGroup 1 0x122006403b8023000a000c00040058016000c5eb8005131d00060008b94800b4bd40224003800201dc00380050056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33699 : (runProg 6 (evenMask 217) (s33699,get4 s33699 0) p33699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h80 h84 h94 h104 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4030,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z819 1),Z5272,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1701 65),Z6014,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7420 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u84 Z183 84),Z4490,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1049 u53 53),Z5470,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1848,(R Z6558 u28 28),Z1848,Z1848⟩,⟨(R u126 Z2813 126),(R Z7633 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4739,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1221 84),Z5656,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2047,Z6835,Z2047,Z2047⟩,⟨(R u116 Z3106 116),Z7800,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u74 Z575 74),Z4884,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1432,Z5768,Z1432,Z1432⟩,⟨Z2284,Z7179,Z2284,Z2284⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4216,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z888 u20 20),Z5325,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1746,Z6222,Z1746,Z1746⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7465 u80 80),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z268,Z4566,Z268,Z268⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5498 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u117 Z1900 117),Z6719,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7707 u104 104),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4798 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,(R Z6858 u104 104),Z2138,Z2138⟩,(R Z3315 u127 127)⟩,⟨⟨Z631,Z4977,Z631,Z631⟩,⟨Z1487,(R Z5796 u107 107),Z1487,Z1487⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7227,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4303,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,Z5371,Z910,Z910⟩,⟨Z1764,Z6350,Z1764,Z1764⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7526 u28 28) u104 104),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z298,(R (R (R Z4620 u63 63) u107 107) u127 127),Z298,Z298⟩,⟨(R u7 Z1137 7),Z5570,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6764 u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2949 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4838,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1341,Z5710,Z1341,Z1341⟩,⟨Z2207,(R Z6922 u28 28),Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u74 Z683 74),Z5036,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1584,(R (R Z5836 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2431,(R Z7267 u104 104),Z2431,Z2431⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4420 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z5429,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1816 u107 107),Z6434,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2755 117),Z7579,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4674,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5623 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),Z6799,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),(R Z7765 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,(R Z4859 u107 107),Z519,Z519⟩,⟨Z1389,Z5740,Z1389,Z1389⟩,⟨Z2254,(R Z6994 u28 28),Z2254,Z2254⟩,Z3430⟩,⟨⟨(R u71 Z748 71),Z5236,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,(R (R Z5868 u63 63) u127 127),Z1650,Z1650⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7355 u28 28),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4046 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z5277 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7446 u28 28) u80 80),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u84 Z187 84),Z4506,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u117 Z1058 117),(R Z5478 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u116 Z1858 116),Z6602,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2825,(R (R Z7647 u28 28) u104 104),Z2825,Z2825⟩⟩,⟨⟨Z387,Z4746,Z387,Z387⟩,⟨(R u84 Z1226 84),Z5661,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2055,(R Z6842 u28 28),Z2055,Z2055⟩,⟨(R u116 Z3117 116),(R Z7823 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u74 Z587 74),Z4892,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R u84 Z1437 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2288,(R Z7193 u80 80),Z2288,Z2288⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4243,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),Z5350,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1752,Z6282,Z1752,Z1752⟩,⟨(R u116 Z2644 116),(R (R Z7479 u80 80) u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z286,Z4583,Z286,Z286⟩,⟨Z1112,(R (R Z5507 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u117 Z1909 117),(R Z6726 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2908,(R Z7723 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u74 Z472 74),Z4806,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u121 Z1279 121),Z5687,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z6865,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,Z3321⟩,⟨⟨Z641,Z4985,Z641,Z641⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7249 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3641⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4328,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z935,(R Z5384 u107 107),Z935,Z935⟩,⟨Z1773,Z6370,Z1773,Z1773⟩,⟨(R u116 Z2706 116),Z7536,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4647 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6775,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2955 121),(R Z7748 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 Z490 74),Z4842,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1368,(R (R Z5716 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2242,(R Z6943 u80 80),Z2242,Z2242⟩,Z3380⟩,⟨⟨(R u7 Z710 7),Z5045,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1601 u127 127),(R (R Z5842 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2451 u127 127),Z7274,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4443,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5444,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1820,(R Z6494 u28 28),Z1820,Z1820⟩,⟨(R u117 Z2764 117),(R Z7591 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4690 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1197,Z5636,Z1197,Z1197⟩,⟨(R u71 Z2016 71),Z6810,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),Z7772,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z540,Z4865,Z540,Z540⟩,⟨Z1393,(R (R Z5746 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2258,(R Z6998 u28 28),Z2258,Z2258⟩,Z3446⟩,⟨⟨Z768,Z5247,Z768,Z768⟩,⟨(R (R Z1656 u80 80) u94 94),Z5966,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z7362,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4114,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z5293,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,(R Z6082 u104 104),Z1726,Z1726⟩,⟨(R u116 Z2589 116),(R (R Z7452 u28 28) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4542,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,Z5486,Z1070,Z1070⟩,⟨(R Z1866 u104 104),(R Z6634 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u117 Z2854 117),Z7682,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4774,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u57 Z1239 57),Z5667,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),(R Z6847 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),(R Z7833 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z599,Z4901,Z599,Z599⟩,⟨Z1447,Z5780,Z1447,Z1447⟩,⟨(R Z2292 u107 107),(R Z7199 u80 80),(R Z2292 u107 107),(R Z2292 u107 107)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4266,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R Z5354 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1756,(R Z6306 u80 80),Z1756,Z1756⟩,⟨(R u116 Z2649 116),(R Z7491 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z290,(R Z4594 u107 107),Z290,Z290⟩,⟨(R Z1123 u94 94),Z5530,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1924,Z6753,Z1924,Z1924⟩,⟨(R Z2928 u104 104),(R Z7734 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u74 Z478 74),Z4824,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5696,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u74 Z2171 74),(R Z6875 u104 104),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3328⟩,⟨⟨Z649,Z4992,Z649,Z649⟩,⟨Z1555,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1555,Z1555⟩,⟨(R Z2347 u125 125),(R Z7253 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4340,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),Z5398,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1790,Z6398,Z1790,Z1790⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7547 u104 104),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4654,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5596,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6786 u80 80),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2962 121),(R Z7753 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z496,Z4847,Z496,Z496⟩,⟨Z1375,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1375,Z1375⟩,⟨Z2246,(R Z6972 u28 28),Z2246,Z2246⟩,Z3386⟩,⟨⟨(R u7 Z719 7),(R (R Z5207 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1605 u127 127),(R (R Z5851 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2459,(R Z7286 u104 104),Z2459,Z2459⟩,Z3753⟩⟩,⟨⟨⟨Z159,(R (R Z4467 u63 63) u127 127),Z159,Z159⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5453 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1827,Z6518,Z1827,Z1827⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7596 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4706 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u20 20),(R (R Z5642 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2022 71),Z6818,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z7779,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4870 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1424,(R Z5754 u107 107),Z1424,Z1424⟩,⟨Z2262,Z7006,Z2262,Z2262⟩,Z3471⟩,⟨⟨Z777,Z5253,Z777,Z777⟩,⟨(R u1 Z1666 1),Z5982,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),(R Z7398 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4208,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z5305,Z883,Z883⟩,⟨Z1740,Z6182,Z1740,Z1740⟩,⟨Z2613,(R Z7458 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4551 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R Z5493 u63 63) u127 127),Z1082,Z1082⟩,⟨(R Z1895 u53 53),Z6690,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2876 u127 127),(R (R Z7692 u28 28) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4789,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R Z5672 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),Z6852,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3303 126)⟩,⟨⟨Z623,Z4950,Z623,Z623⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5787 u63 63) u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2310,Z7211,Z2310,Z2310⟩,Z3551⟩⟩,⟨⟨⟨Z35,(R Z4279 u107 107),Z35,Z35⟩,⟨(R u84 Z905 84),(R (R Z5362 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1760,(R (R Z6330 u80 80) u104 104),Z1760,Z1760⟩,⟨Z2665,Z7518,Z2665,Z2665⟩⟩,⟨⟨Z294,(R Z4614 u107 107),Z294,Z294⟩,⟨(R Z1128 u94 94),(R (R Z5550 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1937,Z6757,Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z7738 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 Z482 74),Z4832,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u74 Z1317 74),Z5705,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2194,Z6905,Z2194,Z2194⟩,Z3355⟩,⟨⟨Z654,Z5019,Z654,Z654⟩,⟨(R Z1579 u63 63),(R (R Z5822 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2423,Z7258,Z2423,Z2423⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4366 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z947 84),(R (R Z5411 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1803,Z6418,Z1803,Z1803⟩,⟨(R u117 Z2746 117),(R Z7558 u104 104),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4669 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z5606,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),Z6794,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7759 u28 28) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z512,Z4852,Z512,Z512⟩,⟨Z1384,Z5733,Z1384,Z1384⟩,⟨Z2250,(R Z6987 u104 104),Z2250,Z2250⟩,Z3424⟩,⟨⟨(R u7 Z725 7),Z5220,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5860,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7304 u80 80),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3823⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4478 u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),Z5462,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1836,(R Z6542 u28 28),Z1836,Z1836⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7608,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4727 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),Z5650,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2038,(R Z6829 u28 28),Z2038,Z2038⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7793,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z555,(R (R (R Z4875 u63 63) u107 107) u127 127),Z555,Z555⟩,⟨(R u84 Z1428 84),(R Z5759 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2280,Z7031,Z2280,Z2280⟩,Z3491⟩,⟨⟨Z783,Z5263,Z783,Z783⟩,⟨(R u65 Z1694 65),Z5998,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z7411 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4014 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4038,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z5274,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z6018,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7440 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u84 Z184 84),Z4491,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u117 Z1053 117),Z5471,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u116 Z1852 116),(R Z6566 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 Z2815 126),Z7639,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4741,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z5657,Z1222,Z1222⟩,⟨Z2052,(R Z6839 u28 28),Z2052,Z2052⟩,⟨(R u116 Z3114 116),(R Z7808 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u74 Z576 74),Z4886,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1433,Z5769,Z1433,Z1433⟩,⟨Z2285,(R Z7189 u80 80),Z2285,Z2285⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4220 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z890 u20 20),(R (R Z5326 u63 63) u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1749,Z6230,Z1749,Z1749⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z7469 u80 80) u104 104),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z269,Z4567,Z269,Z269⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5501,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1902,Z6720,Z1902,Z1902⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7708,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u74 Z467 74),Z4800,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u121 Z1274 121),Z5680,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6859,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3317⟩,⟨⟨Z632,(R (R Z4978 u63 63) u127 127),Z632,Z632⟩,⟨Z1490,(R Z5797 u107 107),Z1490,Z1490⟩,⟨Z2334,Z7244,Z2334,Z2334⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4306,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z915,(R (R Z5372 u63 63) u127 127),Z915,Z915⟩,⟨Z1765,Z6358,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7527 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4630,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R Z6769 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7744 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u74 Z487 74),Z4839,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1358,Z5712,Z1358,Z1358⟩,⟨Z2209,(R Z6933 u80 80),Z2209,Z2209⟩,Z3375⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5037,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1585,(R (R Z5837 u63 63) u127 127),Z1585,Z1585⟩,⟨(R (R Z2448 u107 107) u127 127),Z7268,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5431,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1817 u107 107),Z6438,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2757 117),(R Z7588 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4683,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1995 7),(R Z6801 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),(R Z7767 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z522,Z4861,Z522,Z522⟩,⟨Z1390,Z5741,Z1390,Z1390⟩,⟨Z2255,(R Z6995 u28 28),Z2255,Z2255⟩,Z3441⟩,⟨⟨(R u71 Z749 71),Z5241,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5872 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R Z7357 u28 28) u104 104),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4048 u63 63) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R Z5283 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,Z6050,Z1718,Z1718⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R Z7448 u28 28) u80 80) u104 104),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z189,Z4507,Z189,Z189⟩,⟨(R u117 Z1062 117),(R Z5479 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1859,(R Z6610 u104 104),Z1859,Z1859⟩,⟨Z2832,(R Z7648 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z398 1),Z4749,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1227 84),(R (R Z5662 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2083,(R (R Z6843 u28 28) u104 104),Z2083,Z2083⟩,⟨Z3120,(R Z7824 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u74 Z588 74),(R (R Z4893 u63 63) u127 127),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R u84 Z1438 84),Z5776,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2289 u107 107),(R Z7194 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4245,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z895,(R (R Z5351 u63 63) u127 127),Z895,Z895⟩,⟨Z1753,(R Z6294 u80 80),Z1753,Z1753⟩,⟨(R u116 Z2645 116),(R (R Z7480 u80 80) u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z287,Z4584,Z287,Z287⟩,⟨Z1114,(R (R Z5508 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u117 Z1911 117),Z6727,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u116 Z2909 116),Z7727,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u74 Z473 74),Z4810,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u121 Z1280 121),Z5690,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z6866,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,Z3325⟩,⟨⟨Z644,Z4986,Z644,Z644⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5805 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7250 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4332,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R Z5388 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1782,Z6374,Z1782,Z1782⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7539,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4648 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5584,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6782 u80 80),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2956 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4843,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1370,(R Z5718 u107 107),Z1370,Z1370⟩,⟨Z2243,(R Z6949 u28 28),Z2243,Z2243⟩,Z3382⟩,⟨⟨(R u7 Z713 7),(R (R Z5046 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1602 u127 127),Z5845,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7275,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4458,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5445 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1822,Z6502,Z1822,Z1822⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7592 u28 28) u104 104),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z334,(R (R Z4691 u63 63) u127 127),Z334,Z334⟩,⟨(R Z1203 u20 20),(R (R Z5637 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),Z6811,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z7773,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4866,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1421,Z5750,Z1421,Z1421⟩,⟨Z2259,Z7001,Z2259,Z2259⟩,Z3449⟩,⟨⟨Z770,Z5248,Z770,Z770⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5970 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2507,Z7366,Z2507,Z2507⟩,(R (R Z3971 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4119 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,Z5296,Z859,Z859⟩,⟨Z1729,Z6090,Z1729,Z1729⟩,⟨(R u116 Z2598 116),(R Z7453 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4546,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R Z5487 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1871,Z6638,Z1871,Z1871⟩,⟨(R u117 Z2855 117),(R Z7688 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4775 u107 107),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1242 57),Z5669,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),Z6848,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7836 u104 104),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z609,(R (R Z4902 u63 63) u127 127),Z609,Z609⟩,⟨Z1461,Z5781,Z1461,Z1461⟩,⟨(R Z2293 u107 107),Z7203,(R Z2293 u107 107),(R Z2293 u107 107)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4267,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z5358,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1757,(R (R Z6310 u28 28) u80 80),Z1757,Z1757⟩,⟨Z2651,(R Z7502 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z291,(R Z4598 u107 107),Z291,Z291⟩,⟨(R Z1124 u94 94),(R (R Z5531 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1925,(R Z6754 u28 28),Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R Z7735 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z479 74),(R (R Z4825 u63 63) u127 127),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5697 u63 63) u127 127),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u74 Z2177 74),(R Z6877 u104 104),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3351⟩,⟨⟨Z650,Z4995,Z650,Z650⟩,⟨Z1559,(R Z5814 u107 107),Z1559,Z1559⟩,⟨Z2401,(R Z7254 u28 28),Z2401,Z2401⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4344,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R Z5402 u63 63) u127 127),Z943,Z943⟩,⟨Z1791,Z6406,Z1791,Z1791⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7548,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4662,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5597 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,(R (R Z6788 u80 80) u104 104),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z497,(R (R Z4848 u63 63) u127 127),Z497,Z497⟩,⟨Z1378,Z5730,Z1378,Z1378⟩,⟨Z2247,Z6978,Z2247,Z2247⟩,Z3388⟩,⟨⟨(R u7 Z720 7),Z5209,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R (R Z5852 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2461,Z7287,Z2461,Z2461⟩,Z3754⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4468 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5454,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1829,Z6530,Z1829,Z1829⟩,⟨(R (R u117 Z2771 117) u125 125),Z7601,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4707 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1209 84),Z5644,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2023 71),(R Z6819 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7787 u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z546,(R Z4871 u107 107),Z546,Z546⟩,⟨(R u84 Z1425 84),(R Z5755 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2264,Z7012,Z2264,Z2264⟩,Z3472⟩,⟨⟨Z779,Z5256,Z779,Z779⟩,⟨(R u1 Z1672 1),Z5986,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z7400 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4210,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z885 u20 20),(R (R Z5306 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1741,Z6190,Z1741,Z1741⟩,⟨Z2629,(R Z7461 u80 80),Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,Z5494,Z1088,Z1088⟩,⟨(R Z1897 u53 53),Z6698,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2878,(R Z7693 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R Z4790 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R Z5673 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z6853,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3304 126)⟩,⟨⟨Z625,(R (R Z4951 u63 63) u127 127),Z625,Z625⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5788 u63 63) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7217 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4283,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),(R Z5364 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1761,(R Z6334 u80 80),Z1761,Z1761⟩,⟨(R u116 Z2694 116),(R Z7522 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z295,(R Z4616 u107 107),Z295,Z295⟩,⟨Z1129,(R Z5551 u107 107),Z1129,Z1129⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6759 u104 104),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),(R Z7740 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 Z483 74),Z4835,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u74 Z1322 74),(R (R Z5706 u63 63) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2196,Z6906,Z2196,Z2196⟩,Z3357⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R Z5020 u63 63) u127 127),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1580,(R (R Z5827 u63 63) u127 127),Z1580,Z1580⟩,⟨(R Z2425 u63 63),Z7261,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3665⟩⟩,⟨⟨⟨Z88,(R (R Z4368 u63 63) u127 127),Z88,Z88⟩,⟨(R u84 Z948 84),Z5415,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1813 u107 107),Z6422,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2748 117),Z7561,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4670 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5608 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),Z6795,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7760 u28 28) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,Z4853,Z514,Z514⟩,⟨Z1385,Z5736,Z1385,Z1385⟩,⟨Z2251,Z6988,Z2251,Z2251⟩,Z3425⟩,⟨⟨(R u71 Z742 71),(R (R Z5221 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5861 u63 63) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7322 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3825⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4479 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1023,(R Z5464 u107 107),Z1023,Z1023⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z6546 u28 28),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7613 u104 104),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4730 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1215 84),(R (R Z5652 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2041,Z6831,Z2041,Z2041⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7795,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z564,Z4881,Z564,Z564⟩,⟨(R u84 Z1429 84),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2281,(R Z7173 u80 80),Z2281,Z2281⟩,Z3498⟩,⟨⟨Z811,Z5266,Z811,Z811⟩,⟨(R u65 Z1695 65),Z6002,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7413 u28 28) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4042,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z6026,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R (R Z7444 u28 28) u80 80),Z2560,Z2560⟩⟩,⟨⟨Z185,Z4494,Z185,Z185⟩,⟨Z1054,(R (R Z5472 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1853,Z6574,Z1853,Z1853⟩,⟨(R u126 Z2816 126),(R Z7644 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4744,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,Z5658,Z1224,Z1224⟩,⟨Z2053,(R Z6840 u28 28),Z2053,Z2053⟩,⟨(R u116 Z3115 116),(R Z7809 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z581,Z4887,Z581,Z581⟩,⟨(R u84 Z1434 84),Z5771,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2286,(R Z7191 u80 80),Z2286,Z2286⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4224,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),Z5338,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1750,Z6242,Z1750,Z1750⟩,⟨(R u116 Z2640 116),(R Z7470 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z270,Z4578,Z270,Z270⟩,⟨Z1105,(R (R Z5502 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u117 Z1903 117),(R Z6721 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7713 u104 104),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u74 Z469 74),Z4803,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u121 Z1276 121),Z5681,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z6860,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,Z3318⟩,⟨⟨Z635,Z4979,Z635,Z635⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5799 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2336,Z7245,Z2336,Z2336⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4311 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R Z5373 u107 107),Z917,Z917⟩,⟨Z1768,(R Z6362 u28 28),Z1768,Z1768⟩,⟨(R u116 Z2703 116),(R Z7528 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4644,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R Z5576 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,Z6772,Z1960,Z1960⟩,⟨(R u121 Z2952 121),(R Z7745 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4840 u107 107),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5714,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2210 u171 171),(R Z6934 u80 80),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3376⟩,⟨⟨Z705,Z5040,Z705,Z705⟩,⟨Z1590,Z5840,Z1590,Z1590⟩,⟨(R Z2449 u107 107),Z7269,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4423,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5441,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1818,Z6446,Z1818,Z1818⟩,⟨(R u117 Z2758 117),(R Z7589 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4686,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,(R (R Z5631 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u7 Z1996 7),Z6802,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z7769,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z525,Z4862,Z525,Z525⟩,⟨Z1391,(R (R Z5742 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2256,(R (R Z6996 u28 28) u104 104),Z2256,Z2256⟩,Z3443⟩,⟨⟨(R u71 Z751 71),Z5245,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1654 u94 94),Z5954,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7358 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4056,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z6058,Z1723,Z1723⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7449 u28 28) u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4510 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1064 117),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u116 Z1860 116),Z6614,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7649 u28 28),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4750 u63 63) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1232,(R Z5663 u107 107),Z1232,Z1232⟩,⟨(R u57 Z2086 57),(R Z6844 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3200 126),Z7827,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z592,Z4896,Z592,Z592⟩,⟨(R u84 Z1440 84),Z5777,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2290 u107 107),(R Z7195 u80 80),(R Z2290 u107 107),(R Z2290 u107 107)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4246,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,Z5352,Z897,Z897⟩,⟨Z1754,(R Z6298 u80 80),Z1754,Z1754⟩,⟨(R u116 Z2646 116),(R Z7483 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z288,(R (R Z4586 u63 63) u127 127),Z288,Z288⟩,⟨Z1118,Z5509,Z1118,Z1118⟩,⟨(R u117 Z1914 117),Z6748,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z2911 116),Z7729,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u74 Z476 74),Z4811,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1282,Z5691,Z1282,Z1282⟩,⟨Z2164,(R Z6869 u104 104),Z2164,Z2164⟩,Z3326⟩,⟨⟨Z646,Z4989,Z646,Z646⟩,⟨Z1553,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1553,Z1553⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7251 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4334 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5389 u63 63) u107 107) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1787,(R Z6382 u104 104),Z1787,Z1787⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7541 u104 104),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4650,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z5586 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6783 u28 28) u80 80),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2957 121),(R Z7750 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4844,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1373,(R Z5719 u107 107),Z1373,Z1373⟩,⟨Z2244,Z6955,Z2244,Z2244⟩,Z3384⟩,⟨⟨(R u7 Z714 7),Z5054,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1603 u127 127),(R (R Z5846 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7283 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3729⟩⟩,⟨⟨⟨Z141,Z4462,Z141,Z141⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5449,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1823,Z6506,Z1823,Z1823⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7593 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4692 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),Z5638,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2019 71),(R Z6813 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z7777 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4867 u63 63) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1422 84),(R (R Z5752 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2260,Z7003,Z2260,Z2260⟩,Z3469⟩,⟨⟨Z771,(R Z5249 u107 107),Z771,Z771⟩,⟨Z1659,Z5974,Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z7388 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4120 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R (R Z5297 u63 63) u127 127),Z864,Z864⟩,⟨Z1734,(R Z6174 u80 80),Z1734,Z1734⟩,⟨(R u116 Z2602 116),(R (R Z7456 u80 80) u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4548,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z5491,Z1077,Z1077⟩,⟨Z1893,(R Z6654 u104 104),Z1893,Z1893⟩,⟨(R u117 Z2863 117),(R Z7689 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4782,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u57 Z1245 57),Z5670,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2117 121),Z6849,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3301 126),(R Z7843 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z620,(R (R Z4903 u63 63) u127 127),Z620,Z620⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5782 u63 63) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2294,Z7204,Z2294,Z2294⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4271,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z5360,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1758,(R Z6322 u80 80),Z1758,Z1758⟩,⟨Z2656,Z7508,Z2656,Z2656⟩⟩,⟨⟨Z292,(R Z4599 u107 107),Z292,Z292⟩,⟨(R Z1126 u94 94),Z5532,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1928,Z6755,Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R (R Z7736 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z480 74),Z4828,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z5700,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R Z2183 u110 110),Z6878,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3352⟩,⟨⟨Z651,Z5000,Z651,Z651⟩,⟨Z1574,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1574,Z1574⟩,⟨Z2402,(R Z7256 u28 28),Z2402,Z2402⟩,Z3651⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4350,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z944 84),(R (R Z5407 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1792,(R Z6410 u28 28),Z1792,Z1792⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7549,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4666,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5598,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),(R Z6789 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7755 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z499,Z4849,Z499,Z499⟩,⟨Z1379,(R (R Z5731 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2248,Z6979,Z2248,Z2248⟩,Z3390⟩,⟨⟨(R u7 Z722 7),Z5212,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z5855,Z1614,Z1614⟩,⟨Z2463,(R Z7294 u80 80),Z2463,Z2463⟩,Z3756⟩⟩,⟨⟨⟨Z163,Z4474,Z163,Z163⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5459,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1831,(R Z6534 u28 28),Z1831,Z1831⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7602,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4708 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,Z5645,Z1210,Z1210⟩,⟨(R Z2024 u104 104),Z6821,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3071,(R Z7788 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z551,(R Z4873 u107 107),Z551,Z551⟩,⟨Z1426,(R Z5756 u107 107),Z1426,Z1426⟩,⟨Z2267,Z7018,Z2267,Z2267⟩,Z3475⟩,⟨⟨Z780,(R (R Z5257 u63 63) u127 127),Z780,Z780⟩,⟨(R u65 Z1689 65),(R Z5990 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7401 u28 28) u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4211,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z886 u20 20),Z5310,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1743,(R Z6194 u28 28),Z1743,Z1743⟩,⟨Z2632,(R (R Z7463 u80 80) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z247,(R Z4556 u107 107),Z247,Z247⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5496,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1898,(R Z6716 u80 80),Z1898,Z1898⟩,⟨Z2888,(R Z7694 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),Z4793,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z5674 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u107 107),Z6856,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3305 126)⟩,⟨⟨Z628,Z4953,Z628,Z628⟩,⟨Z1484,(R Z5794 u107 107),Z1484,Z1484⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7222 u104 104),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4287,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,Z5368,Z908,Z908⟩,⟨Z1762,(R Z6338 u80 80),Z1762,Z1762⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7523 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z296,(R (R (R Z4618 u63 63) u107 107) u127 127),Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5557 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6760,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),(R Z7741 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z484 74),Z4836,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u74 Z1328 74),(R (R Z5707 u63 63) u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2198,(R Z6907 u28 28),Z2198,Z2198⟩,Z3359⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5027 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1581,Z5830,Z1581,Z1581⟩,⟨(R Z2426 u63 63),Z7262,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4418 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5416 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1814,Z6426,Z1814,Z1814⟩,⟨(R u117 Z2749 117),(R Z7568 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4671 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z5615,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),(R Z6796 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7762 u28 28) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z515,Z4856,Z515,Z515⟩,⟨Z1386,(R (R Z5737 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2252,(R Z6992 u28 28),Z2252,Z2252⟩,Z3427⟩,⟨⟨(R u71 Z745 71),Z5233,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1639,(R (R Z5862 u63 63) u127 127),Z1639,Z1639⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7340,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3854⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4486,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1044,Z5466,Z1044,Z1044⟩,⟨Z1846,(R (R Z6550 u28 28) u104 104),Z1846,Z1846⟩,⟨(R u126 Z2809 126),Z7614,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4731 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1219 84),Z5653,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2042,Z6832,Z2042,Z2042⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7798 u104 104),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R (R Z4882 u63 63) u127 127),(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨Z1430,Z5763,Z1430,Z1430⟩,⟨Z2282,Z7175,Z2282,Z2282⟩,Z3500⟩,⟨⟨(R u1 Z814 1),(R Z5268 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z6006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R (R Z7418 u80 80) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4044,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z5276 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z6042 u80 80),Z1706,Z1706⟩,⟨Z2570,(R (R Z7445 u28 28) u80 80),Z2570,Z2570⟩⟩,⟨⟨(R u84 Z186 84),Z4502,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u117 Z1056 117),(R Z5474 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u116 Z1854 116),(R Z6582 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2818 126),(R Z7645 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4745,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u84 Z1225 84),Z5660,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2054,(R Z6841 u28 28),Z2054,Z2054⟩,⟨Z3116,Z7812,Z3116,Z3116⟩⟩,⟨⟨Z582,(R (R Z4888 u63 63) u127 127),Z582,Z582⟩,⟨(R u84 Z1435 84),Z5772,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2287,(R (R Z7192 u28 28) u80 80),Z2287,Z2287⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4227,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),Z5340,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1751,(R Z6254 u28 28),Z1751,Z1751⟩,⟨(R u116 Z2642 116),(R Z7471 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z271,Z4582,Z271,Z271⟩,⟨Z1108,Z5506,Z1108,Z1108⟩,⟨(R u117 Z1905 117),Z6724,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2905 116),Z7714,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u74 Z470 74),(R Z4804 u107 107),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u121 Z1277 121),(R (R Z5686 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2160 u10 10) u58 58) u170 170),(R Z6864 u104 104),(R (R (R Z2160 u10 10) u58 58) u170 170),(R (R (R Z2160 u10 10) u58 58) u170 170)⟩,Z3319⟩,⟨⟨Z637,(R Z4982 u107 107),Z637,Z637⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5800 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2339,(R Z7248 u28 28),Z2339,Z2339⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4322,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R (R Z5381 u63 63) u127 127),Z932,Z932⟩,⟨Z1771,Z6366,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7535,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4646 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5579,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,(R Z6774 u104 104),Z1969,Z1969⟩,⟨(R u121 Z2953 121),(R Z7747 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4841,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5715,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2212 u171 171),(R (R Z6936 u28 28) u80 80),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3378⟩,⟨⟨(R u7 Z707 7),(R (R Z5041 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1591,Z5841,Z1591,Z1591⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7273 u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4426,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5442 u63 63) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1819,(R Z6454 u28 28),Z1819,Z1819⟩,⟨(R u117 Z2761 117),(R Z7590 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4688,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1191,Z5632,Z1191,Z1191⟩,⟨(R u7 Z1997 7),(R Z6808 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z7771 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z531,Z4863,Z531,Z531⟩,⟨Z1392,Z5745,Z1392,Z1392⟩,⟨Z2257,(R Z6997 u28 28),Z2257,Z2257⟩,Z3445⟩,⟨⟨(R Z754 u80 80),(R (R Z5246 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5962,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z7359 u28 28),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4064,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z5290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R Z6062 u28 28),Z1724,Z1724⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7450 u28 28) u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4518 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1067 117),Z5485,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u116 Z1864 116),Z6630,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u117 Z2852 117),Z7657,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4772,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,Z5665,Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z6845 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3201 126),Z7829,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z597 u80 80),(R (R Z4897 u63 63) u127 127),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1443,(R (R Z5778 u63 63) u127 127),Z1443,Z1443⟩,⟨(R Z2291 u107 107),(R Z7198 u80 80),(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4251 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z899,Z5353,Z899,Z899⟩,⟨Z1755,(R Z6302 u80 80),Z1755,Z1755⟩,⟨(R u116 Z2647 116),(R Z7485 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z289,(R Z4592 u107 107),Z289,Z289⟩,⟨Z1121,Z5519,Z1121,Z1121⟩,⟨Z1919,(R Z6749 u80 80),Z1919,Z1919⟩,⟨Z2913,(R Z7733 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u74 Z477 74),(R (R Z4812 u63 63) u127 127),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1288,(R (R Z5692 u63 63) u127 127),Z1288,Z1288⟩,⟨(R u74 Z2166 74),(R Z6874 u104 104),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3327⟩,⟨⟨Z647,(R (R Z4990 u63 63) u127 127),Z647,Z647⟩,⟨Z1554,(R Z5809 u107 107),Z1554,Z1554⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7252 u28 28) u104 104),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3645⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4336 u107 107),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z941 u20 20),(R (R Z5396 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1788,Z6390,Z1788,Z1788⟩,⟨(R u116 Z2709 116),Z7542,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4651,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5588,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1975 u110 110),(R Z6785 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2961 121),(R Z7751 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,Z4846,Z493,Z493⟩,⟨Z1374,(R Z5723 u107 107),Z1374,Z1374⟩,⟨Z2245,(R Z6961 u28 28),Z2245,Z2245⟩,Z3385⟩,⟨⟨(R u7 Z716 7),(R (R Z5056 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u127 127),Z5850,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2454,(R Z7284 u104 104),Z2454,Z2454⟩,Z3750⟩⟩,⟨⟨⟨Z156,(R (R Z4466 u63 63) u127 127),Z156,Z156⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5452,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1825,(R Z6514 u104 104),Z1825,Z1825⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7594 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4702,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1206,Z5641,Z1206,Z1206⟩,⟨(R u71 Z2021 71),Z6814,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),Z7778,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4869 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1423,(R Z5753 u107 107),Z1423,Z1423⟩,⟨Z2261,Z7005,Z2261,Z2261⟩,Z3470⟩,⟨⟨Z774,Z5251,Z774,Z774⟩,⟨(R u1 Z1663 1),Z5978,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),Z7392,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4196,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,Z5301,Z882,Z882⟩,⟨Z1739,Z6178,Z1739,Z1739⟩,⟨Z2611,(R Z7457 u80 80),Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4550 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,Z5492,Z1079,Z1079⟩,⟨(R Z1894 u53 53),(R Z6674 u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2864 117),(R Z7690 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4783 u63 63) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u57 Z1248 57),(R (R Z5671 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z6851 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3302 126),(R Z7845 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z621,Z4935,Z621,Z621⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5786,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2295,(R Z7205 u28 28),Z2295,Z2295⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4275,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),Z5361,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1759,(R Z6326 u80 80),Z1759,Z1759⟩,⟨Z2658,(R Z7512 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z293,(R Z4602 u107 107),Z293,Z293⟩,⟨(R Z1127 u94 94),Z5540,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1931,Z6756,Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z7737 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z481 74),(R Z4829 u107 107),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5701 u63 63) u127 127),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2191,Z6903,Z2191,Z2191⟩,Z3353⟩,⟨⟨Z652,Z5018,Z652,Z652⟩,⟨(R Z1578 u63 63),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2412,Z7257,Z2412,Z2412⟩,Z3661⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4362,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z945 84),Z5410,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1794,Z6414,Z1794,Z1794⟩,⟨(R u116 Z2713 116),(R Z7557 u104 104),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4668,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5603,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),(R Z6790 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7756 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z503,(R Z4850 u107 107),Z503,Z503⟩,⟨Z1381,Z5732,Z1381,Z1381⟩,⟨Z2249,(R Z6982 u28 28),Z2249,Z2249⟩,Z3422⟩,⟨⟨(R u7 Z723 7),Z5219,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5856 u63 63) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2472,(R Z7298 u80 80),Z2472,Z2472⟩,Z3757⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4475,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5461,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1833,(R Z6538 u28 28),Z1833,Z1833⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7607 u104 104),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4726 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,(R (R Z5646 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2036,(R Z6824 u104 104),Z2036,Z2036⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7791,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z553,(R Z4874 u107 107),Z553,Z553⟩,⟨Z1427,(R Z5758 u107 107),Z1427,Z1427⟩,⟨Z2279,(R Z7027 u104 104),Z2279,Z2279⟩,Z3489⟩,⟨⟨Z782,(R Z5259 u107 107),Z782,Z782⟩,⟨(R u65 Z1692 65),Z5994,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z7408 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4215,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R (R Z5312 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,(R Z6214 u104 104),Z1744,Z1744⟩,⟨Z2633,(R Z7464 u80 80),Z2633,Z2633⟩⟩,⟨⟨Z267,Z4562,Z267,Z267⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5497,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1899,Z6717,Z1899,Z1899⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7701,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z430 65),Z4797,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5678 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,Z6857,Z2136,Z2136⟩,(R u126 Z3306 126)⟩,⟨⟨Z629,(R (R Z4965 u63 63) u127 127),Z629,Z629⟩,⟨Z1485,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1485,Z1485⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7223,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4291,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,Z5370,Z909,Z909⟩,⟨Z1763,(R Z6346 u80 80),Z1763,Z1763⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7524 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z297,(R (R (R Z4619 u63 63) u107 107) u127 127),Z297,Z297⟩,⟨(R u7 Z1135 7),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6761,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7742 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u74 Z485 74),(R (R Z4837 u63 63) u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R Z1336 u94 94),(R Z5708 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2204,Z6920,Z2204,Z2204⟩,Z3372⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R Z5035 u63 63) u127 127),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1582,(R (R Z5831 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2429,Z7265,Z2429,Z2429⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4419 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R (R Z5417 u63 63) u127 127),Z969,Z969⟩,⟨(R Z1815 u107 107),(R Z6430 u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2752 117),(R Z7578 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4672 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z5616 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z6798,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R Z7763 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z518,Z4857,Z518,Z518⟩,⟨Z1388,Z5738,Z1388,Z1388⟩,⟨Z2253,(R Z6993 u28 28),Z2253,Z2253⟩,Z3428⟩,⟨⟨(R u71 Z746 71),(R (R Z5234 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,Z5866,Z1641,Z1641⟩,⟨Z2486,(R Z7353 u28 28),Z2486,Z2486⟩,Z3866⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4487,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1046 u53 53),Z5468,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u116 Z1847 116),(R Z6554 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2812 126),(R Z7623 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4732 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),Z5655,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2044,(R Z6834 u104 104),Z2044,Z2044⟩,⟨(R u116 Z3105 116),Z7799,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u74 Z574 74),Z4883,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1431 84),(R (R Z5767 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2283,(R Z7178 u28 28),Z2283,Z2283⟩,Z3501⟩,⟨⟨(R u1 Z817 1),Z5270,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z6010 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R Z7419 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4027⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33699 ok33699)
