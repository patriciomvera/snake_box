import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s24419 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822230218754297856024) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 1117015860944044090) (lf 125906229436549) (lf 125906229436549)) (node (lf 6376005711) (lf 1130531062570352702) (lf 6376005711) (lf 6376005711)) (lf 1720444884563640382)) (node (node (lf 81000834017453136398098442) (lf 1116991671687872540) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 9150566961834990714964) (lf 1433647) (lf 1433647)) (node (lf 712729) (lf 130851279847436) (lf 712729) (lf 712729)) (lf 3424565)) (node (node (lf 14295670937) (lf 125355869110316) (lf 14295670937) (lf 14295670937)) (node (lf 9076653868811560468630) (lf 16644030584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564941984) (lf 792726997603581994) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3416479)) (node (node (lf 6375858207) (lf 918834386655871030) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 16845635616) (lf 125907840311429) (lf 125907840311429)) (lf 13503584176538449985582) (lf 1138746))) (node (node (node (lf 1204363) (lf 963853888912834584) (lf 1204363) (lf 1204363)) (node (lf 11879637129) (lf 8265096213702441074752) (lf 11879637129) (lf 11879637129)) (node (lf 6510223437) (lf 1130534362313244752) (lf 6510223437) (lf 6510223437)) (lf 3211529)) (node (node (lf 1433745) (lf 1035933474257109020) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 981902373625217110) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066907) (lf 91269800181786) (lf 122610245066907) (lf 122610245066907)) (lf 3375425)) (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (node (lf 96111964126363120197550110) (lf 1130531058946473992) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13134550210374361710628) (lf 12751257662) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 10201653272)) (node (node (lf 35736342732817) (lf 123157516910646) (lf 35736342732817) (lf 35736342732817)) (node (lf 581641) (lf 1130517866685792292) (lf 581641) (lf 581641)) (lf 2023651) (lf 116557561708628))) (node (node (node (lf 13221568645) (lf 8265096191712208519192) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 125357211287616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 9127378952) (lf 14295916691) (lf 14295916691)) (lf 3227927)) (node (node (lf 5435957261) (lf 868380) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 8412724223781565628506) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825364451415) (lf 8781695098869074690074) (lf 69825364451415) (lf 69825364451415)) (lf 3490133)) (node (node (lf 10268893321) (lf 125356405981236) (lf 10268893321) (lf 10268893321)) (node (lf 175926222913568) (lf 1130534357749841932) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 127556905664586) (lf 131407277777063) (lf 131407277777063)) (lf 9329164316)) (node (node (lf 1008911880453079192) (lf 981890277923356730) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 58829979639883) (lf 1130507971483648042) (lf 58829979639883) (lf 58829979639883)) (lf 8121147495) (lf 15033524320))) (node (node (node (lf 9731907717) (lf 1008889887871205400) (lf 9731907717) (lf 9731907717)) (node (lf 3288703013) (lf 1026932872340865100) (lf 3288703013) (lf 3288703013)) (node (lf 5839052823) (lf 999873890375745544) (lf 5839052823) (lf 5839052823)) (lf 3162407)) (node (node (lf 14027202705) (lf 8265060173910305767468) (lf 14027202705) (lf 14027202705)) (node (lf 12148170917) (lf 126458870415456) (lf 12148170917) (lf 12148170917)) (node (lf 1008928926708908190) (lf 127554355527716) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162479)) (node (node (lf 119857170497674) (lf 12214288438) (lf 119857170497674) (lf 119857170497674)) (node (lf 5570650179) (lf 1130494776270176282) (lf 5570650179) (lf 5570650179)) (node (lf 7449960491) (lf 1071964470836248644) (lf 7449960491) (lf 7449960491)) (lf 981884783653765174)) (node (node (lf 1351717) (lf 14227767354) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 16845881406) (lf 44535388921869) (lf 44535388921869)) (lf 1153058410315284712) (lf 1032203)))) (node (node (node (node (lf 548883) (lf 9150395792063801491480) (lf 548883) (lf 548883)) (node (lf 10847144912192639614982) (lf 126450951569466) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731147) (lf 1130525565414785092) (lf 7449731147) (lf 7449731147)) (lf 17249018049)) (node (node (lf 918813498284261508) (lf 1035927976698888220) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449485359) (lf 123159530176596) (lf 7449485359) (lf 7449485359)) (node (lf 991317) (lf 84672461881366) (lf 991317) (lf 991317)) (lf 3359031)) (node (node (lf 116560313385106) (lf 1116987273641803820) (lf 116560313385106) (lf 116560313385106)) (node (lf 1414164371814563866) (lf 1130491476527284232) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 127554758180906) (lf 1859683) (lf 1859683)) (lf 3441023)) (node (node (lf 14966595743) (lf 8412670160794827784246) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878448541828) (lf 1130514567882424352) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131407076245678) (lf 981890281211904064))) (node (node (node (lf 1597587) (lf 1116976278525132824) (lf 1597587) (lf 1597587)) (node (lf 15637815461) (lf 117660629778496) (lf 15637815461) (lf 15637815461)) (node (lf 123709085556881) (lf 82472499068936) (lf 123709085556881) (lf 123709085556881)) (lf 3195149)) (node (node (lf 1695883) (lf 105561572507676) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 8412724221582542372950) (lf 16040583343) (lf 16040583343)) (node (lf 9224362949183415074970) (lf 7453250302382673575962) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522881)) (node (node (lf 118209782210711) (lf 112162266251316) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691372703) (lf 1130491476795719692) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108474179749) (lf 127556100358206) (lf 128108474179749) (lf 128108474179749)) (lf 94567328481308)) (node (node (lf 87046200935750735069642768) (lf 1026920779055136822) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436383241) (lf 1130500274633703462) (lf 5436383241) (lf 5436383241)) (lf 2056403) (lf 117656200593419))) (node (node (node (lf 1351813) (lf 8043744270026546003992) (lf 1351813) (lf 1351813)) (node (lf 783720904639398026) (lf 12885770304) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 127552476479496) (lf 14698569923) (lf 14698569923)) (lf 3244315)) (node (node (lf 3288604689) (lf 7527082324569524437036) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 1008926171754922074) (lf 3959873587) (lf 3959873587)) (node (lf 105785658228184424664121374) (lf 10737991712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490139)) (node (node (lf 1269787) (lf 12080463924) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 1130496975025029142) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720846502) (lf 130856782774366) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 94567328989228)) (node (node (lf 1335331) (lf 105560230330426) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 1130517867088445482) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 8523800663) (lf 15301640199))) (node (node (node (lf 221195) (lf 10201415704) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 1035940072937799756) (lf 103915460059301) (lf 103915460059301)) (node (lf 135254830145746) (lf 5682272791614206427148) (lf 135254830145746) (lf 135254830145746)) (lf 3309863)) (node (node (lf 1269907) (lf 9150503889449974857772) (lf 1269907) (lf 1269907)) (node (lf 34638307581975) (lf 15033417824) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338129) (lf 96768163708966) (lf 6510338129) (lf 6510338129)) (lf 3391859)) (node (node (lf 1279039888305635340) (lf 7896071254737473241142) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235326147) (lf 1130507970409906202) (lf 15235326147) (lf 15235326147)) (node (lf 13355938164155175485482) (lf 1044946171204288582) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 12214951990)) (node (node (lf 12148056227) (lf 117654858416186) (lf 12148056227) (lf 12148056227)) (node (lf 112713566560397) (lf 16845979722) (lf 112713566560397) (lf 112713566560397)) (lf 2056411) (lf 864774695634042904)))) (node (node (node (node (lf 1138821) (lf 7527091320773662916632) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 8456585274) (lf 15503515811) (lf 15503515811)) (node (lf 14027448523) (lf 138003608223814) (lf 14027448523) (lf 14027448523)) (lf 3195139)) (node (node (lf 253969) (lf 105557411708956) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 9150611997831264501844) (lf 4228243495) (lf 4228243495)) (node (lf 794649) (lf 10066903062) (lf 794649) (lf 794649)) (lf 3391803)) (node (node (lf 1237015) (lf 7084369478396991160372) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 1130500272620437512) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 1071950177185087530) (lf 15369789635) (lf 15369789635)) (lf 83572212072472)) (node (node (lf 12819095703) (lf 8043744286519220420662) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 1130494776941264932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 679987) (lf 12885426187))) (node (node (node (lf 872488965) (lf 8043645190834743672856) (lf 872488965) (lf 872488965)) (node (lf 127555161342116) (lf 119859653066816) (lf 127555161342116) (lf 127555161342116)) (node (lf 123159329751184) (lf 6125057697579801018376) (lf 123159329751184) (lf 123159329751184)) (lf 3162383)) (node (node (lf 1433759) (lf 1035947767908483100) (lf 1433759) (lf 1433759)) (node (lf 1369129474381430800) (lf 125358687682646) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14832853197) (lf 114359544709146) (lf 14832853197) (lf 14832853197)) (lf 3293511)) (node (node (lf 7896026205551489900678) (lf 9150539922645040398388) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105565935485086) (lf 1130500272888872972) (lf 105565935485086) (lf 105565935485086)) (node (lf 1099004218327990436) (lf 127556503011396) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 105562444922908)) (node (node (lf 106113677910169) (lf 12214681654) (lf 106113677910169) (lf 106113677910169)) (node (lf 860241) (lf 137999849930790) (lf 860241) (lf 860241)) (lf 1728691) (lf 14630871130))) (node (node (node (lf 188423) (lf 963853891597418520) (lf 188423) (lf 188423)) (node (lf 95668988559498) (lf 1116998269160849472) (lf 95668988559498) (lf 95668988559498)) (node (lf 186922681647172) (lf 7674701293364533772296) (lf 186922681647172) (lf 186922681647172)) (lf 3522845)) (node (node (lf 10805715085) (lf 100067101294636) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 1035947769519194202) (lf 12282388643) (lf 12282388643)) (node (lf 123710025195679) (lf 7453340377673756033056) (lf 123710025195679) (lf 123710025195679)) (lf 3440993)) (node (node (lf 50031738707987) (lf 864791188308705334) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027620231151792) (lf 1130511268676403222) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8121032807) (lf 936853181466984510) (lf 8121032807) (lf 8121032807)) (lf 819754097556504628)) (node (node (lf 11208532131) (lf 981896874993221690) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 16443113520) (lf 120410282221763) (lf 120410282221763)) (lf 16712130775) (lf 15435874315))) (node (node (node (lf 1269899) (lf 94561892663324) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 13691240524) (lf 97318390243469) (lf 97318390243469)) (node (lf 135254830145686) (lf 7010456379322219577356) (lf 135254830145686) (lf 135254830145686)) (lf 3309867)) (node (node (lf 12013723795) (lf 116559775957036) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 136354743648356) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457250336) (lf 111061815083046) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3252619)) (node (node (lf 2214846487) (lf 8486367065097252634678) (lf 2214846487) (lf 2214846487)) (node (lf 5704884293) (lf 1130517866014703642) (lf 5704884293) (lf 5704884293)) (node (lf 827469) (lf 8560226109981379395658) (lf 827469) (lf 827469)) (lf 105557411708935)) (node (node (lf 12148121765) (lf 1026940568519524410) (lf 12148121765) (lf 12148121765)) (node (lf 121509793800333) (lf 16443572328) (lf 121509793800333) (lf 121509793800333)) (lf 2105589) (lf 10200776728)))) (node (node (node (node (lf 1138823) (lf 9150404799263056248856) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 8265060184905422045248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 1130525565817438282) (lf 16040714443) (lf 16040714443)) (lf 3293443)) (node (node (lf 81605370723245044590002182) (lf 8456192028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 127553416003606) (lf 52232909840411) (lf 52232909840411)) (lf 3522875)) (node (node (lf 84023517546408279848181766) (lf 819754096684089396) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956091) (lf 137997836664840) (lf 69823350956091) (lf 69823350956091)) (node (lf 1035953273856082082) (lf 127555160834096) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 963853892201398296)) (node (node (lf 1318945) (lf 8486484158687564480566) (lf 1318945) (lf 1318945)) (node (lf 663623) (lf 16845668388) (lf 663623) (lf 663623)) (lf 2007267) (lf 105562445430848))) (node (node (node (lf 4630814725) (lf 864774699795087384) (lf 4630814725) (lf 4630814725)) (node (lf 127555161325704) (lf 123158187999296) (lf 127555161325704) (lf 127555161325704)) (node (lf 6107619411) (lf 91268592222216) (lf 6107619411) (lf 6107619411)) (lf 3293455)) (node (node (lf 1187857) (lf 123153758814236) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 14362165334) (lf 12953460909) (lf 12953460909)) (node (lf 1826911) (lf 7453340374375221149722) (lf 1826911) (lf 1826911)) (lf 3293515)) (node (node (lf 2214797335) (lf 9150566944242804670516) (lf 2214797335) (lf 2214797335)) (node (lf 35738356162593) (lf 137998105100300) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 14898937926) (lf 61029942616103) (lf 61029942616103)) (lf 229387)) (node (node (lf 123708011454617) (lf 1116992771602710582) (lf 123708011454617) (lf 123708011454617)) (node (lf 12101532530699875680264) (lf 1130531060959739942) (lf 12101532530699875680264) (lf 12101532530699875680264)) (lf 2007253) (lf 119856096591962))) (node (node (node (lf 1237127) (lf 981868290106933272) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 117661435084876) (lf 3288703019) (lf 3288703019)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (lf 3277089)) (node (node (lf 11879456905) (lf 94565114003500) (lf 11879456905) (lf 11879456905)) (node (lf 169328347856932) (lf 1117012562812010586) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245099679) (lf 93469494558756) (lf 122610245099679) (lf 122610245099679)) (lf 3539301)) (node (node (lf 85232590957989897410068490) (lf 1008906378532044854) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620096835744) (lf 1130525562327777302) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16712016103) (lf 8781695118660283990078) (lf 16712016103) (lf 16712016103)) (lf 12080734260)) (node (node (lf 11476983971) (lf 13690830906) (lf 11476983971) (lf 11476983971)) (node (lf 981896882577490058) (lf 1130514568956166192) (lf 981896882577490058) (lf 981896882577490058)) (lf 16577650871) (lf 1138794))) (node (node (node (lf 42334217805837) (lf 11543085084) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 9150548947436481200212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8120885333) (lf 9395814412) (lf 8120885333) (lf 8120885333)) (lf 3260721)) (node (node (lf 14295441555) (lf 119858310889516) (lf 14295441555) (lf 14295441555)) (node (lf 1107989974220161190) (lf 15436071014) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709890896033) (lf 7231979452087373643814) (lf 123709890896033) (lf 123709890896033)) (lf 3449251)) (node (node (lf 4228112411) (lf 864791192469504054) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 1130493677161185312) (lf 125907840311491) (lf 125907840311491)) (lf 69826438324327) (lf 119855827861562)) (node (node (lf 15369412773) (lf 1117012562409111610) (lf 15369412773) (lf 15369412773)) (node (lf 990906280989720716) (lf 138001460543550) (lf 990906280989720716) (lf 990906280989720716)) (lf 1810621) (lf 8264916047727113371672))))) (node (node (node (node (node (lf 286725) (lf 7896017195049270280216) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 123153758814266) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449747535) (lf 1130534361105285182) (lf 7449747535) (lf 7449747535)) (lf 1720444884563509310)) (node (node (lf 112711552868493) (lf 98964502642716) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 981901275455766612) (lf 3288719403) (lf 3288719403)) (node (lf 8120885273) (lf 7231979437793722482700) (lf 8120885273) (lf 8120885273)) (lf 3473717)) (node (node (lf 14295670917) (lf 9150611975841031946284) (lf 14295670917) (lf 14295670917)) (node (lf 34638576050203) (lf 1130480481410842632) (lf 34638576050203) (lf 34638576050203)) (node (lf 9445746397716005126304) (lf 104465013653546) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359103)) (node (node (lf 10805829787) (lf 112162400469046) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 1130507970812559392) (lf 125908377182341) (lf 125908377182341)) (lf 16040902862) (lf 136348770959418))) (node (node (node (lf 1335435) (lf 981868287690752024) (lf 1335435) (lf 1335435)) (node (lf 15637815463) (lf 116561118134336) (lf 15637815463) (lf 15637815463)) (node (lf 6510223377) (lf 1130531064717836382) (lf 6510223377) (lf 6510223377)) (lf 3227913)) (node (node (lf 1695889) (lf 105560230330396) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 119861129461846) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675210) (lf 747682205236772890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408193)) (node (node (lf 118208171548823) (lf 9150449850652492824628) (lf 118208171548823) (lf 118208171548823)) (node (lf 96114251527134608856825886) (lf 1130534357481406472) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 128108474425541) (lf 111063425695806) (lf 128108474425541) (lf 128108474425541)) (lf 1116976279532273688)) (node (node (lf 53330676293661) (lf 9150593966940080570422) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047012361) (lf 1130525563267301412) (lf 7047012361) (lf 7047012361)) (lf 2023635) (lf 981902375571374166))) (node (node (node (lf 1155205) (lf 954846691000483864) (lf 1155205) (lf 1155205)) (node (lf 90068884532267570048622602) (lf 1026926276613275712) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698602707) (lf 111059801817096) (lf 14698602707) (lf 14698602707)) (lf 3277079)) (node (node (lf 2214731785) (lf 16643981340) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 1008926170412744794) (lf 1466419) (lf 1466419)) (node (lf 69825364451407) (lf 91270202834976) (lf 69825364451407) (lf 69825364451407)) (lf 3359067)) (node (node (lf 88520954929289) (lf 1026919679543509044) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691421873) (lf 1130488178931875862) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365787996386) (lf 127557308317776) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 819749699509993516)) (node (node (lf 1008911880453079184) (lf 1008911876090232890) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979607107) (lf 1130511270018580522) (lf 58829979607107) (lf 58829979607107)) (lf 8121147479) (lf 1117015862219309152))) (node (node (node (lf 10268844169) (lf 125354526933016) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292645) (lf 125358016593996) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 1044909887320539144) (lf 52232641372183) (lf 52232641372183)) (lf 3211559)) (node (node (lf 1204243) (lf 8412634126500250615852) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574692) (lf 15033253984) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008928926440472734) (lf 130852890460196) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3285391)) (node (node (lf 981871590588432522) (lf 1116992771199549494) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6644392003) (lf 1130496975293464602) (lf 6644392003) (lf 6644392003)) (node (lf 7181459499) (lf 8560199085085080240196) (lf 7181459499) (lf 7181459499)) (lf 1008906381418037302)) (node (node (lf 10773132750418740527108) (lf 1117009263874179130) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724082885) (lf 16443277380) (lf 114912724082885) (lf 114912724082885)) (lf 140754200477940) (lf 136348771008632)))) (node (node (node (node (lf 548899) (lf 810731504266543128) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 15435874362) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989319) (lf 1130534361507938372) (lf 6375989319) (lf 6375989319)) (lf 17248821441)) (node (node (lf 7527046280383705464964) (lf 100062672109596) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 9150593983432754987092) (lf 3154468903) (lf 3154468903)) (node (lf 696345) (lf 87970996813846) (lf 696345) (lf 696345)) (lf 3408183)) (node (node (lf 954862087250788484) (lf 94566456573996) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1414162721943142426) (lf 1130493675550572552) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 130853293113386) (lf 6913040483) (lf 6913040483)) (lf 3473791)) (node (node (lf 10671579287) (lf 116560447045686) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 1130517866417356832) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131407076245678) (lf 1008911876090232843))) (node (node (node (lf 1597603) (lf 83571339903000) (lf 1597603) (lf 1597603)) (node (lf 15637717129) (lf 963875881829974080) (lf 15637717129) (lf 15637717129)) (node (lf 123159329751244) (lf 8191029983444245594120) (lf 123159329751244) (lf 123159329751244)) (lf 3244301)) (node (node (lf 1302663) (lf 1035940071326973980) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 1008923971389489238) (lf 1450033) (lf 1450033)) (node (lf 9224371956382669815962) (lf 104463939911706) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3547567)) (node (node (lf 6715326495144419672198) (lf 7896161325630509187124) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864796144030826654) (lf 1130493675819008012) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1099005867797004484) (lf 130854635290686) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 98965375057948)) (node (node (lf 87046201075363972919820304) (lf 1035927976967716918) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 860229) (lf 16845684774) (lf 860229) (lf 860229)) (lf 2056371) (lf 1035947770391609434))) (node (node (node (lf 1613957) (lf 8265105198911463276568) (lf 1613957) (lf 1613957)) (node (lf 783720904639398026) (lf 105561572851776) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569875) (lf 130851011411976) (lf 14698569875) (lf 14698569875)) (lf 3375389)) (node (node (lf 5436088337) (lf 810742498040643628) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 125358956118106) (lf 12282405043) (lf 12282405043)) (node (lf 105785658223678075989245982) (lf 114359947362336) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3539291)) (node (node (lf 50029725442067) (lf 136351522422836) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115557105825) (lf 1130500273559961622) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908841) (lf 130857453863016) (lf 1908841) (lf 1908841)) (lf 11543085067)) (node (node (lf 2617548835) (lf 12885426234) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 1130525563669954602) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8523800631) (lf 15301640203))) (node (node (node (lf 352267) (lf 1116976278525526040) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 13691076684) (lf 95119232770189) (lf 95119232770189)) (node (lf 122060220809366) (lf 82472767504396) (lf 122060220809366) (lf 122060220809366)) (lf 3162411)) (node (node (lf 1466515) (lf 918828890439909420) (lf 1466515) (lf 1466515)) (node (lf 65424633159703) (lf 1117015861346893920) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338081) (lf 104464745218086) (lf 6510338081) (lf 6510338081)) (lf 3424627)) (node (node (lf 156132597514252) (lf 8043645207327418089526) (lf 156132597514252) (lf 156132597514252)) (node (lf 15235375299) (lf 1130511268944838682) (lf 15235375299) (lf 15235375299)) (node (lf 876645) (lf 999913472794427462) (lf 876645) (lf 876645)) (lf 1116992772206690358)) (node (node (lf 15369281699) (lf 14362001466) (lf 15369281699) (lf 15369281699)) (node (lf 121509793849485) (lf 16443375696) (lf 121509793849485) (lf 121509793849485)) (lf 2105595) (lf 963853888912588824)))) (node (node (node (node (lf 1204357) (lf 8264961083723387158552) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 16643981370) (lf 12282355879) (lf 12282355879)) (node (lf 14966989007) (lf 138004279394374) (lf 14966989007) (lf 14966989007)) (lf 3219847)) (node (node (lf 385041) (lf 112155286781980) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 1026937271729553492) (lf 7449468967) (lf 7449468967)) (node (lf 8120967193) (lf 111060741341206) (lf 8120967193) (lf 8120967193)) (lf 3440955)) (node (node (lf 47832447000599) (lf 8043600170231632674868) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565801316524) (lf 16442785800) (lf 105565801316524) (lf 105565801316524)) (node (lf 15369789603) (lf 8560226092389193351210) (lf 15369789603) (lf 15369789603)) (lf 819738704393715736)) (node (node (lf 14966579351) (lf 117659958689846) (lf 14966579351) (lf 14966579351)) (node (lf 5436399685) (lf 1130496975964553252) (lf 5436399685) (lf 5436399685)) (lf 1666396739890462770) (lf 12886040640))) (node (node (node (lf 2483101701) (lf 8412580072309605793816) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881714614408) (lf 9150566950839874437184) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 123159329734800) (lf 738665110377365512) (lf 123159329734800) (lf 123159329734800)) (lf 3211535)) (node (node (lf 1695903) (lf 14630469660) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 126458199326806) (lf 11879702701) (lf 11879702701)) (node (lf 15101305045) (lf 122056126218266) (lf 15101305045) (lf 15101305045)) (lf 3457353)) (node (node (lf 7896026205551422750854) (lf 954862085505450036) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864796144030826654) (lf 16442818572) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1099005867796758692) (lf 130855037943876) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 117656804573212)) (node (node (lf 123705863954585) (lf 100064014712886) (lf 123705863954585) (lf 123705863954585)) (node (lf 663561) (lf 1130514568285077542) (lf 663561) (lf 663561)) (lf 9224480056518695862450) (lf 1117012563684425818))) (node (node (node (lf 319495) (lf 8265123213309972791320) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 116561923440716) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 8191210127429340741640) (lf 14295916741) (lf 14295916741)) (lf 3178785)) (node (node (lf 11879456909) (lf 864785690750566444) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 14630600794) (lf 12282388627) (lf 12282388627)) (node (lf 123710025162959) (lf 7674701306558673305632) (lf 123710025162959) (lf 123710025162959)) (lf 3490145)) (node (node (lf 85231410240267290920763402) (lf 954863182198292534) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231151776) (lf 137998776188950) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8121032805) (lf 999903577189695550) (lf 8121032805) (lf 8121032805)) (lf 864790088797028363)) (node (node (lf 11476967587) (lf 1008918473160097850) (lf 11476967587) (lf 11476967587)) (node (lf 8043708269824413548682) (lf 16845766704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130743) (lf 15436177510))) (node (node (node (lf 1400971) (lf 864785690750451740) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 8265105231896812109908) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568553951382) (lf 91268860657676) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178801)) (node (node (lf 14161207443) (lf 9150539918246993887276) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 15301853284) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025212113) (lf 114360350015526) (lf 123710025212113) (lf 123710025212113)) (lf 3375481)) (node (node (lf 4228128799) (lf 864791191127326774) (lf 4228128799) (lf 4228128799)) (node (lf 6778626117) (lf 1130525562596212762) (lf 6778626117) (lf 6778626117)) (node (lf 827437) (lf 8781695128555888640080) (lf 827437) (lf 827437)) (lf 105557411708939)) (node (node (lf 11611185285) (lf 1035947767908483130) (lf 11611185285) (lf 11611185285)) (node (lf 990906280989769924) (lf 16846225512) (lf 990906280989769924) (lf 990906280989769924)) (lf 2105565) (lf 1116976278524887064)))) (node (node (node (node (lf 1204359) (lf 819738703521300504) (lf 1204359) (lf 1204359)) (node (lf 11879637157) (lf 112163071557696) (lf 11879637157) (lf 11879637157)) (node (lf 16040845519) (lf 1130534361910591562) (lf 16040845519) (lf 16040845519)) (lf 3318163)) (node (node (lf 1187979) (lf 963875879145439260) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 14228111444) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224275482) (lf 855766397270605846) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244351)) (node (node (lf 84023517546408279781031942) (lf 864790088797077556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 1130514566271811592) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 1044931877553094704) (lf 1876069) (lf 1876069)) (lf 981868290979348504)) (node (node (lf 35736342749213) (lf 119858981978166) (lf 35736342749213) (lf 35736342749213)) (node (lf 7047094343) (lf 1130507971080994852) (lf 7047094343) (lf 7047094343)) (lf 2007251) (lf 1117004867103031372))) (node (node (node (lf 9463472261) (lf 112160387203096) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 9150593972437638709312) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 6494019600652427411464) (lf 14430150867) (lf 14430150867)) (lf 3326223)) (node (node (lf 1140957193) (lf 15301640220) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 1117010363385987158) (lf 11879686289) (lf 11879686289)) (node (lf 53332690034775) (lf 8191210137324945391642) (lf 53332690034775) (lf 53332690034775)) (lf 3342667)) (node (node (lf 1677910025) (lf 981883683269722164) (lf 1677910025) (lf 1677910025)) (node (lf 1441187619047604256) (lf 1130514566540247052) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731273252903) (lf 15570108486) (lf 57731273252903) (lf 57731273252903)) (lf 1138716)) (node (node (lf 123708011454609) (lf 918839882200645690) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 1130534359494672422) (lf 1663051) (lf 1663051)) (lf 2007221) (lf 123154631311456))) (node (node (node (lf 1368199) (lf 8486511163792654336024) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 9150548943038434689100) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376054867) (lf 8191237149027105013768) (lf 6376054867) (lf 6376054867)) (lf 3178789)) (node (node (lf 14026940553) (lf 11543199788) (lf 14026940553) (lf 14026940553)) (node (lf 20669964338) (lf 125359358771296) (lf 20669964338) (lf 20669964338)) (node (lf 1008928926708973774) (lf 11006427172) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3424615)) (node (node (lf 86871821664394) (lf 1026920777309962294) (lf 86871821664394) (lf 86871821664394)) (node (lf 1597507) (lf 1130534358420930582) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 936856480001867844) (lf 16712016101) (lf 16712016101)) (lf 1116991672695062580)) (node (node (lf 12013887651) (lf 112158642372666) (lf 12013887651) (lf 12013887651)) (node (lf 981897982089117834) (lf 1130517867491098672) (lf 981897982089117834) (lf 981897982089117834)) (lf 1117028512710705334) (lf 9329164394))) (node (node (node (lf 80999653353768227677749252) (lf 819754091852234780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580123788) (lf 963886876946251860) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 794711) (lf 114358605185036) (lf 794711) (lf 794711)) (lf 3309873)) (node (node (lf 14295670931) (lf 1008900881645305900) (lf 14295670931) (lf 14295670931)) (node (lf 1107989974220161174) (lf 1117019159881777254) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 141302345375905) (lf 8560172046994641551398) (lf 141302345375905) (lf 141302345375905)) (lf 3539321)) (node (node (lf 6375596059) (lf 7896125297933001785398) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 1130494776672829472) (lf 125908377182403) (lf 125908377182403)) (lf 69826438324303) (lf 119856096297018)) (node (node (lf 15369281669) (lf 119855223881786) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 1130514569895690302) (lf 1695823) (lf 1695823)) (lf 1153058959936684220) (lf 94568200896536))))) (node (node (node (node (node (lf 155659) (lf 8043591147639215128600) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 15301640250) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214727) (lf 138001863196740) (lf 5302214727) (lf 5302214727)) (lf 1720444884026638398)) (node (node (lf 112711552835717) (lf 100059450884124) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 8412724220483030745172) (lf 3288719399) (lf 3288719399)) (node (lf 794709) (lf 1044912086343794700) (lf 794709) (lf 794709)) (lf 3506485)) (node (node (lf 98966248243332) (lf 126455380754476) (lf 98966248243332) (lf 98966248243332)) (node (lf 1414164371814629418) (lf 1130485978969063432) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1153045214564843680) (lf 11409080362) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3383707)) (node (node (lf 10805829783) (lf 918834387998048310) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276964839618) (lf 1130511269347491872) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16040902830) (lf 8456192011))) (node (node (node (lf 1597579) (lf 83569997725720) (lf 1597579) (lf 1597579)) (node (lf 15637733513) (lf 9150539929242110165056) (lf 15637733513) (lf 15637733513)) (node (lf 12396644407632502292496) (lf 1130534363252768862) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3293449)) (node (node (lf 1302667) (lf 12885426204) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 9150566962934502342742) (lf 12819226791) (lf 12819226791)) (node (lf 9224371956933029675162) (lf 93468823470106) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440961)) (node (node (lf 118209782161559) (lf 864790092957876276) (lf 118209782161559) (lf 118209782161559)) (node (lf 96114251527134608588390430) (lf 1130485979237498892) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 128108474425509) (lf 114361960628286) (lf 128108474425509) (lf 128108474425509)) (lf 83571944439832)) (node (node (lf 53330676293657) (lf 1008906380545622070) (lf 53330676293657) (lf 53330676293657)) (node (lf 663621) (lf 1130534359360454692) (lf 663621) (lf 663621)) (lf 2023603) (lf 14362402902))) (node (node (node (lf 11074117765) (lf 9150539907251877609496) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 126456722931776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 114358336749576) (lf 14430134467) (lf 14430134467)) (lf 3293463)) (node (node (lf 3288473609) (lf 1032220) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 123159932829786) (lf 3691421747) (lf 3691421747)) (node (lf 69825364418639) (lf 104464342564896) (lf 69825364418639) (lf 69825364418639)) (lf 3391835)) (node (node (lf 10805780617) (lf 126455917625396) (lf 10805780617) (lf 10805780617)) (node (lf 106115691421857) (lf 1130491477466808342) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394278) (lf 130855843250256) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 981879286095626284)) (node (node (lf 8265006124671624741008) (lf 1026926274868150330) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 99739700883462732043010058) (lf 138000118366250) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121147447) (lf 123153758814219))) (node (node (node (lf 684626317392527492) (lf 9150611964845915668504) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511147) (lf 9150611993433217990732) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609976631447) (lf 8191291192222633558024) (lf 122609976631447) (lf 122609976631447)) (lf 3227943)) (node (node (lf 1812127763) (lf 918828889097732140) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1117015860944126048) (lf 1499191) (lf 1499191)) (node (lf 1004422578034032798) (lf 7231979450987862016036) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309935)) (node (node (lf 18143888236557) (lf 100064014319670) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1130500273828397082) (lf 13624713411) (lf 13624713411)) (node (lf 7181262891) (lf 8191291225207982391364) (lf 7181262891) (lf 7181262891)) (lf 100064887128118)) (node (node (lf 10773348923200854310916) (lf 116556688949306) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724082829) (lf 2007110) (lf 114912724082829) (lf 114912724082829)) (lf 136905708437736) (lf 774702701744455704)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738698957897752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 126452293746746) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 138002265882694) (lf 7449731143) (lf 7449731143)) (lf 141303889002688)) (node (node (lf 918828891648401546) (lf 1116992771199516700) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228243499) (lf 1008922873220038740) (lf 4228243499) (lf 4228243499)) (node (lf 8120868889) (lf 91269531746326) (lf 8120868889) (lf 8120868889)) (lf 3424567)) (node (node (lf 116560313335940) (lf 136350985551916) (lf 116560313335940) (lf 116560313335940)) (node (lf 12953559221) (lf 1130494775062216712) (lf 12953559221) (lf 12953559221)) (node (lf 7181492323) (lf 7231979454286396899370) (lf 7181492323) (lf 7181492323)) (lf 3506559)) (node (node (lf 12819095707) (lf 9150539923744552026166) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839556) (lf 1130525562998865952) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 974931) (lf 1035933476740448320))) (node (node (node (lf 7158066364012550996100) (lf 7822284261949826400280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815433) (lf 8265123235300205346880) (lf 15637815433) (lf 15637815433)) (node (lf 1008921229322190992) (lf 84671522357256) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3260685)) (node (node (lf 1433735) (lf 1026937269984591900) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 123159664394326) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101305051) (lf 10335338522) (lf 15101305051) (lf 15101305051)) (lf 3211591)) (node (node (lf 7895918115861830975622) (lf 8265096207105371308084) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105565935550638) (lf 1130494775330652172) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099005867797004452) (lf 13153910852) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 100064886702108)) (node (node (lf 87046201075363972919787536) (lf 126456051843126) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 565257) (lf 1130507971215212582) (lf 565257) (lf 565257)) (lf 1859795) (lf 119856096428122))) (node (node (node (lf 13221798021) (lf 963853890255241240) (lf 13221798021) (lf 13221798021)) (node (lf 95669055742090) (lf 136352327729216) (lf 95669055742090) (lf 95669055742090)) (node (lf 8043744303020015894674) (lf 7231979435594699227144) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3440925)) (node (node (lf 5436219409) (lf 98967589650476) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 1035947768177016922) (lf 12148170915) (lf 12148170915)) (node (lf 123710025195735) (lf 122056528871456) (lf 123710025195735) (lf 123710025195735)) (lf 3277151)) (node (node (lf 50031738724379) (lf 12080627764) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197630113) (lf 16845553686) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500755045) (lf 882809985267433534) (lf 66527500755045) (lf 66527500755045)) (lf 11543863340)) (node (node (lf 2885984291) (lf 1116998268757737530) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 1130531061228175402) (lf 113813212455107) (lf 113813212455107)) (lf 7986798679) (lf 15301959780))) (node (node (node (lf 614411) (lf 136349643374616) (lf 614411) (lf 614411)) (node (lf 103915460059277) (lf 1117004865827848268) (lf 103915460059277) (lf 103915460059277)) (node (lf 1108007568553951382) (lf 6125012663782550487052) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195179)) (node (node (lf 1728659) (lf 7896161321232462676012) (lf 1728659) (lf 1728659)) (node (lf 11437512784544503578662) (lf 126459138850916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332689952801) (lf 107763280150566) (lf 53332689952801) (lf 53332689952801)) (lf 3506547)) (node (node (lf 1302559) (lf 8265006136212335362102) (lf 1302559) (lf 1302559)) (node (lf 1017928978064244931) (lf 137999044624410) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 876621) (lf 1044949469739221062) (lf 876621) (lf 876621)) (lf 1116992772475125814)) (node (node (lf 125905692565667) (lf 117656200593466) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301381) (lf 16846028880) (lf 121510062301381) (lf 121510062301381)) (lf 2056413) (lf 1008889885857382424)))) (node (node (node (node (lf 1335429) (lf 8412535036313332006936) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 1032250) (lf 15503581351) (lf 15503581351)) (node (lf 16040730831) (lf 138004682096710) (lf 16040730831) (lf 16040730831)) (lf 3227907)) (node (node (lf 647185) (lf 119852807700508) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 126458065109076) (lf 7449600047) (lf 7449600047)) (node (lf 991257) (lf 114359276273686) (lf 991257) (lf 991257)) (lf 3473723)) (node (node (lf 84022336846697872777953286) (lf 100067638165556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 16845438984) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 11811733552) (lf 15504007363) (lf 15504007363)) (lf 83572212318232)) (node (node (lf 14966841503) (lf 963870384271835190) (lf 14966841503) (lf 14966841503)) (node (lf 581701) (lf 1130500274499485732) (lf 581701) (lf 581701)) (lf 2023669) (lf 1116998270033264704))) (node (node (node (lf 4630585349) (lf 8486367048604578218008) (lf 4630585349) (lf 4630585349)) (node (lf 127554490237064) (lf 981890280339488832) (lf 127554490237064) (lf 127554490237064)) (node (lf 1728595) (lf 7453223270889304653832) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 1695919) (lf 1035951066443415580) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 9150621006130030886998) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101305037) (lf 127553684439066) (lf 15101305037) (lf 15101305037)) (lf 3490121)) (node (node (lf 1253401) (lf 117659824472116) (lf 1253401) (lf 1253401)) (node (lf 105015575691422) (lf 16845471756) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 13556596806) (lf 1892455) (lf 1892455)) (lf 119856096296988)) (node (node (lf 123708011454623) (lf 136351656640566) (lf 123708011454623) (lf 123708011454623)) (node (lf 7047094281) (lf 1130517866820010022) (lf 7047094281) (lf 7047094281)) (lf 2040053) (lf 119855828156506))) (node (node (node (lf 581639) (lf 119856968712216) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 9150539935839179931724) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832804037) (lf 8560145008904202862600) (lf 14832804037) (lf 14832804037)) (lf 3211553)) (node (node (lf 14026940557) (lf 918828887084318764) (lf 14026940557) (lf 14026940557)) (node (lf 819754100241744018) (lf 136354072559706) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123710025162911) (lf 8191210140623480274976) (lf 123710025162911) (lf 123710025162911)) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 963870381587251254) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595480224) (lf 1130514567211335702) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835916005) (lf 1044939574134489150) (lf 136904835916005) (lf 136904835916005)) (lf 981883684142137396)) (node (node (lf 12013838499) (lf 1035940071326974010) (lf 12013838499) (lf 12013838499)) (node (lf 927853687049044106) (lf 1130507971886301232) (lf 927853687049044106) (lf 927853687049044106)) (lf 16577781975) (lf 1117019160754192486))) (node (node (node (lf 1663115) (lf 1008900880973791260) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 963886875604074580) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510272597) (lf 7453232280287582666764) (lf 6510272597) (lf 6510272597)) (lf 3211569)) (node (node (lf 14161240211) (lf 963864885371519020) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 15435907174) (lf 135801968320663) (lf 135801968320663)) (node (lf 141302345490641) (lf 127554489745446) (lf 141302345490641) (lf 141302345490641)) (lf 3408249)) (node (node (lf 6375612447) (lf 105565330604086) (lf 6375612447) (lf 6375612447)) (node (lf 6778691653) (lf 1130531060154433562) (lf 6778691653) (lf 6778691653)) (lf 630829) (lf 105562444922938)) (node (node (lf 15369347237) (lf 119853881704506) (lf 15369347237) (lf 15369347237)) (node (lf 990906280989769868) (lf 16846274670) (lf 990906280989769868) (lf 990906280989769868)) (lf 2105533) (lf 83571339657240)))) (node (node (node (node (lf 1335431) (lf 864774695634288664) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 7896161332227578953792) (lf 11208532105) (lf 11208532105)) (node (lf 1071978771065200842) (lf 1130525566220091472) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3449251)) (node (node (lf 1187975) (lf 981890277923356700) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 1117009264277127252) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224209946) (lf 8191210135125922136086) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277119)) (node (node (lf 100615582834835) (lf 12080070708) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823216705591) (lf 1130517864806744072) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806309) (lf 1071953475719970864) (lf 6778806309) (lf 6778806309)) (lf 1008889888743620632)) (node (node (lf 35736342732825) (lf 9150566945342316298294) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436399625) (lf 137999715713060) (lf 5436399625) (lf 5436399625)) (lf 2007219) (lf 1117009264881107028))) (node (node (node (lf 1122437) (lf 9150503878454858579992) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 1008911878103760960) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 104462731952136) (lf 14698586323) (lf 14698586323)) (lf 3162391)) (node (node (lf 2214731789) (lf 15435874332) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 136353804124246) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701915) (lf 8781505947684724785178) (lf 69825498701915) (lf 69825498701915)) (lf 3178833)) (node (node (lf 2214797321) (lf 123157382692916) (lf 2214797321) (lf 2214797321)) (node (lf 175926223028272) (lf 1130517865075179532) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 15972810822) (lf 61029808136231) (lf 61029808136231)) (lf 136348770959388)) (node (node (lf 864779649745617040) (lf 954868679756480570) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 50032947060803) (lf 1130500274902138922) (lf 50032947060803) (lf 50032947060803)) (lf 2023543) (lf 15033491552))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (node (lf 3020251149) (lf 119860458373196) (lf 3020251149) (lf 3020251149)) (node (lf 6376054855) (lf 8560172030501967134728) (lf 6376054855) (lf 6376054855)) (lf 3195173)) (node (node (lf 11879587985) (lf 8265006130714777223212) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856932) (lf 9150612004428334268512) (lf 169328347856932) (lf 169328347856932)) (node (lf 8265145767599913156766) (lf 111061680865316) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457383)) (node (node (lf 981871590588432522) (lf 1035927976698921014) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 1130491477735243802) (lf 5033730115) (lf 5033730115)) (node (lf 136355080093924) (lf 999906875724578884) (lf 136355080093924) (lf 136355080093924)) (lf 864791193341919286)) (node (node (lf 15235113123) (lf 963886874261880890) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 1130525564072607792) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 16643981323))) (node (node (node (lf 81000833945388945089052676) (lf 954862082686615580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846771849111306380) (lf 8412697198885266473044) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8120967255) (lf 122055186694156) (lf 8120967255) (lf 8120967255)) (lf 3375413)) (node (node (lf 12147957893) (lf 9150593961442522431532) (lf 12147957893) (lf 12147957893)) (node (lf 1107986125593821334) (lf 16643981418) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1153045214564942032) (lf 1044926379994955814) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3187075)) (node (node (lf 4228112407) (lf 8043699250522946633782) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 1130496975696117792) (lf 125908377247941) (lf 125908377247941)) (lf 69826438324271) (lf 123154631229498)) (node (node (lf 125906229502117) (lf 123152416636986) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465227) (lf 1130517868430622782) (lf 5436465227) (lf 5436465227)) (lf 69826438225983) (lf 9150359763266782461976))))) (node (node (node (node (node (lf 286739) (lf 8412526029114077249560) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 125352782102586) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 1130517868833275972) (lf 6375989323) (lf 6375989323)) (lf 17249018081)) (node (node (lf 774698310208405636) (lf 864791188308672540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259887) (lf 1008922871877861460) (lf 4228259887) (lf 4228259887)) (node (lf 8120967253) (lf 8560226075896518934540) (lf 8120967253) (lf 8120967253)) (lf 3522869)) (node (node (lf 116558434287748) (lf 11543593004) (lf 116558434287748) (lf 116558434287748)) (node (lf 1414164371814629402) (lf 1130488177992351752) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214430625952) (lf 114360618450986) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3408255)) (node (node (lf 12819112095) (lf 8265096208204882935862) (lf 12819112095) (lf 12819112095)) (node (lf 954875284410613892) (lf 137999447277600) (lf 954875284410613892) (lf 954875284410613892)) (lf 16040706222) (lf 9329164346))) (node (node (node (lf 1335443) (lf 10201022488) (lf 1335443) (lf 1335443)) (node (lf 11879620745) (lf 954868682575216704) (lf 11879620745) (lf 11879620745)) (node (lf 123709085573325) (lf 1130534363923857512) (lf 123709085573325) (lf 123709085573325)) (lf 3178765)) (node (node (lf 1433739) (lf 1116998268757737500) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 981902374967394390) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029609626) (lf 7010528444612839030810) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3506497)) (node (node (lf 118209782145171) (lf 918833287144243252) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691372719) (lf 1130488178260787212) (lf 106115691372719) (lf 106115691372719)) (node (lf 125909316706469) (lf 122058542137406) (lf 125909316706469) (lf 125909316706469)) (lf 83572212875288)) (node (node (lf 87045020344130017658339344) (lf 125356540198966) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7047094341) (lf 1130496976098770982) (lf 7047094341) (lf 7047094341)) (lf 2056419) (lf 1117010364392734806))) (node (node (node (lf 13221601413) (lf 954846692342661144) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664867) (lf 1035933475868033088) (lf 96218878664867) (lf 96218878664867)) (node (lf 14430134419) (lf 122054918258696) (lf 14430134419) (lf 14430134419)) (lf 3195163)) (node (node (lf 5435957257) (lf 136347898544156) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 9150593986731289870426) (lf 3959857203) (lf 3959857203)) (node (lf 105784551419033653416149022) (lf 107762877497376) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440987)) (node (node (lf 87971199107208) (lf 1035926878798266420) (lf 87971199107208) (lf 87971199107208)) (node (lf 106115691323553) (lf 1130494776001740822) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108013067185963174) (lf 127558247841886) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 1035922481624170540)) (node (node (lf 1008911880453030032) (lf 1035933474257109050) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99740291179273090748661770) (lf 1130514568553513002) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8523800679) (lf 123154631475296))) (node (node (node (lf 106507) (lf 126454038577176) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 126457528238156) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804653068439) (lf 8560226073697495678984) (lf 135804653068439) (lf 135804653068439)) (lf 3260711)) (node (node (lf 1237139) (lf 112161729380396) (lf 1237139) (lf 1237139)) (node (lf 30239992635415) (lf 136354475212896) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 1071946878650204196) (lf 1843297) (lf 1843297)) (lf 3482023)) (node (node (lf 156132798865434) (lf 7822284278442500816950) (lf 156132798865434) (lf 156132798865434)) (node (lf 14161584323) (lf 16845586458) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 8781695121958818873412) (lf 61030076604459) (lf 61030076604459)) (lf 12214255627)) (node (node (lf 11611185315) (lf 981902372551442490) (lf 11611185315) (lf 11611185315)) (node (lf 121509793849541) (lf 2056262) (lf 121509793849541) (lf 121509793849541)) (lf 140754200461544) (lf 810731499300290584)))) (node (node (node (node (lf 1106053) (lf 7084369463003828371480) (lf 1106053) (lf 1106053)) (node (lf 12282290339) (lf 868410) (lf 12282290339) (lf 12282290339)) (node (lf 7449862223) (lf 138002668585030) (lf 7449862223) (lf 7449862223)) (lf 3187075)) (node (node (lf 918828891447050372) (lf 100064014286876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449468971) (lf 125358553464916) (lf 7449468971) (lf 7449468971)) (node (lf 991329) (lf 104463671476246) (lf 991329) (lf 991329)) (lf 3359035)) (node (node (lf 116560313385092) (lf 11543756844) (lf 116560313385092) (lf 116560313385092)) (node (lf 12953559213) (lf 1130496974085505032) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 1044928579018211370) (lf 15504023779) (lf 15504023779)) (lf 3539327)) (node (node (lf 14966579355) (lf 954863185017077814) (lf 14966579355) (lf 14966579355)) (node (lf 6912925767) (lf 1130534359092019232) (lf 6912925767) (lf 6912925767)) (lf 974899) (lf 105562445267008))) (node (node (node (lf 1089541) (lf 7896071238244798824472) (lf 1089541) (lf 1089541)) (node (lf 96768164659336) (lf 8412697187890150195264) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912791199888) (lf 87970057289736) (lf 114912791199888) (lf 114912791199888)) (lf 3293453)) (node (node (lf 1695879) (lf 116556688949276) (lf 1695879) (lf 1695879)) (node (lf 1369121227842879504) (lf 9150593984532266614870) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832853205) (lf 111061009776666) (lf 14832853205) (lf 14832853205)) (lf 3227975)) (node (node (lf 7896026202252887867526) (lf 116560312827956) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565935550622) (lf 1130496974353940492) (lf 105565935550622) (lf 105565935550622)) (node (lf 9003056068993060733092) (lf 114362363281476) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 105557411463179)) (node (node (lf 87046201075363972785569808) (lf 1035927978309894198) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 7046995977) (lf 1130511269750145062) (lf 7046995977) (lf 7046995977)) (lf 1859763) (lf 14630469643))) (node (node (node (lf 73735) (lf 9150548914451132366872) (lf 73735) (lf 73735)) (node (lf 94569476931722) (lf 12885934144) (lf 94569476931722) (lf 94569476931722)) (node (lf 1744981) (lf 855758700689211400) (lf 1744981) (lf 1744981)) (lf 3490077)) (node (node (lf 9731940489) (lf 819749697295401004) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (node (lf 123710025195727) (lf 127554087092256) (lf 123710025195727) (lf 123710025195727)) (lf 3318163)) (node (node (lf 50031738740763) (lf 1116991672091082804) (lf 50031738740763) (lf 50031738740763)) (node (lf 869299194305052832) (lf 1130507970141470742) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047274597) (lf 7674728344649111994430) (lf 7047274597) (lf 7047274597)) (lf 94567329153068)) (node (node (lf 2886000675) (lf 105561572507706) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 1130534359763107882) (lf 120410416455883) (lf 120410416455883)) (lf 16712130791) (lf 125352782102539))) (node (node (node (lf 1155211) (lf 10201579544) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 136353133035596) (lf 103915728511141) (lf 103915728511141)) (node (lf 135254360342678) (lf 6272586616372495335436) (lf 135254360342678) (lf 135254360342678)) (lf 3244331)) (node (node (lf 10403111059) (lf 954857686116761644) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 15301689444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510223393) (lf 11140644902) (lf 6510223393) (lf 6510223393)) (lf 3539315)) (node (node (lf 2214846491) (lf 8412580088802280210486) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1130514567479771162) (lf 1613893) (lf 1613893)) (node (lf 876589) (lf 1071984262045827142) (lf 876589) (lf 876589)) (lf 100064887291958)) (node (node (lf 125906229436579) (lf 1008926169741606970) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724033677) (lf 16846143582) (lf 114912724033677) (lf 114912724033677)) (lf 2056381) (lf 1035911484024258584)))) (node (node (node (node (lf 1597573) (lf 100065759117336) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 136347898544186) (lf 15503646887) (lf 15503646887)) (node (lf 14966972619) (lf 1130517869235929162) (lf 14966972619) (lf 14966972619)) (lf 3252619)) (node (node (lf 385055) (lf 475164) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 14227947604) (lf 11879702699) (lf 11879702699)) (node (lf 1794139) (lf 122055857782806) (lf 1794139) (lf 1794139)) (lf 3506491)) (node (node (lf 84023517438318590189256710) (lf 9150404814656219037748) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 1130507969201946632) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 114361021104176) (lf 15504007331) (lf 15504007331)) (lf 954846692946640920)) (node (node (lf 8191210140627843104918) (lf 8265123229802647207990) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4765294601) (lf 16443015204) (lf 4765294601) (lf 4765294601)) (lf 2056437) (lf 105561572507659))) (node (node (node (lf 2483134469) (lf 105563317338136) (lf 2483134469) (lf 2483134469)) (node (lf 127555161342088) (lf 8486511185782886891584) (lf 127555161342088) (lf 127555161342088)) (node (lf 6107603027) (lf 8781388844198808289288) (lf 6107603027) (lf 6107603027)) (lf 3260687)) (node (node (lf 7600842271574581133446) (lf 15033171996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460911) (lf 1035945570495938646) (lf 12953460911) (lf 12953460911)) (node (lf 14832804045) (lf 130852219371546) (lf 14832804045) (lf 14832804045)) (lf 3195211)) (node (node (lf 18143619768329) (lf 119858847760436) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 1130507969470382092) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 13959299142) (lf 61029942616135) (lf 61029942616135)) (lf 126453166161948)) (node (node (lf 106113677861009) (lf 12214845494) (lf 106113677861009) (lf 106113677861009)) (node (lf 860169) (lf 1130525563401519142) (lf 860169) (lf 860169)) (lf 2007269) (lf 119855223881739))) (node (node (node (lf 1122439) (lf 9150566928849641881624) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 8043744298613848326220) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098999269653364932) (lf 882780298453483528) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244321)) (node (node (lf 10805715081) (lf 981879282807029804) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 14630764634) (lf 1482805) (lf 1482805)) (node (lf 122610245099727) (lf 91270471270436) (lf 122610245099727) (lf 122610245099727)) (lf 3457381)) (node (node (lf 85232590957989897477251082) (lf 981884780365168694) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027620231053472) (lf 1130517865746268182) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15638257893) (lf 8191291221909447508030) (lf 15638257893) (lf 15638257893)) (lf 12080021515)) (node (node (lf 15235063971) (lf 112157300195386) (lf 15235063971) (lf 15235063971)) (node (lf 981897982156300426) (lf 138000521019440) (lf 981897982156300426) (lf 981897982156300426)) (lf 16577781943) (lf 868363))) (node (node (node (lf 1155085) (lf 94565113888796) (lf 1155085) (lf 1155085)) (node (lf 846773498580123812) (lf 117661971955796) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 712789) (lf 104463000387596) (lf 712789) (lf 712789)) (lf 3244337)) (node (node (lf 12147957907) (lf 117659287601196) (lf 12147957907) (lf 12147957907)) (node (lf 855784546461073558) (lf 136354877866086) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025113761) (lf 130853024677926) (lf 123710025113761) (lf 123710025113761)) (lf 3424633)) (node (node (lf 2080595991) (lf 9150449851752004452406) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 1130534358689366042) (lf 117111747289283) (lf 117111747289283)) (lf 1957999) (lf 117656804573242)) (node (node (lf 12148056197) (lf 14630469690) (lf 12148056197) (lf 12148056197)) (node (lf 990904631520952460) (lf 1130511271360757822) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007229) (lf 7084324427007554584600)))) (node (node (node (node (lf 1597575) (lf 954846689523875864) (lf 1597575) (lf 1597575)) (node (lf 15637733541) (lf 8043735284817523802176) (lf 15637733541) (lf 15637733541)) (node (lf 1712209) (lf 1130531063778312272) (lf 1712209) (lf 1712209)) (lf 3178761)) (node (node (lf 1302673) (lf 1026926274868150300) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8412697199984778100822) (lf 11745452199) (lf 11745452199)) (node (lf 1558295504352788506) (lf 7010483408616565243930) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3350935)) (node (node (lf 118207768879251) (lf 8043645206227906461748) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216705567) (lf 1130525561388253192) (lf 69823216705567) (lf 69823216705567)) (node (lf 6778560549) (lf 8560226095687728234544) (lf 6778560549) (lf 6778560549)) (lf 1035911486239457304)) (node (node (lf 53328528777241) (lf 981884782781349942) (lf 53328528777241) (lf 53328528777241)) (node (lf 860231) (lf 1130514568150859812) (lf 860231) (lf 860231)) (lf 2056439) (lf 116556688949259))) (node (node (node (lf 11074084997) (lf 7896161310237346398232) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 8486529200181396406336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 107761266884616) (lf 14295916739) (lf 14295916739)) (lf 3211543)) (node (node (lf 3288473613) (lf 126452293746716) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 14362329174) (lf 12953460881) (lf 12953460881)) (node (lf 69825498701911) (lf 8781559990880253329434) (lf 69825498701911) (lf 69825498701911)) (lf 3391829)) (node (node (lf 10805780631) (lf 9150593965840568942644) (lf 10805780631) (lf 10805780631)) (node (lf 175926223028256) (lf 1130525561656688652) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214782563847118798918) (lf 114362765934666) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 8455946251)) (node (node (lf 1008894837821472912) (lf 963875879145439290) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 58829979623499) (lf 16845717546) (lf 58829979623499) (lf 58829979623499)) (lf 8523817079) (lf 15033171979))) (node (node (node (lf 9739988966106397196292) (lf 9150593950447406153752) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 981896877409255500) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376054807) (lf 936823494653034504) (lf 6376054807) (lf 6376054807)) (lf 3227941)) (node (node (lf 14027071633) (lf 105564659515436) (lf 14027071633) (lf 14027071633)) (node (lf 20669964324) (lf 1026943868799320160) (lf 20669964324) (lf 20669964324)) (node (lf 1008928926708973726) (lf 114360215797796) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3457387)) (node (node (lf 119857371897994) (lf 100062672142390) (lf 119857371897994) (lf 119857371897994)) (node (lf 5033746499) (lf 1130493676758532122) (lf 5033746499) (lf 5033746499)) (node (lf 7449960523) (lf 1044942872669372484) (lf 7449960523) (lf 7449960523)) (lf 954863185889493046)) (node (node (lf 8338730055520019054755) (lf 1026937269984591930) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436448843) (lf 1130534360165761072) (lf 5436448843) (lf 5436448843)) (lf 206716307161192) (lf 16644137080))) (node (node (node (lf 81000834017446539126980612) (lf 12080021532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580074636) (lf 119860995244116) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 991319) (lf 127552744914956) (lf 991319) (lf 991319)) (lf 3391797)) (node (node (lf 14295441541) (lf 1026915280154820652) (lf 14295441541) (lf 14295441541)) (node (lf 1107989974220062870) (lf 1032298) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1013431976714698912) (lf 8560226090190170095654) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3219847)) (node (node (lf 6375596055) (lf 8486421108292781178934) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 1130500274231050272) (lf 117111747289221) (lf 117111747289221)) (lf 13503516619794991923246) (lf 475147)) (node (node (lf 125905692565637) (lf 15033172026) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 1130525565012131902) (lf 5436465223) (lf 5436465223)) (lf 1720444884563640414) (lf 7527082313574408159256))))))
set_option maxRecDepth 524288 in
private def p24419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199419682e51bdd398629e8b6c9cbf18c43358099029e091272ec06b00a6073c71d82410cc61bfc336461b8c3619923a7cb91008a1d3a725c0531c753916037874f81aa021a330cbd31c9609643a78e4b00d60244721859f0b4e15240c8816317ea2f4c1448e5d16c2073c71d86610cc6183c30986730cda09042b38b6f1bfa2dc40668e449cbb02442cf85a70a9222f23a7ce111c9602442cf85a70a9206440b18bd317ea1d3c12b88bd164d396e0b78165013201f472ac6310dfa189a725ce550122392c72ccb0f1caf0e845e24e4b80e60a841268e4b1c2139560c880590bde17ac72a80730542093412883311c220054067806502860d6272ac0910b3e169c2a4819102c622f45b14e5380de00ec04348bd8bd22b3c505814d117937f62088dfc9ca310242068c0c9c9f185c726c6350131392e03782a1049a09ac1174e498de21aba723c6690d9e1ac2722caf5141608f41574097812e0aba721c05300aa2ec2720c56715e938fe1038e3d8392094271dc1cf040d37f603785e91bf938e611e8a0a9c5717bc2f585ab0b3e0bf41ac832c8e8f0d7c231839082c701c40b1409197ea0a940488e111c561d1c0b68335042e2f4c59a82570e9f241471d89068e8f2fd471580911c220a9402d8e39030e0cc419a82f1042e2f4c59a83370bd2095c71a83fb0806103c3a380b701be06ec2708c1c8e8f1d3c3a485790e8d38ee2bc890e9c730a942f785eb06b20cb419882f1032a2f4c147806b166a095c05f8bef169a103c0288e37813218c43078673055d38d60358257017e38c2719c40d182138ae0488e111bee2efa714c5e90806103c5e48d831795389e07281d69c47017c00081149b2b18a433ac6ff0ce92dd603a8411016d15fe4b088d1047a26c2048ce2b054a01bc7108bf50bde17ac048816d032a06440c6818706b20cb4172821d169a2f4c717857e83af075c04c46e18de2190233dc6410c371bc431a457f962a014414480c517022d9c711813701ca075e31b81d7022902461528ddd1c5601bc710805b17ea17bc2f58331066a02dc19b835905e237cc71282530121025e30d867a81230fec2f48d950122025c7138e29055a19cc30786e11c66105c2bf817716aa159c507814f15a515fe5b78b6d0ace15fc10f853716e938ce7198b7302fe2d0a719c17702f62d626cacbd31c5e0fec71880c50bd2087410f8217160e2c647168b210822365429b8ace9c630a246f5805100aa2d4a717c06900d62d8a716c0cd018a2c72715c2a500de38842f782771bba3892714cb6502ee2d2a713cb6302ee2d22712c06f1bc9388e5a68bef00a2103c04c4ddd8bde17ac04f80d11bb938860ec82509c3f14d41c84e1d85360ae41984e1b850a014c04c8deb0c6a0cdc30b832d0cca0b941024df59bde0cdc172832c9bd317a46f48deb1842378c6fa4e1982ee045270bc2a505f936a61568da90409385637e86609c271bfc3234e118bde09ec13f80730542383e0e982509c1b0fa41f28c1518160e4c6104e0b8dfe18ca704c18705360d1c198415581ca01440aa4de79bce05940378b409bc316ac2cf805900b60bf46f041558c6218cc31a860f0c26185c32986470c8206a40aa84bb022d37660c68dd89c0f01140434e0581ce04aa701c6430dc6199a700c11500be37fe31e86fd0c3d37de0398df69bfb0f941eb4d9f80ea367a6fdc61b0cd137e633480990c3618e20b1c5e902c537de150824c9beb360c6124df38bd237c6038815e9bdf073c1024ded8bd2057a0b1c0ef02c537ae15680990ce61bf43184de9819a0ab4339860f0c6202641ff8c149bcf05945a08de58086021a6f1c40b1829378605580ad0669377e05083349bbb0d641984ddb83f236c26ecc5e91af701c40b1432f8b7e35ea196c32f01620cb26ebc2a90b1602cc1984dc99b921a3a2f1c5b90bc5164618385910935375609282fc9ba705340b34dd18b7e180a6e7c2db1b9b1bd433fc7010cfd370e2e98dc29b97164416d46a18b96180a344c33f05de1a84340c7050d111876340833f0c3a1a92381c7031b931c1433e4dc7858a0b6a6e2c5d11b8718246e0c5b50bc51bae37585928d871b0c382864a9b7f1c143614dbd8c3a1a341774dbb886616ca6dcc64d1b6f1be43404433804e00a428c424985420922125c29f049510ae21580a3086514ae2db852a9b6b004c014838684d3074c13482489b670b8407581049b6316ec18682e29b5f04fc6d6c0e70209179e30385e698bf368c633839f18bd36ae1578da98cc21bf43394da7813e028c2704da5861e17ea6d1c3b10732318a6d0c05701ae051403241d78dc6190a0eac1d503ae16ca6cfc41707b5367620d80b6889b03b42264d9b896a0fd26ccc6090bcd365e2e785e49b2b125c6c184de9b27039c08341c7896a0fe20e0c1c7013e07026c8c5b50bcd363e27b8d8d882610c26c5c34b01ba0b026c4c29d0b1111c623885a308d5361e2f585ed0a0d361627d84f90bf513ce27a84f30bf5137e58d8499163d0f4e03a836507a5136e26f80b309b5360e0c484f71b03104c270459b80ae036c03243d387c610441e94201888a111c2d8859b05c608040f7802c9aff16a42cd8d7d896a17ea6bdc5df0c021bcc0aec7050e0503d607a815c88fb11f45448479155911f623e848714ed35e621f8441005935de1648317060935d60ec829f0431) (q (ReplayFast.packedGroup 6 0xcc707820904ce14d42c58bce9d6f04dc0618e8d02da02c4700828505162d941338b629d6b0a341418bd49d67159c60c4eb186720ac270fc0b3016202ac05285e917f60f6c5fc802b06b6118c70f82189c4702c40528def040a38f45be4e01809e18943678669040a001c0018e008c4b013c31286451c453abe2078de28c37186c1054ead8b0e2e3a755c5e9133e0c644ab4ea981320c9431b86e30d392de65be826316f13a9e203809886bb0a6c1ae4ea583220be2707cb95177a01cc7074ea39d462dda131c1d304c53a8e1818bce9d430a5c5d3426780de099c1264df587f637d45dd8e9f853a161a72ace5501313a76039829e966b05941388b3484c701cc131824e9d37188c3154e9381ca0452735c29b0661292e52580989c430c6419e46918e021a42703c04f018605c40d381150dc2195a317c6cf0c5d09c603780d304e2381a37bc6f70d490a7e0ec829f04a137b6338800d0d9e1862525c6e30c6d233e4678b45027a2c12467c13b02722c223a4c5bf0bbd1b1638086c48def1be437b46bf8c720262309c7010d7d0c7e16382da82bf17a418f88cf0c261d245b3816314962f545a7805102be2e0c06481711bda02c4059818f17fe39ac5e082511c4200ac5d683db050a2fec03684071c6d39ae7358e738b0e300a735c40f1cd537b63a48dec9cd70a0c0358e6a82bf1d242f4815e9bbb09445e04a4b82c61d242f785e90bd637747398e93149539ce2d5859f05f537762d5859f1baf0bec4b9c33712e63a6c5084a4b92e627223a4c5ef00e601bc13d87489217014c6f782051c7a2d8a309c8cf1d16185c3098e6d0661184e467831f1ce62d946eb8b61050a014c04a8e1100de185c74585ef0bd60cdc6f08ddd06b2061c19a80b705ca106420a8b6f16e201b40668613055a2d8c33b82510de207243328204919f0c7c4678e8b16ce06344858330919f283c4678b691d3a0c6457f497392e60c5c18e8a4a92e726cc18c89729d3b2924485c2b9120d233e0b18a0f0b56167c17d8e9d0572242c74f88ce9d3b16ac2cf82fb141e3a744b98a4b1d3f0c745f04e9d8b56167c17d8a0f17c20c6418b89b29d370c6c4af4e9984360be218fc31f141d3a5e71d8e958a6a160a73dc19105f939ce73d8bd2863f0c7c7394e91858e0b6235cc3e517f515fe5fd840918050d760c68334863f3a542bf831504a617bc2d5859f0bd61ae418c831f00e2058c17d897306a20adc1268bbe863f094c5b1831f00e60d7235cc57f062a094c3ed8e9102c62d8c18f835d8392093a18fc2530bd22d8c039824f049a005401581d303b2028405a8281052e0a8c1ed8b5f16c22d945bb8b6f04be014c102806d08122c9c334808b0d9e0f7431c86b9078e0d745b583ef16e2033404c831f15fd15fe5b3857f1d2b0c7457f457f862a15fa749c35502bf060c0af457f82c6094c2d5859f05f615fa748c5ab0b3e0bec4d94e8f9c4a0d62739ce731d1a2da20b1c18b02c53a3603885e901d20582739ce7316cd3a2e1548e898536185a73dc18d02c616ac2cf82ab0c2e0aa419a8e7b05f93a1e164831d060d38960688e249d0b0aa4741c4150b0d39f65b1856716dd137e26f8b069c5b106c2c34095855617bc2f58617055202541968335030e0d6204acdf71bae0aac30b82a91bc216ac2cf82e505fa0644198833702c638bc7408e431cfa02e404a80bf019a3a0c2c380a90832105420d8e2d176a2cf45b88c1d182e303c6f7803b01160d7c24c866907ba1b3c35c83c49d072cbc5e4806f082a02da740c283050a2e9a73ec163055a19dc37886651c8638bc73e820b1cff14d42c24e7d9c862d842c383fb083637ac0bd8bb69baf0aac30b82a90bde17ac6eb8359030e0cd473dc2170b09375e19682171bad39c62058bb09cdf033c7294de5813e02946f24e6d8166161a732ce71168605bc5a24e0b8132382c3364b5196a239bc5974e1b80e60a84126825104a6072470d4e5f8bd20f5c1f283dd1c6b00c403e4e2b8132186c6f74dd98de219925a8c25f04ae2e4a311c6f10c451c162b38bb28cc3014404c867b0235185e0488bf517a6198472f861717662ec42068b4700a2399414485ab0b3e0bf4715832d030e39a419b82a11cda2e9c035860f813218c430786730561185e3308bf517a602442f485ab0b3e0bf4715832d1cd2029c05a82a10e0a0f6c01483651bb2185c5a9839516a1185e717833700a60a245df8be716ce073c206853d02ee081c71a8665166a185c6fe863517da39e606680988e0b397c5f4468f8e0a1a3a609c5390a7a304a73bc0b306690f962f4807507ae2ce41f28c0e9beb10345d8466b81920314584466384b20902309c1cf00a60904335866d0c1e184c33986631bea0ab273acdcd0bbd39ce0c68df29ce305c40bb8b5c8ceb19b433a82ae9cbf19845a680910cc238ac73482a10b3e061c5fa85e90b522efc2b38df316ce397c6c18bef0932398e236845f1541397e5fa80910cc238ac73482a1177e159c731840900da2f4c1448bed019a397a737c2551655368601e8da09cdb05dc6f98b609b9f373c2ef4e6b819238da734c5ab0b3e061c17e83348cc302445fa866117ce14f45d54e67976614f46064d959b2a01fa314c6ff0c51399606680bf176a37f45964e6381222eaa72fc1cf00a617a45698a0f1cbe053c30780990ce618d41588617066e) (ReplayFast.packedGroup 6 0x2cb401a816500f9192602786438a7a38ea316cb870c4b0e5c5c246198006061430c8b8b073a2e1a30cc02f000606142f585ed0a0602940598191081e05b40278069013218cc37f866d0d6e18dc371869d032e18c437e86270c3217f41818323141a280c0d184ed1cbe14f45da461997fa183e1ce8bf8832f01a420784c5175a37745fd84990ace065a262c5fd0606158450843c98ace27d219dc003030a06440178e8d016217a406180c50176031c5ae8b83171a2e3c5bf8b291716099c6fe8b7d17120c0c2b3849913e90c966fc82068007000c5a64197848215d41e4402f8006064c5a640038b56167c0888003175600bc19d831505d20c04312862d098a02ec321831502223a340cb8bef01ca0ba414880b1014a013c3078303064a08140e481cb04a2383c5c98271165d0c960b685e90cd2199436786f10c8a1a6c08d8325097e13040aa81b5132d1316174862501ca01a4148816d009e19245f786190396081433486650d9e1bc431c86450d36026408d84c5064919260b682e90522189403480b30162013c0c48e230cd21b3c31c80991d5a18be2068b868c5b000c5d5802f06760ba408885ab0b3e0c541808625009e03141b0862d0c8618bc612464385d2199c312462f80d20a443178bcb0606259459a895e8c5f05b405980b1014a17a4128824d0056094c1ed8deb08123062316c04f05220ba406283610c4a01a4746816d01620294321860f0c5a17f42078ea88c5b37a47518253049918961488e8d02da02cc05880a50c7a242c33286f10d360c942fe858716ed1866058860f0606383c5df82631731183e2f4862d12ad0cee19d8be08aef159c5e043638526013c062860e86c302cc0588586867702c408880031cd22e02175c5770c2d00be00181111d1a02c431282e7005e2da47348b5c85cf06240ca8b82805f02c408880030c4a18bc19b8bab016619246f28ddd00d205b405980b1009e00bc5fe80c70802026431a86f10cca0cec103402f8cee0bac1738ddd01ca013c1b082070cd21b3c358836317f6101c0174363816602942f483db17f20d6c231840b07210d8605980b1067714d42c58c030a7a2fe2017c06902da013c31c861901320314017833b001a1a8c1b083630e021ba42c946779bba05b40278e35040a19a436786769c6b02cc0588de5852639ca324cbab0006044405980b11cd20cb4172864305263ab2321c04f022205b402e86428c5f2ffc7348b8c8c4b2eac00181111d1a013c2d5859f062a0a4417483011d5625cc312863d00d2199c3178bdd018a2cd43248964966b05b405980b1166a082c33486cf0c7202642bd858718492cd605980b11bc918be174829102da02cc058804f0c5e259459a86cf0cd2082c6f2c5350af2162c6124b35809e19de322813b1d2518be0348291016202940278303029a2f2c128824d04ce07241298b3f040a02ec018807b0c5e19a2333c2e9052204440b6804f00ba0624321c8cf1d26190c37186671c4518f65b9818916b918961748eab0222167c2d484b90c7a0c64312463d88be12e4088859f0b5218f2324c14d111d18f623689948c5b12e4088859f0b522594312c4c108da2552135c5e91d560c5c18d89fa82ab17a44b58a35063a2702001c62504d62eac2f5800305ca0cb42f7819906b2065409b80c31d1a05b40278b6717de03940aa8b990642187c37e863d08be045a0aace8d16ce01a409b80c302da02cc052804f04c62cd45df81a702aa0a2c32c80990dc61004203840b0c5a397c5f44321809e3a02135ce3502da19dc135813701860a44700426b8cee06640888e8d032e189409b80c302da02c40278b61175a3a4c3248641165a1bc434d8de504d62e9c1468303064119de75c8baa84d7094c027826704d62ea45c8828700660ab402f86230ced19267468b6100d2189409b80c302da02c4052804f02ca069c324865906061b8c5d3862d049a094c018807a8c930394034864902a5189619b862505ca0cb47388eb985d238d2017c09f014a00bc0188035166e3ae45fb4ddd816202940e481cf1bb938d61d98bfd1c6a3ade1d68bf69c6b3a345b480e500d204dc061816d0166027c0278eb7022e18f437e86270ca63aec0d484e7085a0f741f78e35166d3aee04f80a502ca2cdc0218eb987de022275bc46117f119262f486490c8e1bc437f86410caa045c0d4845909ce136a738c3370c4a0b941968bad062e0c6c7468b610332027c05285ed0bd622640b281a3165a280c02180890a0e0fbc1d68bae8c4b04dc0618e8d02da013c0018b6100d23a4c31e86430dfa1b8c30f86370c4a02647388b911d0300cc02f4e718186027c052804f00be00bc0188b2d04e2021c5d4826b1d0137d60188ebe8c4b39c45db8195175a0ce46fa8ba8800704dc0618e8d02da3aec0018b650c4a2d7c1318eb916c5189609b80c31d1a05b405980b1009e072c700862505261b3c5bb86691d85000e0b68ebb1d6e04dc061804f1d2618f437e861f00062cc4018805e9d7704dc06182851c01000e027813702da3a4c32186e30cce18f437e861f018602cc0588ebb1c02017c149800300663af4761c2091d8314d42c54ebf82ca01ea75ecbcf04c62e9275dc13702da030c75cc28b1c013ade027813702da3adc749863d0dfa187c32186e30cce04dc061816d016602c40278e0100be0a1414582930006))) (q (ReplayFast.packedGroup 6 0x61c0c2811b018e02ec0018e9d0bd2167c2d4847306c2024c5c28aa1060627d44f389fb171e159c2fe862502a22d625c7cc2508c62d6a550c5a90b3e11cc2f48bff169e300c5fe8b3708c637f434e8aa0970b16a42cf84730bd22f045a48bcb179e118c2fe8aa681270d842d48b650312167c0c28473030e046c06380bb018a000c74e8b6b16f219dc18181510c4a12640498bdc82a32cd40a88b3f1bfa307259acb411bfa3082312cc1b183217f4312409380063a7408d80bb018e2d940c48b6b030e19dc181818516f203941b080931d1a38bc1af8499184a159c59a821b174519de5ff8bfd166e126433b4b798e022c946fe8b5696d72f2c5978bc9093237f45e34b658236030c5c04b35809e00cc0e68ded0489265e5ad8c0301ca0c0c0ac48d3982a2e1c358840302ca0f92121ce9d177d046e08d8be68017159c00582428e032d6424c8b548c2b1bc430a469d8ace2fea331c39706ca2fda317c3dd07ad18b674e839d1791046e001811b0746088c5f946258b5212e42cf84730bd227ec4f6849908c62d52264c0031d3a3a341e5c15f1cfa2dda1e1c56707950c8e1cb8bc285cf0f6c5e34243848615d41e3400b851a0c0c004800b02b20f0c122411b82362f4a0a8c4630bfa27b208dc0b30162161c0a88e8d00063a74717816d009e024419d82e70236000c74e809102a23a342f785eb17ea18bc1918b5d16fa0d5418189cf1392159c264432383122fd419185fd17dd0c8e74680031d3a38bc048833b02da013c04c86370dc61a7408d8323030a2fd45df8e8d00063a74717816d0606057c11e8e308237000c74e8091067605447468e2f02da02cc052804f0bd2198c08d8b77171e3a8c0c2818916b630940728de3013218cc37f86470c5a056208dc04f1d1a000c0a880911d3a0cec33187010ac2046a264c0b3014a17a42fe84c903122e241ed8b8706ca1892264c0b3014a17a4264462f8c5e103c469411b9c5e05b42cf85a916fa2d8c7148185031202645a48bcb0c6a03942fe86f10c822f14231847302360c5c4f647019c5e05b40af897305ca1c045be8e29030a06245a48bcb01ca19844b2c46317891c060b68303142217f4380866d0dfe18cc04c862f11a710340c48c108e03096412146639d3a38bc0b682e785ce2e0c5b48c0317822ffc0c2802f169e026407286330dfe19b435b87010ace12641e5800b0cc51c060b6802f013218d437886af1c3e0b945fc86b988c619820a8c5eb0bde066400180b30162161c04883551d3a3a342f486b90e02293c51889cb149208f45e78b63178217f40a8814d063a2f2c0c98b4910f304dc703470186722f8235cc0031d3a02cc058858701220cec2f585ef03320d54746816d009e1c0419c86b916d201dc0b2827b10f11c067178deb149e272c524857b1d46300a35cc0b30672300c38084030812103435c47019d1a000c74e8e2f02da013c71b46e9826e3a4a358ce51182a101460d469b8c62026233bcdfd17f5199e19c830311a50cee75a82871781000e05980b10b0e000a0cbc1cf064900be2058bf88007000c0c8802f02af055c14982951759055e5dd8291180500be19d8003030a06440178e8d02da02c4052804f032e2eec5bb8b8f180630946f18069013218c437e861f02ae2f3c12881d3174a04f419041579d1a2ddc034816d009e378c04c86330dfe19b432380b3013e02942f48303039e08fc1298de702ae18b624c8c1b07b630541b28363872e302a0cbc33b000606440178e8d032e2edc5ff8b7306c62f2c1818e3306c62f2c0e78e8d16e601a40b680b3014a013c2f480990c661bfc33682450ace132660c83db18220d941cb8c0886c73a345b9806902da02cc05880a5009e17a4128802b03920f6c60c8409064a14f460841978676000c0c281910bde17a42f584c906aa065c333862d06c62dec5d68bb3175217f433b436386c617ac2f78191030a0d5405880a50bd207240e58ddd04a2383c2fe8b7d178e19de19c849914690d8e207816d009e01a404c86350de2199431886fd0ce617ac2f78191030a0d5410282e50d3617f433b836317121264135469b816202945e08bd5049a094c15746778bfa0d8c19c867704d50d8e034840f0bd228d41b1867789322f62333c5eb0bde000c0c8818506aa103c746816d16c22da45ae8b650bfa0ce43cb8362832f000c0c881850992103c746816d00d6065c5b08b6916ba2d9419c83628993103c19d8e8d016602942f484c902be2d843338e7d07b62db41b2839716d5199e746816d01620294027825104ce072459380671cc20c92264c40f0676000c0c2819102da02c405580a5009e01a404c86310c6a18dc37e86f10dc6187c33286cd032e18b42648b7b17062e245be8b790bfa126412883210996009c711813508b20b9409744c9881e0cec0b6804f00d202640cb862d0c6e1b8c36686310dfa189c00181910162029433385fd099212645e3824d04ce094c6fa8b3a8ccf01a405880a51782093413382531bea2cda264c16d09d61322324c5e917822f1c2fe849915a118b605980b1014a17a41ed802b06ca094430ccbc3072e2f120cbc40f067605b40278069013218d437886650c661bfc35b866d0c621bf43138003030a064405980a50bd2169c2cf819707ae0f6c2a483dd0c320d9420f8dfd0c5a199c3248b3902ca397a333c069175e) (q (ReplayFast.packedGroup 6 0xc8c2c0860f0c5e030c05d80c70cee0a9433180908c5f0c8c00c84c50b02183c5fa828f00ea3abc0bd8069009e17a404c86310dfa189c321809117aa2fe41ce8bfd0c5e19da316c2570c59190e262858100060a6421286bd17d9183e0bd80690606183c14c8b790c1e0a64321460f80b601d4001860f0172031405d80c7016e2cd420885fd17b62094063800300ea016c05c80b70822303c0628bdb0a6e088c60f48258b4e167c50682230a85183e3078643954e3abc146804f013218c437e8627182a2f7c1ce80750bd22cd4610862f84ae1044316c62f0c49183e5538003084a30541ce8c208b03006426283230c1e160403a85e9016a0f6c1b28e891d6d183e26280030c1e190c06180c50176031c33b862d0cc710947048b8a8c870c8c00c860f0cc62094757806902f62fd4147804f013218d437886650c86185c5d648258c2e2fe2331c0191d5e01a40bd83230c1e2fd4147804f013218d43788665098a000c21286630d7b0e745f346638cc6303a212c0750bd21092331c28f0006013c5da8bfd039e14f419a82e50419183e00c83230b030c0c5538bf4884b1044070860f07b50c8e26280191d5e05ec03480030b3e16a41918bf5084a3a745e28bc1054a0cd4198809116d60b9417883371c122d242398b7d01ca118c43c8661029a27a42be89ec884b0c8c26280750bd22efc21280b505420f6c3318bf8884b2efc00c8bf5098a2dac2128293175510962f4807504a200ac1ec83dd07b610442cf85a70a923abc0bd8069009e026431886fd0d7a209425e88bd084a2ed429e8c0e86470c8c05a858096f30314063862d966237f45ed4581803217a4262807507b60d945bc836386c63052191c4c50bd22dac2c08e9d178a18b41e9832296d701d400180b9018a02ec0638b6b04a2007405b841117b6099c59e458180320c540ab84c51d5e05ec034804f013218c437e86270b022de62fe8825918a053450a4625806201fa2c0c07500d217a45e7824d04a2094c01581d307b22e941ee8e0d006601fc5a044c5893213145c284990b022f1c00c81968b030064757806902f61314140804f09320a5c5ec80c50b01131600c8499183620945e3828f1d5e05ec034804f0c4a026406180c517122f6470484c517f5189600c8499183620945e3828f02f6000c02786350de21904332819717f60cd4172862517662de404846e59836169c2cf86e4904b006424c8c1b1d5e05ec0348825018a02ec5ec826716752e167458bfa8dcb15247338a0c8b03026431c86cf0dca306c150829717f62f642fe85810ade38da5bcc2f11c121c043748b88954f17f450a4825809e01cc14f8251176607241498e67064918960278dee832f131460d402f809e0b9a00ccbef005e2a9c15182a7053a0a0405a80a7093205ec00c80690bd218941eb8dfd07c61864598804f0b0614d4412819717612096027840b1c9e2092598c0c501762cc2412c04f0cca0e5c71d8bae8c4b0a8c153829d050202d40278bc717b22ecc0628197839e160c29a832509862852017caa7054e0a0405a80a7093205ec03485e9005e18941ed83651d2a065c6078397180d065e0bd8069009e031c200839d032e2ec2312c04f182e2ecc0638401039e0b9e74a8324823701cc128801d05cd00be24c85e9005e046c03a8419003e0f6a264c2570ccd0b9e2f78073049a094405b81d31049046e24c802f0d3a2f14264811a805f024c606401997de05340a78069009e0064173841f154e0a0414e82a9054619dc5e0802f17aa02ec01882571caa01ea307c01f016d0b9e00c85ed0bd20b9c03a841907ae0f6c1b283f900ee2a9c154860f0ced0b9e24c8be8803312642f483030c4a007400c801f015a02bc12882e696cb307403483fd16ca2f2c1458e2a96cb30741fe806900e6093470d82b917b92a9e24c8be9154310642c349658552161a312c499060618945e2869d1819209606a827e8d3b01cc1518251005617a420c83da8c4b0c0c24c814d029e01a4001804f0bd2102c08d84c9083e037c20a81b1178e2dac03a83d7017600c405b83dd00fa0a0472a44c98932000c2f685e9012601d420c83d707b60d941fc80d1073a02dc1518bc88237102c24c8069009e17a408d841f082a06c45e38b7d16d601d41eb80c300620f7472d83c98502161a0d8c41502a30a8c2c3411b893217b42f4809300ea10641eb83db00560d941fc8077073a2dac151825081270e7460b4003816202cc746811b0176031c0018b2716e237f42c384c88007046c06380bb016602c42f48b65030e062404983e502a2161c00181b117fe30646128303079106c60018151023602ec06380b301260f945b281870bd218944fa89fb036217f434e41b182a217a431280b10166161c5b2818516b606c422f89e68c4b000c05880b30236031c049858702a202ec1f28b650312061c0c285e90b3e16a41818b4f18062fec2b38e62800702c405980030b0e05445b28189030e061474e85e917822d245e58bcf0bfa06c44b28aa683632d940c481850b3e16a42364151823602ec06380b301260f945b28189030e06140018e9d0162167c2d48bf9178a2de41818587182a054460c85fd08da117c4f6415181262d940c480b10166000c08d80bb018e161c60a8e9d178a061c5fc8303030a2de42d5859f0ace04ec41281b11bae2722049cb650312) (ReplayFast.packedGroup 6 0x2b123dace0909960a6c3da8b358b0e2fd230dc61b17cd1ed6561841f00060a6c19a82e51c1217b42f585030f6a2fba561ce0917011ed6034804f0526002c2f484ed15922b0c2bc86188c37065c704861b02de2e0230dcba517ea2eac001819705360cd41728069009e0a4c29e86198c360262265c17b02de2e32106c28b1bdd065e0cb800b09963a7c1068bf88aef17a403985770f5908365fa8bad0bd2169c2cf820c89970ecc0cb8bfd175a002c2f485a70b3e10545fc854909962fd20cbc3b3032e0fec74f832187420abe2f486b1181e0f4c1d68c04832f065c1d982af02f201a402780031d3e055c04c83a10c621bf4329861f0bd213842738c0f1b062e1c09e81a9064205945ce827116710abe00585e90b4e167c209841b055e1abc5da820d8a92132a0cbc3b30016000c2f481971d3e08345db8bb5177617f407089fb0f6a1ee405b83031d4108360bc8069009e065c74f81570132055c00585e90b4e167c2a48b79041a132e29e8ace841b18cc37f866d001601a42f48b350606073c30c89f4832f0ecc5d28157170a05e4034804f013218dc37186cd0016169c2cf8549032e2edc5dd845d0995065e0bc8069009e026431a86f10cca02d4054800b0bd2065c29e89f315a20c0c18e85fd179638f4106419782f201a40278099001617a46128c21166a10440cb83030aca27d25d2c3b3082a0e846074b9f8dfe1ada1ebc07507ad10062008c10899717f42654b8580162de62f48c11182a27562fe8ad6919f2e9c1338b2c85d72cdc1338bc0803316ac2cf82f9026100260bc800b00d200241af81590606024a005c01905d6002c5c282a51c5a0242005c2eb16f217a400c800313aa1384005805d0532282c5c2833505e2361c07088cf028e198c38a814d0e210bae5cf8b8505d62e145bc83a10bd2006400189d509ca002c2d5859f14162e4c14d80e1066a378417e80b7024a01bc5c38b39027a05943884b9f93aa2fd44b28b8496f3107c00c800313aa2de45c28617172717a427085ed0bd638242834b858742002c5fc467b813219ec08b4b79801627541d0896517f12dae2f48bfd1b062e0a5a0c14902de39945c18b2b85e20cd2505c5e91b0638245fe49db8bd20f6e03a83da93af378405b49d597ce0064209839d17d9234e2b38a0e8c5f18bc50540778bda01dc1f083f513ae276c2bc89d4801700642f4800b0186031c1d08c0f1b062e1a438c2e9104b159c4af46af8826303a331c05b053202da321c5e916fe360c5ed435b8bd20a546c18b7d04ce2ca214acb3d04ce2f2201acbcf04ce2d02005c2950606002c01a83a100ea17a400c841707b60d94602823b0bde0d6c74f8bd707520f94607807704ae360c13d8b8702ca21c230cc56f047d0d6e2f48417182a100c6078d8311a6225a01ac5e90032000c005841709c201d41ed836507ae0f7414a828d02f201a402780990c621bf431383a1180a00d41ad8bb106c62f5c1d483e504ae01fa1b1c0750bd20f6c1b2801f07ae0a6421280b701a6071a1adc00b00ea17a400c841707b60d941ad8295051a01a40bc804f013218c437e83a1180a00d431986ff0c22189c0e7800d02960ecc72f400b8742303414a800b06060f04507400b852a0a340bc8069009e026431986ff0c8e19b435b83a106c6002c6064363874200641b18c15154e00641b18295051a01a40bc8bb1039e00bc60a43bd82f201a4331436388363052005c303051a05e4034800a8647106c55342af8826106c610429582f2006403485e9052a01d420b83d707b60f74015836506460ef434e8251049e0a5c1298363182a2f5c6028403006a0f946ca82ae86c710341b143bd80ea17a420b83db06ca1862191c5e90006105c272845900ea0f6c1b2835b003e00ac18a804f1cae0a7c34e825102ae0a5c04c86350de21abc1b183230c862ec2191c04f07220e5c29e8bae852b006441286b1052a3a7472b429596d60a540bc801916f20c8c1d0817900d22ec414a804f01320ef4056864380e618d437886650c621bf4339861f052a000c0278bd7055e094c12780270392074c1028b9d05ca0ba41908b53026a04aa157c295055d0ef6039824d04a618c437e8673052a0abc5eb432380e601a40278099052e098c133824d04a2094c0e48323181a18cc37f86110c621bf43138069009e2e7459c803307790c8e034804f013218cc37f86110c621bf43138b2b0066190c5d98b2d06be0c8a321c04f0c852cae31986ff0c2218c437e862700d2013c5cf8b2b06be00c4191c32300f52de614a806902f2013c04c86350de21abc5e38ba7178a000c02785e906be14f41c8839d08b22f2420984e496d7006441283a118292cd631a86f10cca18c437e861f179e01cc14f8bbb062a055c001804f1d7a0a5c0e5832104a2081409a801d004e0b94174812b16b5209620d8825154f0a9c2c348258cee21e445e882493d30ba470048bd917a30345e283fd0362303a45ec40507fe2f1c0d88c1690f30a1c1488ba8904b106c0bc8069009e026431a86f10cca0e845e2882505463b02412c04f17622f1403982a31c7d024e5e381b1012519de20d8e9e8cc7039417486608c8714f4192462f942a15e4507460f8a6e28222c0cbb7184a169c2cf8c110a92131629e8a0884cf0a5c133401980322fba1dec62500f60ef4191c14b0019006600c8003098a)))) (q (q (ReplayFast.packedGroup 6 0x240aa85e90b4e167c1358299084a0a7c5fa8bfb17f2159c1118c010a8614dc566429f8006002c00080c50176031c004815504d60a642128197017217a418189f50ef6198c209829f17ce3aca14fc00b001209ac2f485970b4e167c2f5821b044614b461385430bc227c44f9854d13f109ae0cb80030016000406280bb018e00240aa85e904d62cdc5fa8dfd08150a565d68bf50bd2169c2cf854917f214f4566426b8016065c18180090bd227ec4fa85a70b3e15244f9857917e9065e0058001018a031c00480c30bd2065c3218bd513aa2f7a0cbc0030016000406280bb018e00240aa80c30b4e167c01a835b032e016c74e8299179610945f986af04462f342a185370c91065e00080bb001200d400580090b4e167c37441558bd2169c2cf8bdb17fa308414a830317ce27d44fd8c1d0ace15e460b89f3082e0d8c2a440098002031400585ef0bd6065c20a8e9f17aa00240aa411b9c261ab2004c003032e105474f8001018e03140048bd50606002c2f480b9166201bc3bc80b7054e046a0cbc001018e2fb2000c19704d6185c135800107f62592135c00104d61af4190426b800209ac15383fb0b0d09ae1d08bf90016065c0d8c5ef0bd6046c0aac3510125046e2d5859f05f1038e0de8500812709ac0aa402f87f60542004cbdb177a0a8c08d4001832e000430b800105521af4001833516f20024141802f1d060b940348bb505e22a9c5ab8ba5172603940bb86b8805f2de4004828300060004154833505ca1af4034804f1bde19a43678639013205ec5c9858680132de435e800105523a14001833505ca0cc419b804f179201cc14f8df704a22ed412981c9050a36a2000c00b005e1eac01780090d7a024c034804f16f2065c0008e9d0676026431986ff0d6e18c437e8627001617a40718bfd17ea0f0c5fd80751bfa10443168b3681c700bc00583030bd227da017c2430001002635e809300d2013c5bc819700023a7419d80990c661bfc3368647054e00240178bfd082a162c2a08bf907463002017c2a70d7a002c03485e906061dec0ac8007047e094c12b82551d062cf45d08aa70092028c0434009854e3a745e484150b1615045e283a31799000635e809316f201a4027800902ae026431886330c6a1bf437f86f10c3e19cc323866d0cca0e840178bf900161af411d86af02ae024c03485e9060627d40ac8007047e095c1f280010e0a2eea000c6bd012601a4005830302b2000407185e90ef227ec001804f1bde38ec02f82e5036204d40958996805f0e845fc83a117620e8435e809300d2013c0048157013218c437e867316f2002c2f48e57005e305456b81b18bd215e415889f4805f01cc04c86310dfa19cc30c832505ca0724135824f04a60ab2004c6bd0126065c0348009174a06c475a874f005e1eb45d6402f80d2013c04c86330dfe19b432386bd174a2de400585e906061dec0ac8007047e094c12b8255005e0f223a7c6bd012601a40cb81b11d6a00245d287ad176906c635e809300122e940a88bc4812705e40b78b6b0c3500260048093032e3ad45bc800b00d2013c2f480990c661bfc323866d03622eb4181877b02b2001c11f825304ae09541e4c74f165906c631a86f10cca10540278e968127065c35e800b0bde17a42d5859f0bd62ff418182f906a209ac4e04009801601a402785e9141610540d883c9178205e404c8633072e1bfc5e186470d6e0f4c0048587012602841e283dd085d282e5bc86bd176a2f245fe829100e60a8c128824d02f207241298a0a96f3065c1d08bd696830c0c17489568f5717a43d58bf885630c641584a0b80d2013c04c86350de219940058deb040a0b9413549d593aa2f723d6c1cf005d1ba62a483fe8aef17f429e8ad088172fec2b38ad288032fd41ffc5e915ae2b4c2bc8ace855f2f545f38bde832f000c0cb82990aee0fec1ff84010b0e0aba200c3ff07f60a64202840b06c6109474f86b086c717a460e8c1706c613821ffc3fb0bd20ffc1fe840109c20d8c6064577832e0a6400186bd0aee05e45a08e091416186a2bbc6bd032e0a6474e805b001601a4001804f0bd20e842bb8e0906620cd419b82e505e22de42c38bf5170a0a3c04c86350de2190437480e1084a02dc03787ad0ace1cd45c4816516752e160018bc916fa2d24070813701ca02dc703806f02ca2cba5bcc069009e2f145d7828f013218d4378864116f11ba60278b8b0dd22d5a2bbc3a10d7a065c14c8e9d00b6002c00186af0b0e15dc5c28b9d17e515de5fe8bf501c210942bb80b6973b17a45ce4bf38bd22f3c5e08bc90bfa03843dc80b68d5f1abc5e28baf17f230445f3c5e9060617f44fd4baf982a2e9620a8c0e973b0c0c4fd877b0bfa02dc0708c209727106c20a8c1c8aef15dc5fd4b859d3a002c00185e91822138460a8363178a0c0c4fa856718192de65a986e9170d0f0e1af83c28f6b17a44fd89ef097e279a3d5c30313ed186e0bc817b17fd065e00181970c360fec3d58e9f05362fd42068c0f084a1ac23d5c3fb083e0ffc5c984008c37065c14d80031bc2002c2f4861b0f6a1eac5da80e1084a3a7c05b8bb317ea01cc3d68567174d1eae5f387b50c36065c14d80031bc2002c2f485a70b3e3a7c5fa85490a7a2fb43d580e1016d1ed630d81970006382400585ed0bd217ac20f8b930a061ed45bd8bb709da) (q (ReplayFast.packedGroup 6 0x5e40348009003201cc14b8251003a099c2f685ab0b4e167c2a48245060202e41b183f5006a2ecc5aa8c1b1cce0ba44d5856d12fd00d62f6826707ea01cc14b824d04a609442cf85a70a92390c0e4823b006a053c5d585ed07ea0ba45ab8b2516a60f8403b853d063a29a20a7c2670476053c14a88cf02aa2ed20a7c5e9029e266214ac53d181e2ce40aac3e1130215e44c2414f93560efc4bf403580d22d6c61080351d7a3054072833a817316ac2cf806902f2091418080090b4e152405c8bb316aa306c7338155183102e600c8073052e094400e826304ce0934129800900d205e40a7859f045a09142d58301011702e4045835c8173167c2d385490bd202e45dd8bb1176e2ee424c8537133102e62d4859f08e617a405c89991322304c5c78c14817312646128c130171053e3588e4300022c6c0a78363055d09162cf80090d62390c00c8073052e0944013801d049a094c13382630b5609141b1829507470be40a0812a86c703841adc413016d091600c8073052e091412842af8b3e169c2a480010bd22c345918b1909be15dc58f4009803201cc14b825104ce17b42d5859f0b52002c1fa82af083600245b98b6d16d22dbc5b08b71164e09141f08301168611cc174846312f5002600c82af083617b4133800b07ea01cc14b8251047617a42cf85a900122fec5fe82eb17fe2fe412283e109322d3c239846314ad0abe14b8586801301a4004800b003201cc14b825104ce08ec33b88bd048a0abc5d98b55181a305c59d8c1905220ba4072846301821982157c6770b3e16ac1808e4300d2099c0058073052e09440e4824d04a6098c15780e506b612641aec2b901250d6e60e8c1117462cfc19dc35f006e0f84060807f001a0c8630a862a855f17b41fa85e90e022d5c59283e113a2297c18e897c852b00040a78b1a848b009c00e85ab0b3e16a417c84690265053e0008b0d163a2c2c5818291006e0f8406081139caa01fa00cc5a70b3e006400483cb02f22fec5d68bc117ea159c2a48bf9052a14f40a78a088013044c5b486770011044e33b861a8117126438082e9176d00665f0859f0116169c2a48113079616ac00c8301060609145d98b551836399c174895c848b044c04583cb0b56167c00c8301048909ae442831b112109161818181048a167c2d385491756000e1748b5316b6000c26242458b3e169c2a4895f12ba159c5dd8c150a7608b4613418180022c3458288711645054e12282ae8227022c2d5859f00320c045e08bc7174e2d2417480c7979e169c2cf8bc50a92060405cc55f1355022e045826b16dd022e00c808b0b56167c18080c71c5e2f842d4859f0cee11cc74f800b060602e4089870102a62ecc6068c1905d2118c4aa41138bd2024c4ab89e7064206e441181131699054e2d4859f08e61c0424c8bb718220ba42308954817316a42cf847307f6390c2f685eb0a060c84380815301ca2ecc6068c19067602e2190c5e912ae1ed45db82e916b1054e1fd84990e022edc5c68b9301ca0ba40658959013218cc31a86ff0de2191c3208153033e0452157c5ab0b3e0c0400085e9161a2c1458b84df1681022e2d5859f06022f045e38ba716920ba45a485e90b3e16a433b8bc508e62f2c23184991321006600c808b07950a6615b80b6848b0c0c1228567142217f42c042458b3e169c2a48c15184a12641168244811700645df808b045a2fa42cf85a70a920a645d68bf51826390214cc30311a62fd2122c5e906062f9c4f98bbb0a76309a045c0010b4e167c5868b1716362c8c18185670a92131458c40199d3e0a7400085a70b3e0064583822d054d006620d82990002167c2d482450116006458f42458002167c2d480191635022e721841b07f60a645df80c71c5e167c2d4808b0dfe18cc04c8245003311a400c42a78a8e161200cc14300b20062122c4990836002c00085ed0bd217ac58b8b1d0606108c27e89ee8117126420d83fb0152037400585ed0bd61adc1228143054e2ff45fc835f078a0f741f08b370076022c15c84fd03890a9e20d866d0c8e12642f48303054e15bc4fa42458cda00045868b17039e0c0c2b282448533002c06382af16e22d7406582991d3d0abe74f800b177e031c20d8299055e0cec1908b8d01962e4a19dcc1701962e22190c3030bd617b4281859f0b52126423487b4855f2ff40658b82853f2f3c2d3859f178a15240c08648818f031c146828b1759031e0638bc08533390c20d83fb001638bc04c8299053e0abc5b383fb1c86026431a86f10cca106c0008321162e2eb45fc822d1c7614ec600432185ca024c5f482b189322fba157c3fb1c86026431a86f10cca02a414e82af12162d82157c3fb1c86026431a86f10cca106c2d5859f05f237bc5d68bb3176e126404942a7847e001c0e78159176612645db429f8bd617bc1a942998c6e1b8c36683fb178e2d8c5e28bc917962df424c84ed08ba131a0cbc2fd06b9000e0cb8b5a8003000c0008b6684d72d8c2b2815e832f159c5a44003800637ca0c0cbcf0a7a2e9a0aac5fd05d226ba063c291174d02e617486b88017105474f400982fa06045ac816316e50006001800101720314063800900162cc45ed806f0c2e0aa420a89d68017002400080c31585002600080c7018a030c0058009032e055432182af17b905560cb80030016000406280bb018e) (ReplayFast.packedGroup 6 0xbc0aac5450801054e14d8e0909960cc424c8bb7006a2cfc029800b017a2d920a7c067017e097c01b807a806b00d45e5411380e2063c1b140039d1a2d9c5f080031d3a17bc089814f06060304112821d04ee2fa40a983230b3e169c2a1862f17e9054e18185e917a62fbc24c88d704aa2e620a7c2430005044e00180c7844203060008b1480f301e45c580c1165101e606580bd1679000e0018b66801301042cd400397c22fa400480030b56167c03c8bf505f2031c2af8972818f272c527831d12e902e612f808b817e37aa03bc49907fd00d62b38c248033014c1034009801200645f4400980120a8c73640198bde000c00480730546093412881d304fe0064068801d016e106c01a402f8b4e167c153401980120a8c039824d04a6000c43c817900d200645d98bd91712014c19c80c9005e37aa00cc00300120a8c73685ef00e60a8c126825103a609fc0e4801d04a621e40bc8069000200bc00c841b016e033c05c8b10803317ac2f7835510f205e403485ed0bd2006405c80cf016e10542818e4301162ed45bd8077176d022e034817910f2022c31a86f10cca39fc10340b980022c34584866b00a60ce46f54019800217b42f485eb16222dfc5ee80cf093202dc20a850317b613b451689ef06322b22004c36117d2000c0048019036217a46c182b080f317bc2f583508033002420a800310f205e403480010bde17a42f5835500322c345d38ba916f6015c06d8303067203243b889c913820f0424c8099176e18c427086fd09ce194c0d581ad02ca04d4596804300c900662f585ef00060d54004841510f205e403485e900a601e427084e509ce006405c8303039e031c0d88b8100a6105419c80c913920f0417340c780062f4a05cc5e9082a138427385eb0bde0d5443c8bbd16fa0ce406481b1017227241df89bb07de2f141ca8bc2817305e4034814d035619643718637117a026200cc45900a605e403485ef04f602e418181cf17a600640638b2904ae02fc46c823f0782382a063c0c70606006419c80c90cce272412b8b51078200fc1de8b250282166a063c0011612132458140b982f201a42f48bbd165e2df40b280bf067206ac451889d0cb20f045254079800600d615881b0803317a44e088d70672095c59440099756000c00c887902f201a40298009006a02e403c8303039e031c1298bd3047e19c4367863917da0ff473c40c781ae394a05cc41b0bd2139422c88790bde17b413d83f500f20c0c05c8bdb167a095c46c88d7077e235205cc0b907322ce205cc3fd0606035c02b80c107c20ef446a825704b62d2c5ca8143007e019203ccbc907322f1201ac05310f205e401a80790606073c0638c1d07fa02e2063c5ed0b3e17ac2d4849908d213f43da40b981ae01a45ee80cd0172026203cc0c7179500d62f785ed0bd209ec1fa80350606044c03c8bdb183a095c24c88d682272cfc063c499036101e62f483e111aa274412b849917b900d62f485ab0b3e2cbc5e58bc909320f844e88a5f063a0be44be40098006006443c85ef0bda17a42f58355006a0024067805302f201a403c8303039e022c05cc6330dfe19b411f82531ca5022e0458bdb171630740648ea681170ff404c80cd01962dfa03cc5eb0bda140c2f48bbd16fa2f2c5e48077867212642768a2c806b17ac2f7800306aa17b42f483f5001217bc13d85ed0bd217ac2818077060600d424c889513a227bc4e088d700f2068c59440778bd617b42818bbd165e2df45e58bc907c20ce42768a18803321e40bc806900022c3458e8b0f1622014c06683fd0606073c04c86330dfe19b411f825304ae09545818b0b00de011400c80d1010d006618185ed0bd217ac00c80098836141c27040038b56167c2d48009014a02c404f80b302da000c5b48b6f16c201b4029829100ee0f2c5bb826304ce09342048b5f164e094c01b808b022602f431e8b5d097217f40c28301168611b4174809388be2652045c3dd07c210bc5b8407781663a7a01acb3f171a30740b283e1112500662f585ed0a0600042f484df163e2c7458484ed13dd000e5f0859f001202cc74f85a70a9216ac0018bb31836399c05c80b31d3e306c733859f0b4e15242f48193183217f43728ad1029a22fa001c00901663a7c0ab859f0b4e15243588e4300d205b405880a50b56024c18080190312031c001823b04c6099c126825104a6072401a807717622d1c5bd88cf17220d7c0728165006e02f4006832100f501de1748b53168a2c9429e80bd064900d60008077006a2ec45868537045a2ee201ac077006a08b460940778bd2022a01ac00116322c0c584853d02ca2222001c59f0b4e152401a8077045a000c5d88ba717720c0c2b3860e818f167c2d38549000217a45918bbb16b6305411682e9184e14ec045c95d1332053444440198b56167c0498301001202cc74f80b1014a054c1578019045a022c12640938b3e00242f785ab0bd606140c982f906a60ac404940b986022d5417489ac80070ba40018303169101de0638303104900d60008b0f0606060200cc29f179500265b38019047600d41758263173600dc5d68053001215fc5fa8bfb00d2055c039829704a207245fc835f0a7a01dc5a780e502ee003430886ff0c661ab404c8747018202f45b58bfe80ef167c0008b17003201cc14b8251004e00742d583a2806b))) (q (ReplayFast.packedGroup 6 0x5543b086d50e691bc601080110b7616e408646ef891e1bba36ac6d50f111bbe0aa87690e761b543c9860b0f811bb603a80710dd7110c15746e9890e1e82373c31d0f71137e2e282c905b6137c17746e58ebe121c3b146e38b8a0b2418b86888dbf17446e046a9861e1aa236ec5f906b11b5e25e877a8dab01bc36b86d50db731dc0b28cc48daf01c465586d5862e0c6c3c345f1824a102621d846e83bb17c42f581db83b607742d9439188120d7c29e83908da7039433d46cf831a056a366c0dd030e02da364c0dd031202da360ccc91a2a34840c3829b068e0caa35ec03f00c91aee2b98af28d73016423846b78c0e17ea35ace9b00f51ace03982a1016d1ac60c383328cf7014433d46af809a00b2356c5150bae16ca355c5d31b8115ee6db86a48987130c2bd85fe8b3706e4259859a8d530ae41ac469f83e2091234dc6090bf51a6625985fa8d1b12cc133468788860b8a087c0e902b504260878013021119de21e82668b37141c28083590b360d4a1c6c55b04850e161c28017071919d62d7829086130c6418446718bb20bea337c2c506360bba336c30d0bf519ae1be82908cd31a4c333cdb7063d19962ec812505f5198e2ec812508d91986289802c8cbf12f424e465d85420cc232cc5130a2200b2328c43d054d193e2db85fa8c931bdc19f464783f20912185c2c70615190e15c83508c8301a403381a302d118f621b849e8c7701b420484568c7301bc06880b68c6f12c41574635808e02221ebc3d707b60d940e3454d81be15322f1c18901be0d6a282c03b0111135e26b8443054d12860c580ef02b503d625080f489ff14142f984fe835301ec2f181a88c67110c25684cd054d18c6074818302b514be12a852e8c5f02c40de462d84e617ea1a6c29b0581026617480991c060812017c02f1a450d2e1a6834b0bf5189621d82668c3f1684121461b8596091230cc1930255185605d86118062017a307c0dd1b0a10b22f6c4b70bf5166e14d819506c5128e0ca859a8483073412084a303c9179e083810f01d609122f2c0e70265178e31486548bc3140c1c5459b855236722cbc2c70609164e050809f0661160601583888aff009c1014577855216222a6c4f7038515060c8853781ce04aa13ac04501a209d40434533841a380c1ae452d850614b2298c62300bd14be14181cd0a5b19d4120450386d20d9c2d944ed80be37fc1ae44df8d0219f2251c4a30cdd0bfe09685d905f10bde17b85a505fd02e603380b8864b014c19244cb850e3ac2203c4070e8d13262a58c5e898f019c31244c585163972255c3b31b45017e027805e840b014c102407f80ce01fa120c06b04810566034815880f7019c03d43c780da0f1a1c8c0550721082602982088417014c105411780a2045a08cc051023104560288114878b01b41e2407d80ce01f2040c067010112a637c86ea894f1be436d44a58df21a32251c6f10cbd115e37e869a884b1aac35444238d561a6220dc6ab0d0d102e355865088031b5436943ff8daa1b221f2c6d50d810f8636a86b487b31b5432743d58dce1b7a1e5c6e70db90f2637386b287871b9c36b43c18dc61962006c6ff00190ef637f865c87771bbc2c943a38dda164a006c61100190836029820c86bb03940288e1886af17442f1424b80e6092a124c07304910d562da85e6869f16d46cb433b809236ca134c07304d10c8e2da8d988643037c6c7408f80de023a180c5b70a590bae03a83d485cf01d41ec421980b60862128c07304a10936039824c849f01cc12742e38bd21292158c5e9094d0abe2f484a8854f17a4251412b80b204aa098c059026104ce02c813280cb015c032408980de0222043c06f010d0236037808c825f0164097412d80b204b214fc5b70a650a562db852e852316dc29842678b72115a122c5bb05c5090e2da85e0847f16d42f240f580e203d20adc07102b505860388160840f17a4255400b8776002a0d8c05b1ae900060008b1a83570004588419780022c220c0c0011605058e0008b0682bf000458b415780022c820aac18500b204fc7024153862209da04cc17900a60ba4749407989c2138c22184a880ef037c217403586ae17d41a7402f99e20ba4649400b800616ac2cf800b02c6065a005cb670006002c14d8335018202cc2d3859f005e08b42c38154805f000c14d8335032a0ac2005c003053616ac2cf82fd03220cc400582b91bed002e06080030b3e169c01a800b02be00bc33b854917ea0ffc507814d118100be0af829b0b4e167c113822d005e15145fa8077176e2f2c59f8ba318460a2c12d85391cb900d606c859f0b560bf4729800303223872005c0030b3e16ac17e81911bc2382414d85ed0bd2169c00586770a922fd41e58567174e2df45978bc502ca14f439b88b106c60efc1fa88aa801717b40018e090536167c2d582fd03220cc42f5803516ba2dcc5b183cb164e002c1fa8b710a0613b41f089d3047a0ae447040358006382414d859f0b560bf40c8833100f202a401a8b7d0ace2cd201ac5e9006a126439a877b02ca2cbc11e82b90e8900d60548587006901e60018e090996030406c859f0b560bf40c88de1053601b405b83fb02a62dec5c68b7d1652014c14584990ace2fd4005807917162e1c04c83e106be18ec1e2869f0d75054e00180c10536167c2d582fd03220b942d38153045a) (q (ReplayFast.packedGroup 6 0xe843ad40318062017a067c0cf0a091c6601e80e70282041a368c43d05c51b060c7810e8d6b145c016424b83b2092a02fc0bb0d6a017a344c3110d1116160c8833283a3074410c45838b0602d42c246b9808e021a33dc04100c914c629e875089e30e4c63244ed82e2032433d44638b6e1cb2216c06700da31d2137c26f07520ebc6b6426f9ab60ed46af423d85260a2c68840af8a62195a04ec25f00fd02660e58204803f08f46bb400f815e027400f800f01321c7c13783ed070e12cc216426f80ae05fc62083ad1a5905fe1d08395187d026638f80af013a10c4137809909e212e435c80ad0156016c02c8057074234546488cef018a05fc09d845f050a38044f4871905ca34840a381b9065509be27884b90d72015c1378c4087570e7c1d58c5684df11743d2409989e21b4438f85f70bea1e7415584b9015e02b4055809d00b6016423184310a0206641a58d8b037a09941378273026a18c41d08c9119de336c6828c79195a00cc0e5828b017613b404c82e50d81118e2fa84b90d7202bc056809d00b2015c00d800f188230a423184310a02362c3998311021a1cac31887770f46053461646d18f3a13c425c86b9015e027402c80570e3e1c8c6208c29162610c46c281470da230ba391c71f0f3a12e435c80af013a016402b8431074232445f2845f02761c646c281468e3f1c7c27ac3a10e450ede1d683b71abd13c627a83a109e11c9600d800f06220412278c4f509e21c8e1d98d368e430a2c72544f189e234e427b805900ae051c3aa87208be317642f844f589ea1c7e02b871798820e6462244f589e21dbc02d805900ae13d427b8c41187230a461781470ec60e7c36886df0e4a1c8c2df874909121bcc38b815d0f5617fc29e871e8f73318c1ca8c5c8f6b17143d3ce751b8d1e8612d8c3a8edf1ae43b787a48f3b02bc02d8057003e276c3b5c00b000113c627887bc8ed319fc6e3475b87660edc6b646d18272118438c44f189ce1e843b4805900ae123c24884f10e4606640a344f1891e1214248847b0e461e743d381010ee21d6c2ec876b09e21b446e347b38a1e0c023d6c5ad0b4211ba3d5c5d50ee11e8602b879b87320ecc620462d87e218b23c9c3191ba11b4e0bb86d28ef731041ce83a91a591de62e986fc8ee30164204476f80b2015c615846118c11da602b8769188e1da41d08d388ed302bc055805909c613842e8844308dd1d8e3b1805900ae1d9609c8c288ec7015c6174761826e33323afcd390a7a35223aec4250e1d1b466db86d08eab016402b8c91188204dc664468983fa19d633a8244864b0a14192417982ee05e434447518526006201dc03b019e01923a7c2a516551d3605180a10b15056624c81588e8f11141b585b289af027404d8365009600b209fc13f02590f3e25883cf09ad1d162b689828e8729ac2ba89068e8315b4533473d81be140239dc56d14a51b0e34b83ff093505a636181688e6f10ec39ac5d90b651cb63058da48e5710f427b863105c51ca62ec84688e1b0c6c19f47059a66312c1cb8d3c8e03173c37ec60904851bde37b86fe8df301bc03981fd04f91bde037807305721bb60f882788dcb342463f82571a311b6e054809b00ea01bc37c43e583720d621d1c3e507451b560fa82788b0f1754237455f98d231b41748c7087bf01d403884af07bd10062dc85fa87bf10f4157425d80de01cc13e4207840e029c052825d0abe0cd401080a50266371439e806f00e232ac0aa86da840f157c12e87810042029409980a706561b542c387950e7a0b24052809b00ea01c43768423060e05343d984430c6618dc372820703861f0c3cd870d0972068c20084f107be3342376c0710e1e1b943d986e9829a32aa349c3110d251b9603a80710886081c3f184b90d41161e05480a7014a026c36f85f30c0e1bb427081c30b0e1b9439d814d0f611b9603a807300e2329c65c8cbb193e32f427585670f751b5601080a50266026c3b686df0be6181c37681c30dfa1d822afc78104f609743c086d50c12157a36ac0a5004204cc12e86df0fbd157e3b6831d0fc509ee37b876f06321d7212ec0730f0209ec05480a700ea01c42c3825d0daa1b942af856119511b960388cb68dab1d9418e87da84bb029401081330f02097413d873b029a1b543dc831d0ec11b5603a8633095e1b9418e86e90f8d09ee13d825d014a029c19a86d48dff1f642b7874c8dab17e42f9815506a51a2e3e6856b0fb109ee12e87810d1609ec3ae469383e209f213dc5f900de01cc37f874304f609f415581e1067a1a8c33f8e9103e21d42345c25d0bf21e04088806f00e60b242e286930e620bbc34584a50d221a946bb833d0556096413d87288d270294053832b0f020084099809b00ea01bc34986d50c66070c36d807119551a4e2e282c902221a4a37ec0710e5a1d743b1814d0346327a37bc3170df91bbe6de87088dcf089c1ac4693829a0c1c6de86928cdb16ec336425d814a029c19a8021014a04cc376878102221bbc12e87610daa0c343aa86e709bd09763c0825d0dee1cb237fc56f0ec9097637787810222097437bc14d0ded1bf618e87988def0294010812b02821bda37cc43107e91bde0388c2d0de30e84656425d84ba1cc4186872b09be0c743a0425d80de01cc18b84df1a0631dc395831104ba1ca2377c6ef00ea000c37885fa8dab) (ReplayFast.packedGroup 6 0x203618c880c931b0654198461d8c3a2632590c51303da0c0258ac04b02152ade58a8a5094c7176453144c989922ada50ec489143906ae2668686812b06ac04a81808b1f163c3014b1980ea2c6258fc319060d2c7620984e2852f0a5c12642b180f20ac20c5c18b02592c6e026852a812b37dc04a82571cb12a960a3812503220cd21dfcaa5077e2aea58cc36500592c5e150825093b7276c001498785fa0be40c8812c8c3b123c4c342d98c3a0b62214c09f08512ad62648ab494332864157466f8b9619ba58aca17062e26e2588c47114212c2618c833e8e6b0b2c39a42ff85fe0bda276c0e509d92a2e2eb80ab0b65295e5848a5693f7123c4fd48fd85fa03ce07985b28957176425540ad859a0b3c01640ab85a22a2a02dc05b015a02aa479c8fd090a23ca587c193028d2a2e169802c94af273418e8976949734942778cc4945b295c5168491151528ee2ec844705a616ca4d1cb0f0912292a4aac319063625524c6c9a3131924c64988a25090a28ea498c48912612c3e54e848515d52c1e4698b070c01214e18c830490570c5c41548499092214c260884a94bf121452f4b0d90b212ec4284b0b951211dc55649bd937a0c744b34b0986362c1e18c896281d703ac07685b2960b0b4c17c4b038312138a57dc187066102ae02c80ab06620bda55bc5c1156d2b760fa827c94f329e4245847710a129e653d8481108d213623f89349087213442143d794f2122c56e43cd9b360f5c1e68d9e907f122424a883e91db122423f88ec94eb122423f8a74943b11fc50e484d891611dc426484394ea12044214a7994f212044224add88ee213a569c46f0c3211a22e1c5c3157d26de2df85c5136d2b4630386aa956b171c55a4acd99b2338c2b38cdc959308dc35e823094b7153c57b43bf877e296a561c60b0cd92aa625c8750954f2a7c122442981461392213c429084e02da35ac5d50b66145e28a86b48423145c1084a9f83d207dc0164a8d8a2a151a536c5d91ba9111622286ac920f03341448e36915722ac574457d8afa38da480c9070ade15ac4804a6b897a12fc5514a698ea21c0c46b4849897a12fc424457b8af60b6a533c0a309c5298e22285b294c311dc245884a94bf11ec248883e85d7105c17542118422151a465c5d70a8d232646488ca870f0054015838688cb11942d94a57891628b2529ca970ade23c2525c48f1519268e24289a294430b142e282ec927f05542354931891e2882496c92d127e1214498492d891e122449649878912261a516c85f090a211250cc41709c5284650c8485091e284250cca2d09122862516ca7308fe2a2a50cc477155d284623d8a78941716fc2e285c1135d282628981eb052127ee24a847f109513a62748d5709de3352274c4eb09d2334a0efc51303bd25ee4bd83f691cf0d9417547438e8615b42b788e693f3014471349f59b96126a4f9cad30ade23e2484cafd0ade2432472c8e5121127be2b788d08a8b175c10b850f0aae15124f4c55904851c062ac8700869f15641a74677895e19da4f3c36505cd22c621d88b093af154c577490795de15cc48349d59aca35ac1cb8c6492cb12f44b249d3833a265a4e8c065047127262608aa89383129c29f49bb895e10f413383651357012c1c449998a2607ac18045ff8af2171c2ff48858346265a286c50d0af22212330c29f06020e0433049278bae0bf247fc5d7133123962b6856f11d123262b7856d1191238e47188ff0ae615c447248ff91fe15d45304909921215d453648e38ada15ac2b788e29197232c2ba892685570aac13b4999842e151a4cbc31b1179264611c80cf04fd26166e58450930307d413b497f8ad62b724bec4b707c61044133843f087a0f6a394c72908e121e6187887892f70f6c20883f892e716343014965897e2a7a34dc30f0d35257e074810492af18c4280486590ca2bf2485c18d066123862b58af291af0b1416e46b78b6a1ada46ac4450059234e2e5831b0c010dae1b583da919f175423445979b92165a460c31f1b9a1d2245fc0df086122f630e8dc68f8f0ae43e348b18ba211a2455c57915c1228e2bc8a94913b15e44a244ab888e16ca02fc05f095522562ca85fa91270c6430048918bca051a34dc5b50d3522261858dc91d2122161c7853e8ad314342bc856890f30ae413f48718aae0c02432c56b15e120961c0882383fe0a423f1c183016d1f6e6db8dc68fb307d414847cd83ea0c023e3c1f504fd1f0e432856b10d51f060d181668f7b11ec53a47bb8f3a29223d5c56b15611e96050809f04a2009c0ad47a381d204323cec56b14811dde15d827e8edf15ac56d47638ad62a3a39bc9450af225321dbc9410ad625220d4c0bd035109be20f826e813b00dc04e417b87420eda0acc17b02b11cae259872a8d9b16e439b429b85361b32265c0c90995101e02a8406827f061409f474f83221d3a3a8c31b0d41153606a8088898f06242a640bb8176131a34ec06900da2dbc5b6806b16c63a745b0869d16ee169c2cf875084d30a8413446f986221be23adc6070dbd03d60c780f4808b0114101475580d201ac18547518a7a15243e847298e520552399c5b105f91c8e06a808c8e3f012408645cd9a82352c2b38d088a0b1414577857114d514162b6856b14c513262e685c30b922bea137c39d04dd017e02f84c88957017c2558c6680bf))))) (q (q (q (ReplayFast.packedGroup 6 0x36c5a247b3931e279418b8a268f4327b44ca831714551e561ce839318b91e0e00a802b07151a2e0d18dd285831a2c37f82c10a9615443d987d28d2707e4438407380de01cc349476d896e0df459a425b84b61d4236ac3df0042004408342b18bd202a4052807500e20ac2321c06f00e617d413e41d7851a075a31bc5a50b5e150a2bdccc5026e323a203c2c70af50d762e9823e8657029c05283308583101c195854b05821de43ef42c18d160cac2a587df014e026c0378073078e17d456e82c086571a2c2a5832b0a1e1f3437f432b8d1601bc039854b0dfe1f1c3e681f50b4209f42fa8243014e0294195802304321db43ca87830faa0c5c1ae44078d161bfc03780730da9056618786428237101c08d815885ab00ac01482d4810300a4224863701020a9a3b5c38310451d9613e80d381a602223aec51303da19aa39ec31103e209da386c31916a22c22378c2230a9102ee74d80ba8d83035c35e46798a921572331c1870ce1006614280188cab0fbc31a4653836613542804649832a140231dc5c50c91188e24688668c2321245868860855733d464c82e91a5108ee18b8d77067a08ec155458181d600b22afc6370a771b0415344ab802a1602251c0d7037d119e25b837d04cd1006255802c878f174c12143c5824a11ba1e0c43b0cc50e46259835f8096099a05fc25f017e36aa1aecd210a7633aa1adc5d504222a3401642f3948e271c18e897085470a8c128425b8eba1c32126c73d09f9053e186835880b30f0433c4005817a001402c814f047b04f43b24205804e04120d7c0e5022d053e11e87f1033202f402c8005028d0166259860b0332141c11e80bd000a0cdc27382f3035e195c32a8e490c4618a402c807b87c6081202cc4b30c1614040c9845300b2043c15740598c1612cc283850101ce012c03d8353061a041401a819300b2104c2728125040e0adc1b1407b8c1612cc283835b0a02064c073805908a6012c2dc835d061a0c3c1a18105049a096c37f835f064e0aa415285e5001a116401681d50c2201ec1c88c3480f700dc0a787a100f50e466188c37072230ca1afc60b0a02064c02c8507082602dc552842886bb182c259840086b717a42f783d300061d3c3b5835885e7182c09a80c101ce012c3368104852f12cc2804281892e35ea11ec4b30c1602f4002816503321404360823d1859096e0ed8248849b06541798467112108f60b286f0815f02bc0d641639d1a058a104c09f016610ba102c41111cd07263058b46805f004c017411985920c1a08ac8cd063e236a040c18f02b500160cc860b0966001406d850680fb01ac0348c6e805f00a41c4400d805600a416a8502800b066430584b30a021b04259860b0332228409a80050a0e05040068c6b0966182c0cc88a1026a0cdc273802f02de06b432a86290a0e14040b2807f07ba0df40408573117500be0cc860b096622840a08135000a3222006c3ef019d001e0b2803700f90016259860b0332141c0b885010826015c19b84e7035a195c32a86530dc23764006835d0232045422c8005000e072401a822105720adc217811307c60814104802f0a6a3622017c20500a209340178461047908162308ca2805f081422b802f194507262298195021e0654209807f07c60abc272407f882610ba006c4b30c16228428380f908a614042098057001a0d6401a830f032a1bfc360835b09460a0403f814b87c610ba03fc051055e139422c811701ca32bc31d8cb6805f10142068cbe801b2e7c08880510826010402b822105720adc1138113085e39bc1ee837707c61bfc1ad80b7005a00bc0e4806d0abe22d41af8405078a0f1c14b83610c522b3401b800d00fe01f40a5825b194922d667782e91a41157e088855f01ca2d542308c789143002428347ef916a1fbc0d288a09137181c2834555832636020c5c50f0aaa0c02077c0ef031520be01e8dac821700f408547eb905e06940d187ea905f20bc0cf889a917322e451e8839033e22a245ccb65117206744304b65834a068c3fa48718a1e21c22b1c03b045d14762b1851c825f039c0974b63824a051a5b0c5d1047d187e0fc8b61048a17d430f830096c316bc1804b5f81ee00b2236c5b10b4a11b25aecd551a36321412482571a1d1c2e194803487970f2c3854b5b861a186a5acc1f90c3527064e087088ddf013458c46a18c0e090a29cc53d0a7234ea2f1c5cb0dde1a820c1c5e308d1006e0c1815b003618e25abc35508610d6e06d8057032a0d6a5aac177022d2d465a886a28da312bc368451d8a3a09023b4c7690e0d1c0e381831e96a71d745844761992e1d846234b518d222d3e1638306969b12dc1334b4b987214f46204b4983b609423e3c30f0f8d027605f809c835712b40d5413f81ce04fa0ebc05103ad05e60b781788b37182c2cd420b8a7a0e44723820a8da701a43694b478966141a3d9c1f50f652d1601e80648d3f0c4434f4b43862217ea5a0c063016d2cfe6e98b3d9b720c7a324c6490bbd15ee2bd8b08967712242478a8696732bf42b68a6e856b09fc13e82b504a12cde25e86a0966b01bc03a83f6966301c403a82ae965f049c2374b2d824e0bf2255c0ab09552cae09286630b6219c2594c37d0a5523fe28788fe964f16bc2d082fa964b0bf417d821306612ad62df8ab491db15bc4764451886e1142591c4b90a01) (q (ReplayFast.packedGroup 6 0xc742498a25031e287a249c5cb063a0a3448f87690c050b7624d86670d8d0a3621b814d09361b1c3658db70816108c743849306162d3c4bb82c702d60a342df82dd095200dc28e468792f222a44e78925146a289c21b814d09361f6c363465d8d860462302c30f1395063e0a6818e8abf05342af45e392b20a9439942ad814e02ac302426b860a09aa0d6c1e703e600b202cc0c9055a01640d64305860a178c45446459b6a2182302c5d91c2e219a2f1c31d110d14ee6c1853a8b1f10ec346455f82ce19343258db71b7e27d2126c5d90811038e12680e28a7710ec235453383322c8a249c91b1d0e24421e7c58f163d0f1632e8278860f0c5c08c430586320c5c4474111833a101a00ec1110bb2110c1e28b71099a00742fa86df12b9096e2ad87cc82230c4418783050222272c2fc853313fe285444b88851239044600e830f0bf2096c1828a4f063a14cc164844312621744234846f097204442f1425b8bf20c1412d868709720f3c266830715d10f3e3818750860f17e4182831704b61a1c25c8307071b1da43a84307918a068c45e425b86220c1418385f90926253412d887e860f17e4299893c860b0c4448a801d079e14ec2fa830512a6121c1c68962860b00741e7853b0bea0c144c78487071a26e2182c30f12ea14ec22185f906320b1c16d84070cfa068c0ae868f060e0c140a482e30972222c2b086048a7717e44d08533899a1a1a1e7c311061e17e41e784d991c22bfa1e7c7bb079e124e25c8686879f0f3c383867f076e371c1754097812e19121e7c75105d7269c2b589b0803b17d41ab801c855715ac434401d96ee0072123c56b10c5007629d84430bf200742af41d984a209e200ec53b003a0bac1e785f908860c4418785f504ce255c5b6868712fa0dfc1f487250382009c07380e909b21f54123823d00ca02841288279043a08ac0ec4247865a07044068cc5149632ac63b81650fd9076619681c1076e07641238907149a2c0446189d310d9091e12389b513ae124c3b742479026123c40c41d999320aac65a8d0919ea333c09c8532803b0f3c2fc808108862cc42fa8b7304ce255c343801d03ce0fa426c87d504f207641238b41045d2de61118e9d04f12dde1888b768a770bac2fc89bb088614ea5bbc4430bb217c423780e716d90bae22185f90cee0dec1be82ea8f4b1e9413c47d585660aec3ea4b7388862cc41e8c00f07a10bae29d82eb0d0d0e362e8838c90731c0c3c9482b905620e25b8c5f90d0f110c34384a108d5255e0d584cd12ad2a3618c8b4e8b3b16942ce85ab0b622d22483c9d70ad6123c56d48bb8aa622ea3d5c119060a06bc701872082b7056c15747958f562ae21e8c0f901fe00b21e0c4b307810e6e1cd879481030f440404007817a001a28ac5d50a2902567088094905f050441748fd8baa2a320a8c41902a113262ee84c88ca312bc328407d80ce01f21c8c43b0721187e2ad861e8cab167c2d385470b05035606a865488070b4c47e42b5861e0ad2149c403120d082e149820a8e6b16ec39a44c98b7e13221ebc83f07ad07460e8823696df034431a4b6d820a04240258676835f05dc0d746bf80a205f435f4349808e0d941f48388829710440a5434386860d242fd47338b461cca3bdc77b07420e641ca8c588ef71dec69b4b438c122d0a12dc1a304b52dae2ad823e96d307d45b3c66b0b5a119a539c21705ed29862db8d7c927f12cc27e43c1878210ec49f429583d60a524c0c30f0572260252fcad9029a231a2bdcaf70af22bf217fc57b187904ae17f812a90a303f45af484194f61234428483f88fe20fa394ca5f14c221042408a728c6710f4266863300f61ca427f493f927e14025b2c46f01ce2b4a3bcc55b0ef12d561178b51854a08625a1c30d161b09142d28dc0836f06dc3624add8cfe0c7a362c2bf06b116464f2851908660054082418f9ba2058638386910d8a16420adc15b02c2063c153462f814218ba330c02700560e1c330838a811b03440464acd841e29b246ac0ed11a903ce07982f68dd7134c238453b8a761baa55bc65903fa0a422a6c0430a992a9606880430111296e2ea82171baa0494523c5b108dd25a64aa89689487290c2a9855115d9290e52d8af0852b196414a4a2d80922d6a515c2cb0cc9194e2fa85f90ca5145628a8542941b0b2c53643039a5234241818cb4940f16fc56b49ed862207c430d49e7861a0b2c5ad8e9906a1279601480170209271e25e8aac897712ec55f49c3958a29ac56b49598b4616c417d423d847a25624d7c43b08cd26a62dd8b42932b3a2c19844e3832a138a4b8c5af0b420be24b7c1f510e1206e1f489e6901b203440d831b063a20720e7c42f096a10c2066c1cf019903ce110803481e303c407946af80ae036405b445782e60a1c22b45038a061aba4b6c1930259095612a84c48cd319a45a7495d945a122424a848f1081256e1228049020d0bce1798a0d062e26ba41cc9a914860c5c503482b905625bc18e89c490570c6c18c895a8a5b0bcc18d831912b90336066852c90372034415883883a3074411c480d901a206a4accc2f0276322a474ca57156d22d64b6831d138522862b888e890cf02ac338452f819214ba0ebc06b03ad2186025810c90930d941c54823836613fa407c1b30a012036406880e8fe30c6418d89588fab138415880b68fa7) (ReplayFast.packedGroup 6 0x166e007859a8b1b003c31c4113801e044a1b1c00f06c508060078200816f003c05b402d801e00b22c0c00f1af115ee0078aa68acb070c4484295801e0a522afc37716991476073812c81e303c409644fd861a182c0dc835289db07f413f44df896a2b0a254c4b30cd9108e2118c9c873706646ac426f84de0e6c63144a5865a348224dc5d116d5117674e8276889b01c43f1428f803a09fa144c2891a3a0a3c680428985060a24688444b80d227e2224cccd18fa059465944018bb211bc3d685a90b62298c200442388be11846a9440f8896112401641d78bfa22e20bec17d03ad0ffe283818909f90f1e229844c871b1c7c4308290860b156c1e342ef87e218d2088c86d142629344a5811116010bb604f80b3086109ae135830511310b264e48ade858716e42f6425791e61224478405780ae00f42c041db9a26321c12b8d1e833315ec580417988ba117c64d416787ea1ae41f9405b80b629942ba890280b715cc450401d8a3a0464461805b0232007428e82ed0592059c5008ac7029a0c7c33e86850d1e0f640bc4167890a0bb40d18119003a14740cc8a8113c6053408c851d05da278c0b382c883330b0c1768119003a147416481a30332076a161c51d02320b0c24888288587147408c82ed059217c416142ed80b60c3c51c8119061e29342fa830f090a0d5c51142c98bea1b7c188811912950b0e4b18885142d076e2038ad883332cf4345418f9b8e37241834179951a1f0457541678e1a2a7208cc48f00b60c3c51c811902ce0c7c33e868f00b6007445b8179029a2b120bcca8d15d1059e02d848f13fd0466188805b022f123c49e40978e762a5a02dc16703b6063c18b82c90bea17e402d875b003a11641888097022e0b6c33e867f02ba1a0434786a31aee04643aa8a5f0b96101c58387510cde3884207828f027213b208bc94f127222040a68e870d2e108c1ec870f058614cc3a8409782ce076c0c7801d0bea17e422c831104a6025c08b85c5062e18ec2ef81990dea1bcc280869102ba12e408c87931106053449d411784a611640ed8167031e025c2a885c5062e0b242fa85f9062212542a9811702f21e4c25c850103322c2437186a30d4a1a4425287ab05d905e64a1896f128d045e16487070e121a4425282ed0f560bba04bc5c5062e0b2426f82db0cfa19fc340868f0d46288408c833f067a0a140bc80e50272032404b8116831f17d42fc805b031e12e4280815508e1063e0ed818f02cd0c2e4cb8dc7033219f4280815d1551063e1888a15071a24720b3c1db0622016c00e875b12c217d42fc816706320c2c25c818f107222344ce814d07fe2a320c7c91310f6063c48b430b8bea17e428081990632101c489887b122e05346e985bf0c9605743478601061215844a44167933e223c48c814d063e19f43428dbf0d1e0f6418581670332140425c849d0aca26ca1ffc69708460ffc387897309350a361988b2a80b70c3c02d8653024a176414643c5861e39ac1e243cf8ada24a2161c9391ba6220202dc05b03b60074188830f0bf217d428e858b079e0b0c25c84a90fea22bc24688c68953157c42c88470952202a2afc19d0abe123456c8b3f129d157e499855f15050f3e02d81db06220c3c00e851d0b1617e42fa83cf09720b0e28080e302520b0a1e7c3190c0a0f3c2fb848d0b1a21f21e7c939110220240ce83ce8c0b20e430288450fe6215c0a684370d862a32302c839080e067446145f78fce063c402458d863206741e7893916a637421e7c319029a374c325815d0d1e0f3a2c5c391020a039c126451d8bea1b7a21ac109072204121e0ca0f05bb15b44ec405b8f0217e42fa805b09aa04a428082c388da198a02dc2c30bb20c44187805b05ba0e444f281050156039c59242dd85860c4408442c38bb20c3c3298125051b291c3328a6d054a0cc20edc5ef061e0a3416e81db058617d42fb85f9062200741ab839107820b6c33e841b0d1e1bec21a851d0b16229a28ec2db08361bec34283d90cfa36fc3a488a9146a374c0a681990a0212e424d858d1b9d10d64e7874913990b0e16182c5058e1b344a843c1861e17d414683570782273421a855313890f06187801d051a17d42f785f706220d5c16e81db07220c7c33e868f078214742c5ca3314a205345a78a57147617c4082451d851a17d4187801d06ae0b740ed83c1063e19f43478435092a154c2a88833145e28fc52d814d10562d3a21ac54b03b61f321e0c54b061e229c2a987cd113d0da65038dce83b710d414685a10ee2163c1b485f50bde17dc2fc830f062200741c8843b0a3a162c28c859103b6075432983c1081236bc28380d504f20acc1b1458b8b421dc432c80e70f5914761b480710046029c05482c10e621dd43c487990f1a1e3c28c858b029a15e42918cc0886b0c3c28787ba85bb0c441878920851b0c3c511875b061e0c4400e828d146217e42fa85010332197424489cd167e248a146c01d06220c3c25c828d05ba20c42458a1e85bb0b74416875b092a289216ec2dd09161fa216ec2dd0916207216ec43705b90a36187801d14620a3409285d90a3a10d4237451d8c0a0c4418784b90a39197624488a68a3b229416ec921029a0b72146c01d09720c4418786870eb60a32254c14d086e0b72249c14d086e1972146c311061e094c30288a5092625ac14689668927))) (q (ReplayFast.packedGroup 6 0x1bec34884250202121c4fe833d11f5121e2438a52867b0c5c6bb8259067915f62e2801f09b20c4416e81190bbe1bec21286f50d22283c0f8823a89b3007c08c87b512910b76524801f8afa18cc33184d905ba26bc24485c50232177c37a8691003d198e16e857d048e007426c8655023218cc26c85c50bbe1bcc0ae87b512de1cda26cc5c50c6604642ef86f302ba1bd4348856b09b228146bb856111a518ce40982470afa0b74319801d0f3a195637c80fd01ee198c1bc87c8879f10ec5a642dd8e8615f42e28119003a1f042ef86f50df61a442128505079e07f411d82dc8afb171412381190caa177c37a86fb0d2210943b8857d020223b4080831103fa08ec401c9e108f227aa2bec2470ee204042b5857c8ee3091c3b88819079e1c94497847912690f3e40c83ce900311fc2a847ff88fe29da3b8c819076d1956319865514391bbe3b6875d0dde119a392c76d06fa119c50486ee8cab0404123463382321ed44904247848e12544344247848e1dc412384950caa18cc4d7856d102118ce12386328cab091c24a8724848f091c24a8654848f171408c87ff0622125412381fd1002177c37a86fb0d22109411d88269003125441b4247892a091a3ffc119092a1ffc3da848910011ffe40c856d0ffe11fc40189af100d20662e281190f4d201e2b58806902b067c46e47378e6e234c4a648138ade237a0d0c5a50341202e3e9839718911dd60d8822e8ac709dc13f81b10ac51dbe335876d0edd1c962b58814830702d40c1466180461982229c4530ee90f1e305872486cf0d9c1e3408189620202404c25316b902fe14280be8fcf0b2c4ad41838152060a330c0150cc1115e06484568cc71be433147639a6234ec1c98d428d27012c2f344d389a611e4246882089a7207c24189dc88bb1f9c349831108ba01cc0f880830d3e16942d8810112de202426987631675134e234846f09aa134c38c8777016d202634987e7020225bc53a876389121d8a3bbc215056608ba041c0830eed201600b8085009625ea2cec2b9020616723f3c69308ba1f9c3f947f58baa16bc2a447f383e20c4434f82cd0bce1fb604287e984fe09f4376c2b304a116760f881531d3a1a7c0f8822f0076019437680a10b391f9e349845d00e61a7c08185b10abe02b222ec45d0d271a4c48045cb8912125442344458596175c10b82fd0b76049c22285ca8fc711fc2448a7a8f9302b43e44441861a16c422087db887e15ea3eac1f50e851f262fb80270af508ce186890103e20ae411947c18ada286a39bc73712911dc63b8898a8f771d8c54b401f91e2007c4f047b3837213f43d5c8910322051a3b8c48d102d1cc64b787428c67264c24188168b370c3c15c83e48afb2a3c23c8ab08aa727843d983191379154652c856d157114b6162896088bb25bc28242c992ca0b2208dc0e5023508ce22e823285e714b417944c388762d92160c19508e506862d882cf15a5066e0ca819108e1046608c85510aa62bb40d0854b033607d414f837d0e61047e08f87ac834304642a884891529066e2a8876902331dc42a987ab0f7611fc24a896f04a607ec4db82c115de269c3e587c91562218c08c858f0202166c57988bb0c662504520831b1b8e265c565867d0cfe066c0d0815d0d46234c261857d0679166e2cd88628f771d0c2a587711202143c59447ab920e25bc2a589070ee2143c59487428f331254247885c8f270dec3c7c2cd0d8519be2dc866e8f1b10ec2af83d08ee31dc44b787898912294a3c0c4ad13511dc62a98489151d1d0607581068e631d0457a4447888e1cea35cc58104cd1516220878883f715442a281fb0d722bd4398837d0e811cc62a286b90ee207d43b446c78ade2332311c57514e107ee2a281fb0c46154454a46238aa21b1a2a2c6b90a9623fa0fdc6b903f615142a8862315291956434856f0ff51006398892883f7049435c85b7058219540fd81eb0801195609286b90a961eb418045458b6e152c28782170a8a23f432a8a3b0f011e260fd81eb00591e06160854b10e226640fd802c8eeb03b458a47718a960a7a3b7c5110a261b0a3b4caf50ade241239dc5d9165d1cce3f7819d0346216a398c56d1291070e05180b303850b261648ac08e4b06e45a3415b887a12bc0ad80e9055d1c7e04f8a668e1b0d7c01646c382061b0a381c4b70dde099c1bb83d08ddf10fc1e846e38dc62004241892a8dc711e424688028d93210423c8483108d1b1e23c8ab28d73154c2ee8a430d72296c24a88628d8b218c2418ab08d8703ec01646b988fe2ac235ac0e705f9100e2018986897b06ec3624161863a2cdc25e814d02c11ace0c38ddf037d1abe25a85068d4b10ec345c5d516c91a1e15c856310f10f9630583e48d0312d44d4416982d2127a337c43b0cb10aee15982bb016d19b605180b30379003600683888ccf02ac17e444d84621abc11a4299857e0a62007c00f089910060078400881f003c20741ad801e06b2156c00f0559199600788508cc7003c55b4661801e198232ec00f11a9145e00785168cb3003c35a4653801e2dd2281c00f0a0518ee00786ee8c73003c4334635801e2a2a302c00f0cb10a66007829886b7003c1ad4183801e060a2fbc00f16bd17b60078b18815b003c0564427801e109a055c00f0155172e0078a9e8b7f003c36445a9801e1aca14dc00f0535) (q (ReplayFast.packedGroup 6 0x169c2cf82b704522a840ab8543148501fe03f80890bb2002c04a80a1061a0f9420484470fcd0286186860b06a202241ac81bb07ca2d6c2ec82cb0eb616ec09384d905e210ec2c786cd03aa140c2938ac90f1e1f7a04ac08900fe1764005860b012a0d1c4f3409580fe002c3058089061a16ec34c8b630bb20b2c5ad830d09b2086c17e407f812a07c4005807f0dfe0254024830d0c160d640aa80890eb607e40f4865d0b0e15743a2407f812a1bfc00581f901420d1c03f80b709be0e1205bc095045205ea050c2b7061a002c25e860b01120d4c0aa81b50dd602da04ac00b0112028415c8094814336c42d285b1061a182c1d58358812b022415b8095068e02840a3812303a1028600586f7012a0d1c03f8db10b5e16942dd82330522240203fc60b0d1212cc03f4095861a36c400585a50b62182c04483ab06a5002e06080a08003000c00080950436002a050c0891b8a02844f680e0842b176432e846e81c302841868b591201028637b80e1014208546ed869f1201085604482cf0b4a16c456980fd061a1f2410a81f10f3909be2ae805e842b0c3428b847d056e157413740e1811203840f481f70baa16ec170865d0cb203dc5b240e1811217546d885b1059e0eac56980fd08d2085415b80e11c5a18da10ac22f006a08540ca833481c30adc1118e2d01c102860448dc501420c345ac83b50aba10ac02f43b596b60224222845d0fbd0ba664a8d2505d233ca050c0a11b8a0222050c0a105721d0a137cdb1046a0b3410c40a181420ed4215851703f20e142ae826e8a2f02246d8822f0b6216941668b51075600d21dac0a10dee10ac04485bb076a012417081e90cba196407b868a876b08e42ab83850ef50eae0aa846e814302842d280fb011210ec0808ad2814303ec08186f70202022418682451bb619bc0f4855d014103862ea85170a9101fe283850101c201fa0bdc17b07560ed20dfc6e7037e0e5c1d48d508dcf353c626839d1a991676014838a83a32d6c19a41bf989e0e4c6284089861a06fc08080890dce0afc06b84bd090e1a4a050c2370e8a07445a8860b0141110637c885c811306fc3d584b301121ecc6d840898b3a1bfc0df87ab08820134259830d03d212f434486c301120d9456181810006001404a8347032d1ece2d58ac2888306fc3d5859d0d1a1bfc220427184e23a3a3d5c7ab168606fc08086928f5716743cec1f912011dc65a6876d0b0116760df81010b39028605080348df3108441d46b388aa0ddc36d86c28d2727ec35944fd82763232278cc5b09e23182243c30d0c120d62119c04b0e81073e025838a837f06fc4218233061a121c3b883e50b36073c48444878df20c8a15ac61f120108ce24382b50ee21a4c27e859b04662d6c6d88235059a1e745a84233856a07e4119479d88ba24223b8c1bf0af90ad615a8487837e210a15ac30d056a1bdc07e87c9037e2d0c243847d0e8636c42d285ab0b620c3415c84ec890f1e3c57e42b5866e0b5c0df81f905690e1e3d58352856b1e3c24341bf870e177415a83d6802f00a400b8106814302840df46758b8a0bb46ef8430837f02c40df42b5870e0c3415a86750f3a36c430d82cd028a11740e7803516a208c20e7c30d0f3a186c0a287710bba0adc508860b09fa073c19a479d8bba0c3411383e5142119d615a8387061a1e3c33a861b01fa05143b886f70f9211f404487c70e8519d611582b5870e0c343ce8db10c360b3415a845d047208d415b821888fb0de433a42b5870e1e3c186879d1b6216ac23e860b07ca137c15a87428f3b07e41c382330f1f177422e855c839f17140ca8823039e203a3b8c0a1013e036419a803489db03f42dd825909da09dc04480a1169118ee2b787fc83df18ec1b281ef07151d1611b8b5106a11cde5aa83508e2f02541a846f984562d0a1dac17b0f710ebe2098500874f35bc6b485671a1d09be1d7826f076a0e9c61f46ef957a2b542608b008dcf040c03244bd8c1612f2359c6b3092211ec42746b390be120455746ad9a8a34fc2b38d068d130c342208b4d06ee03ec32ac78f0af513d627a87168c670df42154019839602fc00c44bb897618ca25fc4bf1a7115e671c8904870f0e1c394860b07ae2d0c1aa8dc10b9e29e42c1822b0af219546254579914615e431ac47715650e1e31a8693057b2af423b8a98856b0c3434481fd04b20af432782ef070e0ad2349c30d07ca182c5688b0d044e1eca331c42114dd18d631a8b0a8cab0e8469e4635890a11ec53b4633955a2ba426089c2897729ac25d89c28b8b02d473b44e3832a138c05a8334890f121c4a444d9848a01246c944879492121c57e8101061a18246e28dc3168613643d9857d8afa121423b8aaa8afb1ef454344d9828a1b9a243ca4915fa0c3430483231b862d0c36f8dc11086167c243822906b21acc1a843af9a8631141d78d2e89531a240fe8692890f1824254433d8b9e27a2183c60501561b32123c6ad0a2e18d200fc01f1362007c123848913150b763b6866b01f203fc302425986221952123c01f05ba27bc12386ef04b10b7600f82ea84b31d1400fc33d0afa007c2e282470232136416e85df0dea1bec3488425060e283c57f8d7704b23882183c1010b8a04642ef86f50d2221dc47788d9060e05240a689f308f206ac47a433d8afa007c26c85c5048e046416e85df0dea) (ReplayFast.packedGroup 6 0x16ac2d886ed09d901ce00b806103e2040434f82cd0b4a03f403981030a0a020c05b808f047e000434f80950b060b342d285b103e20cb40408145028208b40a98251016202d423784dd086215f427488ab1a55020604a832d014215f426d856505da02042b582c901a6121456f40a18b4a16c405040d393be2a144568a9314fa05844c440a188d211bc2aa84f4812b20ac2b582eb15fe0c74507408f869e01ca040cc531aa60e746ab407380020cb400f88e900e606642c1855d14863562039c01700c207c408085bb00e61a7c2d5808f0d0203f432187c90102000400f88e9059a16bc2d2809501a6053c05040d38eee094413b80d3084e36140a381230141034e378805e812b020400f88e90b620a8c13b809501431bbc050408f80c2005c0808001065a0e1406c801f011e034c2ae8a430332160c6b340d38d3e0b340f880fd026a0b5c29a815719ca094c15980d304a2320c6868037039a078c32d83bd1c2a1884390861519f20884626415784fe033c2a681be815b1d9413b407380c21a7c2d58505000218344d4801701fa01cc3e482cd03e2040419680d9003e284405680fb87e21fa2056c2cd0b5e16c40f880ad01f61574521839a81f716bc2d881f10a2a1fd41b683eb16f102b6151827d07d60db2047c08f015a2a42075c0cf0ee9036647484890aa5018615a8060816f02dc04080210bed02b61b8837514c9023e1b9837514a901864848001003d015e00f8908802f036400b8b450076368403080db09fe015c2f381f103f2023c1c2838b01020f32047c1c711c5015e06c80171b422d1406d84ff0146018404f809b011e07a40fc86c30b02157c02b408f848a03ec2d885a502ae02b42af80eb15a6139200bc0170002029404d81bd065a1b541038071047a203438a87110dd21c6a00bc0d9011e005c34f81f10b621694167810315a60f5a00bc08f002e187c0fc82450b6216945b283d6802f023c00b80d9039e057c3038dc10b3e058a0afc001011e005c19680d90b761dec0af866d09f213ec4ed85fa82bf0004196808f02f608f4406815f0ef6005c06c85bb032e004c2bd85b10301065e08380ed03030f5c279846a82cf260c538831d13b1058e4718137896a1ada066c01f11d20664695408f800203642dd84b3011e1a7c0f885b10b560b3436182670abe040c066866d16de09fc30784f48207181c58640cd8002023c34f85b10b4a2d94097823d03e2055c00f87c2811f03642598001065a03ec081818104ce04dc0cb838901d60d94047800302c61adc00f832d019a23a424083bf1a45058e0aa80eb0eb61a9429d826e811f036425980fb0302099c0818137032e00040b3812f047a023c0b186b7003e03320cbc7930c8d06062d887da82cf03ec06c8001065a1d6c2c781370d4a059c11e880d1486157462a83a11aa9059e29b8619041213fa09bc3770ca903de1cb8cc881b3000406c809b06562d1436a8207015202940e084e101ee0bfc3b0827b0efa1b5c3c340f78e261c7439387150e22058438d40d981b203dc3f984a90a0903de06c869f03e216c416681030d86157c07b834f0ac60acc069825104f903de0d0869281d726ec0ad40d982ce000406c8b45007a1f4c04f85e7020e043c0fc822b005203b41c5809f003e24241a78d91047e17cc2e880890e3e03da06cc001065a007c0e085bb02f608f440680d902be187c1a7813703ee041c21980eb0ba21ca209bc2450b621694167813682f713640d0812e82c70cb40af8163032e06040b2826a81ef0cb407b84bb1a4d059e3ce82451202055e2d787930521053e3fa82250a2904de569872881ef0bcc415854f0ec50386399883481b318ec43540cd90d615b441e40b7810212c4158802c81432a644da88c315aa124c509408994320b8a03fca6f0ae22bc202bc1f111c5002e6248ccf026e3262000c05700160004044830d097a2d1408083e5044e088411682b71b621c6437b846d0dd6135422640578b5617ac0008db1044e36840a7400b8002022422c830d0b76002c1728b5b145a0b2c2ec8227043a368401a8487141a0bf418a803b00ca08ac3e9812716b227b40f4809b014615ec2818249088a15dc3a38a4300ae01fc1d38d0f19fa346c40480cc80ff0e4c67d8d630416359a02bcd7319fe35c41058d6c8017002c0008089061a16ec37b8ddb03f208042d285af059a015c05b803d0e820dec148400b80160004044830d03e20ae46d08dc5006a02844c8873d0b8a020c0cd85a88017022400080d90456002c0f48227007e1bfc1868da10cba0d6401a85f301c216842ea8a4300fe040403180f70bee05040008227007e39bc044819b08e236340ab838503de059a0abc31506da095c20b85a910120e640ed407f8baa39bc3e98a430ec601fc1fa86b3109101fe5218d4308821254331807e81c3000406c803f0dfe02240f4865d016e000406c803f0dfe02240f4865d044e368401a854108dd03660448dc51b6200042d285b11b42022405080d9046200d4152874f05820cd206ccdb1000200f42d285b10112036403280b7828211ba050cdb1000236840448225045a15743fa80350552066c19a4095853a160c71688ce80ff25fc572400b8ba21bf2000c30d00fe16ac12281f1061a01fc2d5824503f20c34005860b00fe16ac12282710e2e000403f830d0b560914044800b0eb6)))) (q (q (ReplayFast.packedGroup 6 0x1dec17680f10489002e00588e280670b4c6dd400b896e083c10b855d0ba616e44f285190b660d7c0554005815e07ec03f807d006602bc0fd800b0b6e014414380970186022c01d86bd0d8231fc06d8ccf000a1d8a045c00b015e07ec01985b700a201f425982a5050e025c06182370116023463f814f096616dc002834b199d022e2db808b1651025e259809701721f4c1be803b038d030e294868c817316dc11780970cd6022e1a1897080fb022c019400b8066002c112821d042e1de401d83d70f8e1de403e8908801704240198779042e02bc0fd8693054a092c10980b900fa086c175800a80fb025c027c37d053d002e624804f1a120cdc17282571a32147408780c50506326465a817703c601f4712800a8173085c10f80a7012d02be019808b054a0a72045c7790d2501fe26986c911821b8a03ecd1900fa1b940458c7e80a3168c13b40458be61b7201ac20700fd00ce170860b00661aa448040339b4200d41a38033042e08bc09f833b124d00ce01a82e11b8603940228033057e2d12019c0450066182c3548359007615745218ac919ea08c43a682691a96342437285390af21312022c03306520b9402282990aba290c1fd8cf5046a3124667805304c6030c684806b041a0a2c6ec8e4d02e205bc64c80ef196901162ae82368067182c3548327066e1d3c125803300760884112821d148631fc6678d0905d6346464c8ce1050601440b880b88067182c354824b0e9e083c2738045066e088c10d8a43199e312464c800b19c2030c0198171015d01162ae8a430472002c02286e50ff5039601a82e11b8606ec1a380e50aba2b22072cda1041e00d41708345068e182c6e1855d07ae08e4259826f03e60b0c124403585c2182c6e182e502b206d401a8353056e17e4283850106c6044c0c98a7305ee03cc11e855d1486092c6678c49196a0bac6948c991a12030c072817c836b0b840da82030bae085c5398b050259080e6d082e1036a370c101855d14860f5c5f884b30695080e305815905e60bdc117812d004e004c10142f3841e09be2ae826f04710bae1fd85891a7610346a540f185ea03c2170cdc30d250b3e0fd832e859b156c1ae42c98b1a09fa15ac2b513a90b0630285250fd90ad6278839d07523572158c5ad0ed61602156c5e909621a6a122c5e3048906b60d6827884f7176413d42a583ea260474e8686854712cc1e8858106f6099a0d2c0ab03490a76305830512110a562e485ff07961432146c2dd03a90a1e10b850f0aae232a053c0c716ce1514233407986f20e04055407195a202a405380a500ea01c436f85eb0be601e4146427b85a62cb2078c0f1086604b2094c1290c7109de2d685b1080509c6009835f0b62261a137c049040509ae1688acc84b322744a44257836a1c2a124c58103ed048609082f715f6051a122c33112b1074e0e9822e8403167c44a419b8232005c10089b7033508064a6856b002e25243a486f50cfe0802119c0490afe0412114c2c70a59089e56e86f484170b7c28f8984839307244a0420783aa1412100cdc7136107e606d842e83ef0d7c133802f020907c61be877083d300540f440c7887e157a048c99501660cb410b8577018e02420f7c3370e6507a6011829483c705dc22541db843e2de20e4c5711251057e0af886e811b1c8c04681c883ab1cc404b417b82f623aa075c3af0a0d025e40081d5012e03ac2f8879883ab025c0758017100206ae2f8858a812f06ac04b84c90232177c37a867f002e24bc18f89e08357025c08c801708f213242ef86f50cfe24d418f89ea812f005c08c809701d6005c0d58645052107462448080812f025c200848d0782230443741cf87060dec18341bf88760d7c39d8104835704943d641a58bb2119433841a18572185a0cec60b0a0200d40ca84e48337373c3d382c712c103ae00f874310f226044b782b901d502ee05d861480b30a1c19c8058832f01841c782f2830317e413f417b8aea243a0b1ca5d0aea23e20b0ca95071e29da043c08711b5057e2418abe810f15d44ec4047808e1fa200bc087002e27b415a4157884e366a043c01713da021c484414f9a7634c44058762824708740b18064820f026c03240fd8966048c49f4087810e27b400b4087920207e42ee8001002e2d6416585f90e861dbc0838291166a16b42d08511010e053c109815705f61284073860501fa057c0d5895c820f24040fc87430ede005c0258379020e054c0928a0d055a083c0b04107920207e400b87430ede012c08380e7000205ec2918b270b260d344e8417b8bba24040fc80170e861dbc025810701da2d642f7873507ad021e4bd80431c8a021c1f980a306d5058e2c982f882c3176400080fd14560494195898d0cba11ca0a7c2cb05fa3a940a7415f8b5a055c59384a112da0b8a0abc90b131a0b8a0a7c2cb05f20004735814e82a712243ff414f85fa1c641174123885202b207bc1a501ed040e2b988d0820328142b988da81ef067443a407380e61fc445a40d986320c6c4b040d38ae623c205bc1850bc902b61ff81bd0a0d015e2f68d9a802f015c30f801681432c3c4484017802e0c4448040578002005c1888056812b30bc07b8cc6811f181c19e40819536228c54b4073940628f418b89a480c31e844b4831d12aa26fa00bc01700c201cc07e81f104b202b434f82cd0b4a) (q (ReplayFast.packedGroup 6 0xe8461e4089818e1c3203cc0171229019602080d700c9013e0278489125d013e04488c900f2250402780898112250403cc19b00f224f40d5884c811325243638759018901e6273811680b3061c251404b8996115c3394037892e0f6a003c4b30709001667780c319de01e46788405015233cc06a8c7300ce0154025800709ce00141d0839f187233d404e80091b4208ac1168c8d002e330c66b8ce908c205c401b825f00b206a4675816519421e8c0c68df10112194426783dd03f101e6054807b19e5001e0038ced072a33ba003c007009601e405d400799de01e40028027004200a407680e701d236d46468ca107ba05dc08e845904f606bc31f86e10c52195c238846f0972174430e895d1346199449683a118723684661839919e60fbc639800702ca02f453481a6823b01e40098cef14220e7c2ad8cf480f333bc03c839919e501e62158cef018601e408e809d8282002203cc3e319e210141f7842d18e6047c02a83dd00f23234230839f19ea02241d0867b187102266618c8d000a03e40a3822b045a335c674809d0c56189c3708457035e0224675411f9b4204761d08c3881870e54676400580f204d40618cc3000a33cc08e8c3909fa061409f81550bb2047c0e28dc312ba10ec0c188be823f030c661811d187213f409f8079026a061407381bd000210d208ec00519e604d43e940fb821204140768266800b00140618cc309fa368461c400581f604d40618cc3030a04b40108bab026201e400b8005037903ee0618cc3030a04d429b827b0186330c0c280fb074a33b409a8079009606f40828347059604aa07dc3a519da04d403c867b074a33b400b80c3198630e4117804d1b5e13f2061c0c3027a30e409a803d01ce038600b8104819b005c08440c38272323205dc017021901e603c8cf301530e64677407981b601e461c40898d9e328203cc3a119dd013e0fa81d4807300e403c87cd0b42090c00e81f5009e054c05440798b6e02440fa8039053e2c8407d85fa80eb0224070403983ea02442ad807500720c3c3e38a610586097404286051422047c4ae403983ea02ec2ad896f15ee01d429185a10b5e14242a5809104a616dc28d81990b0600e425885fb003a2c0455a80790c021c24253853f071e2af203cc31511d20be41728e9d00f100e62ad896f00ea160c05d819903ea2bdc29185110a96094c28d80c30bf200744bd8b0104e609b455e838f1ac2339c1448d11007209043778294818707d406182dd00ea144c2ad809114c20974160811f1421030e2ad81f5012216dc0618d7d16ce00741eb40c38ab6030c00e86928187156c04882c312b902ee03a851303ea02ec00e825d0582030c223801e8187144c4c08b1702b102ee0fa8b6702a501e66998d0b19c6073401c81e50cb638541068cf7044a1c1203ac1f512de02442db866b052201d403c801d061e02ec0e8854b0992177c379815d0fc628744498802817707d414885b7012201d403c866b0ab602a600e82bc80f317ec1f8827e80eb07d41598075019a02a4059811d0cd6156c03c801d142101e62db809103ea0a4431682b300ea033405480b3023a030c03c83790cd620941ee85fb07da02a411682b90ab625bc12985b7083a28440d280ba823b02442db815704e635f2066c1f5002e19ac06682bb00420e32066c96f03ea0a441bc80c300f208b415c866b104a156c04883dd04a616dc0668a11003a17ec1f880bb014a04a205dc223003e2bdc05d813512b9033603a81f5045a0ae4335855b012216dc25a8d7d003a09cc1fa80cd098e064c0a383d6819b02442db8d7d003a12d40fa866b0ab6203c1eb40c383ea19ac2ad80cd0322061c0ca80c31621033606681f5057601bc1e2825c819b0ae40598e6a80f325bc2c14075844608b42ad896f00ea10646c440758b6e02440fa829107ce17ec132801d12de0fa403a82b305720de4335882500f216940ef802d0bb60f5c08e82f702420f1203cc5b7012207d414883e70bf6099415c896f05220fa403a8379104a01e41e2832d0322199a03cc29100ea20940a780790199053e00e8075052216dc2d981df081e0d9a048c5a70bd217bc4b781f50f9a160c14880910006206c13f822d018102462d5859f0342265419680911cf5052e0fa87e88177052c62580bb1901052e5a580bb18f214f4639411387c6052c255802f09ad043e474819b1055041e00a820481e726d40cd89a681e306542d440ef84c20d02072c597063d03163ae82b108cd030e25a85008173156c19140af8c2619fc10540118022041a04cc41b063d025e29e840d0649025602a806d080a3932046c2850131022e23784710886369a044c1350fde07bc0cf8a36808f0134023407f9886311c24c8c2c80fb05e421140518fd6212a019c48100c1004e009859c806319b403b400b8d26002c08485d31b8217cc13889e5020a02ac35a400b80161a4c1ae8031044a10ac4f289ab0ef500c6349835d042e1a4c2e98213000a0894111821f0212279425b803300a20bb458e851d0062010c055833105f500c628e81c104a609fc13c83f7078a043c0a88959011200c417f8761038202540eb8704806318446238c7d089200c2028c20f042e00cc08484b707f2010c35c403382121a4c2e985b506fe114c019810480171a4c1ae872900160014471820f0b0216e41bf8217044a) (ReplayFast.packedGroup 6 0x5ec0fd87490c45012e2478a88809304842e081fb0e922be40fd874914b6172a023c5990b6e19e2014c0290095010e0148096807f00a435f403980520a4a01ac0291c9900b60fa828c8053005c01680290072066c01a8029007e282c08c85de807f00a401f81190e9100fe034806b0f9e1e140218870807300d401480ed0fc100d63bf80170dea1a443aa802d809e00a60168791006a00a43a54035802e1d5c01a87bf0fba15cc01c82cd0f9500e63b387390c820f64353864d1b6e068c07788d6806b1f742b98034805300a4034806d00ce00fc3db873f00721e7c023863c80731f7401c803f0f8a181c39f80290f6e01a4036806706ae1ea421c849f008f1b2c205816a80731ce401680290fba01a4036806700721edc3cb86410346192c0b48dbf086e10e424e879f0f5212e4458403980d201b401c86410c9636fc32f80290f5d00e6016879080531f84016879100d201ac01487390c82192c34783090efd00a63ee8029005a01a403380390e5e1e2c30384ad13521dcc3a987550d2e0f640b540398efe1f740148039008e1d5c3c087be808f1f7403487bf15a2063c3b3403f8fae00b401f806900d61dfc1848790807f01b4035869507aa15ac2b487d1007e1d5c023877e807f1f7401f87ca808f1f2c3ee806900d6062c021c1e1111100fe0fe818a8073181c3df403586aa156c3e5402d80661f72014ce8d0d3900961cc8cc8804300842f88035007200b40128029008e1b32014c5d9007e0302012c0210be200040d580250bd61aa40ac8059018100962f88039005a16443664021806a07cc01680250052008402140298be20382012c0350be20124037802500520304115821d06b501be2d385d9010a276c0378408810b028c35e80c080df0bc4060822b0a8d00d62f88034808f005c2c84035806a0932021c43b0b72111c123403581a600e40238677008600d425b88048087049c07040398122011c00e81f500de0e4401c864f0086030a01cc0470be612dc01c8b3880df00740fa825d005a02443668511088e0c1a023c5f1008e10ec1af8017088e0412023c45501e900b62d7802d0fb20b2c16882d3005a141425b8b35010a1e34082402d808e0b4416980fd00de00b41bb85ab039e141207ec2cb03560b4416980fd0a0a0b4400e814a81fb10ec25b86db0111011e168801d008d021600e808500921fa207ac6250be61b7a069c0170177042422a81be8173345469083391991011607a835f12bd00ce00b803301720eda019c6090dbe370405d8045020600cc6c88a770ab62ac41ba850b058a16f40888573154615c447b82ad14b100ce02280fd0c1236442ad803308ee11ec544859b01a5040e02286090dbe370c07dc99308ee262a022c0fb0c1236446e085a30dbe011207ec0fb0c1237042d18d910dbe03f4022c68d169a19dc022842b0976136c15a40fd85ae042207dc0fb0c12364436f855b1562120443180338c121b7c558847b08ee2b6c0198a8e81f7370c07d81030c1203ec6e180bb0a16146c1b78d910a9603f40f085210db2106c748896081fb18246e0859f01fa1a6c1f8887881fb0ae430486a9061e1c046e184ab1b421cda07dc2c50176142c28d836f0c1236442a58dc10b3e1c046e182db0d060f0c29081e112020c3c15c869b0ac621e40db82ee805f048c0174045845a099c6d080448177182436f87010176038e570847b156502ee05d82d70c1237042cf85a301c612cc01980fb061e0b0c23181f6806700cc25986091b82168c3468d910dbe06e41e381470ab603ac089822d02b6067207dc7010ed1038e3808a950c121c0436f86348067182436f8dc3025e17940c980328177005c3808944806706e43048d910dbe370c28085f9008a08b41c3401b88f62a22007c00f0bea17bc18781c10bf226a402480fb003613dc00480e3030e17d42fc85ef13520c3c00e810f0d5600ca00dc5f50bf217bc4d4800f009203ec187866d003609d40e085f50bf217bc4d489e507b6366c0fa89aa8037003c18781c10e561b0427a400f8bea17bc187862f0cda07042fc89a9001e006c1ef86d109a216fc2c6827904a2009c5b6401b81fa02ec00d85f50bde0c3c31781c10bf226a405680fb01ba00540ec40fd817617d42f7830f038217e44d484f701f6038c40282088177006c2fa830f0cda18bc00781c10bf203f427b80df07a6038c0c281870176002417b830f003a00ce04e80331019043e09880c4817717d42fc830f01c600740048e9d03b608245ab837d06c2043c10b8a431a8232d469d83031932351c2e6812d0176046a087c10f013903f618785f50382007407e401b954a17d4187862f0cda16340c481c1010a006c06a893e803717d42f785f9135203ea007c00f003603743d2413182a604b423f87950e4a1542096c15f107e04b408f81e1023217743a486f50cfe0b7c095412d8d8a15ac1558483157104ae00b811681ef03dc3f287f703461fe207bc0f7102a21ca094c55b11c5048e01380210e06004a005c5d306ba156c00585eb1b8102f61be80bd16cd04860fd85de823f2d9c0ea40e98c0e03a2053c76d014d047601381e8822f013c4a5403f807e048a088c4370746114201cc1f500720752076c1fb0e9103a63048072818f2c0418c8a4c818b044446140c390f2183205ec04901f502ee1c78aba81532c6c180409d9a42))) (q (q (ReplayFast.packedGroup 6 0x16e02d800100d200343ad848b09222a22034c069027e332a034c069027a3112034c001002e01a4665813502723254073810b001a007428e812f11360294005406981ae04d45a240458166028c05a8413008901364a6800d126a00c4490800100d601a40538607011e1aac006804d00f225144a0838f0a9e142c12c89c111a501fe018892080d70004034806b039101a6006893d08f624d202cca9b00d2262c000805900d20d3c22c81610062288c18d84a480d300045688a8908f6016602c8001151e126c53b40598a361eea02bc34f000101362e385c91565012e2ad80008093198408e40478ae62b6a022c653004100ce140807e806300cc000402d805a0e541d68c4e805b31341d08d4c803b00042f98d91000200b42f98dc10b46115400e402d800212dc094401f8ab2000200ec68d04ce2d3421580010be636443bd80cf045608b40c040038006007c0008311096600cc007889b0c0e1404022802d020a00746e080010326174c11e880d013900b6027810f08ce044c5a6401f8002000c18884b30c0e003c2808045005a0262001c0010c0e12cc01980030d1a1dec0278d7f006200b2001c001006612cc3038017003e02f4327837b040203d408886a1005a000c294862f0cda015a00fc0010c0e005c00f8dc0805b0004303889b0412041200fc0010c0e12cc2d1859f058607da000c017022e00b400f80c5000100b60918001001a047a010c04f020100763248104800300b400f812b0042038400e8081029a0004334401d8096012400e80910042011c327808101fa0004306866902060462010c04901220134010404b9422012c2b780ef01a6016404080870002172403486010ac2005c072811680d303b4383870f0cfe1a4421280db062207f411d861b00d1019e1f08684804302bc2428066801b0034010801e80b7325409d8139188a36846654021801a00841be802c804318940108455096e12cc00b882f012d008602d84b70041016e3d684550fb10086079800d8ba20084261875b00b6007407c843b0ba2003425b83cf08de1b6c0a080890dbe079c0ee827d01aa13d2006c0210936174436f85f30c4a03fc2f580170019016e24d89008043016c1668021135e016a010c02101e5016e00b80bb0be61b7c05d84b700b502ee31285f10175016e010805a818b0b5c06287250059041628080eb022902660278099021e1a3408288e6824700cc024803300b1048663d8d1704be337a08fc0af08f603ba080c1010185046e522854f148104660a4806c822b125c2724111892e0b9a036c2e300d9043e157806c820b133c0364103899a01b2080c4af00d903f6221806c81eb17a403640719b8a01c2044c4b70111031e03084770aa5000600080c681e7000447240c58002031202dc00100b503be0008abc81db000452640e18002230a069c001121902be0008ae6810f000458040818002284a034c0011369019e0008a9880b30004016806710c9012e0008afc80930004484402d80022ce200fc865000300b400f804b00b2029c0248001002e034c080405980921bd433f80590003012c00080210261013e21e806c805b013c02486f50cfe00b400b85dd01b601a202cc01700b2081a016c02d009f0004025402d809e012437a867f063e0384025802d0549012e2448789015e07d40ea808100ce012a040ca9b0f1202bc043896f01da020416740af815e2a3a042c08509d629a2076ca2306322782070c0af1409036e18f811681a717741138116815f15ac027819b00921bd406980db004202bc54b40db8ad611fc55c40d38ae6005c0cd80490dea19fc08a40c3854e01b204cc6d100d9015e0c3829b0591013625a809880330e14026801300ad001e30386af000e226a006c0190019030600c85e081330064396408783ea021a000c099014e000204cc0870faa000204bc42b0ef5021e000811f003e00040ea84890096019c5294047896201b2000c19b0002011c4d340018002177440c80f28003066c0008940810b0b1418d82d880df0c6c33e867f02ba1a8c3a88533067d01b604b806d15aa01bc00b8937010a0d3c567408581822b4456b85c71596266c4fb82290a160c5c04c875b07761c3c551845b0c0501be03580c080db01b42448a7e80db27dc03680850336012437a867f1d220b1c2b5806f15ae28c437d84250dea1a445848e210a5e214a042c017126e02140438b69010e0304061820703fe07b43d882a310a9021e0b180c30e4a2152042c0870109030e24a8ad51166025c060806d15a22b5c4e9899a81832b1400b893713ee01bc51888b30346101c56b4097946201be0198ad515ae01bc0fd8097118227da04bc033009e2b52043c1fb13e20b1c1b4408583362b2a037c03315aa01b44cd8119058a0da2036c017126d011e172801e80332f941cf8bf1003202142ca85b5044a011a00cc01917d60e645f24019882a021406d806d17a216dc2da842f010e08ac2ae8b9717ca089429a800500320e54037408797e20e7c5f2408596260e845f2406f97c60fbc599406d97ca0e841cf8bf1045a2c4a025c489009501a603488da80b3078402c404f802e013a02cc059119101ae2ad835480d315bc5074067896a024423140599d22021a024c1fb0e9201242e181208093012401081fb0e92243c02c81fb0e921aea02cc049135e012401081fb0e92) (ReplayFast.packedGroup 6 0x11ec55f40118006331403e8d2709d62ab2004c00f00ae005c04a800915f225144d682c50022007403782da8023015c00480af156611dc54a4009812a02bc0078001002e002407d8011071e2ac449a8abf0ae2296425a830a802302bc00480fb001e004c55f831b00f23482004c09500aa168c0038029015e0264007800300020074133850101d600244d389930ae60e3c4688481102e028406a8063045608b413c80f10171002600e8095015e003c00b8009071e24d41858abe8013007404a80550b46099c0038029000633240088135027a00246204011802e013400e809500aa168c133836f0006140404c854b015e003c0038dc70d0601bc1e4886f07720174050400f800e000c0008057002e01a4032807f0062003c04a80af00aa021c2d1838f08ee1204040806b003a0a5c13380a106de01746e380670771003e021805700d2001c01482ed00a2003c0068087163a0e3c25f400f803e0142003c00f000e02bc0088073000e003400c8021890a2a6a00cc007001a006400fc4850101006600780d90023008c0078078800f003c20f80030002015c0088007004a0ec41cc83b309de34ec620822d044a34540028053003202e42718d3902ea007c2e285771a79007e0238038803300ec043400f801e00461d2802a801f02d43cd8225000a003c115822d0002000c01283990196014c1728d1519b60a140468dd9017e31e41a48d3507fa00d40b881411921003e00780b3002e002c008879a801f111c0068017001e2c540858018801f000c5b1826b024a01c401e82148007000c00f800e80330e941d98c3e801f000c00780c0802711dc02c400f802e00040078013015e368400185c5018e00b2009c01310c1003e001801f001e003400180570b8a3684070809c801f003c1d98da11881003e006800300520c8420a801905ca17140078d391a7a348464885fd08be2afa00cc003005210541908d391a7a006400fc0b30181006600685c5001e348464885fd0125003e00680b68007000c0008017001e22fc19081b300320e840a2817f005e044c4308033004100660d98321028a34e4000801718820eb4696802f0226218469a802109320a04656400f80521e6c0a28003800602bc01f4003807e000c00780010166006404a818707fe12d41c280268033015c001800f0166007c05e8219000201d42c680dd01ae08bc00c877a8007003c02b8001002e007401f80bd012a02cc056809b002a037406b8003043208cc117400f802e22fc03b809500aa167c00780c9019d003e45f809500aa167c03b80cf001e033201bc2ed163a10c420880c28003000403c804b012e016c2d080a90a56266404c803703e218cc014802301b610840b340378096016c2d080d31332000402b8583049e012401b809900f203146958d031a46159c2be4049800201e4025805b0b4214ac03d8029004600de062809701b6018423a80ba80470e64690401f803e01e401180c7006e0292015c3991a59006e23b801a804f031c011c0231aa20e546a74023874a0e646a64015802a005c0318106803f01243c14015803e005401580230156024410780b105f1007e04f801f004e00344488017020d009e00b8027002a043201bc0db090a02ea00fc0df01ae00ac0518089001a1dec00a805f00960e2400e80d1003e02541fa8b03014600740158037009e18c4036401f8056037406880270046029c00f81ad01ae037c02f804b1201007e00f80d701ba06c40e9408981be035c02487830ef5012602581eb0091007e044801f042100c6018811a818f00c40634001859a0002003c0070001038601881968017002c00040db81d20002069c25b0001033e09b8000819300c418940c596c20002038c071000101ce018807280c300c403040ad806202b2060c031038502f6018862e817700c42a940b586ba0002059cad1000102c60188592815f1d6c00040a78d560002052c6df000102661aa8000812f364400040958c0e0002048c5d30001023e2e880008113173c0004087806228a2040c031144501e6018832c80eb00c40de406b806220da034c03114890196018897480b708fc00040559b820002028c0311471010e0188a4e8083271c55f403f8062070201dc03108f628e2014c001069e000401d8d3707420e7c1ca8c451a8634bc1168d1700a2156c112822b0692001466f8d3f00520104046803f1a4a0aa41508d451a0e1ab429e82548083000469b83a1188a00ec1cf8d430ab608941158cdf072a34bc1a48d3f005202c400281cb005e08b468b804117da005c17281451996010c099800d0ba2030416a838a808703240028c9505d205c415480431a8900a601883a1188a00ec03282e50052050c35882e8805300c403282e5080a0e7c6a183a1188a08b468b8005050a016c66580c90052325417484610da60ccc0c68cb0805300c420280550b0a00a4692406580620e7c6a183a1188a08b468b8005050a00ec0468dd9007e34940a28ccb019202540b68330807f0a1401f80c9028a332a01fcdfb1bb2101404a803f02e632540a18cca80a30e7c1d08c451a8608b463d8d170456337c1128005039602fc29885831a8900ee000834f1a6e00c40328ccb00d201d402d83a1073e0e3c6228d4300a200ec116822b02420a3c07b40698002019400b889b09660422032cd3707420e5462280651a5d)) (q (ReplayFast.packedGroup 3 0x34e43818ae9098200540278036800b003400480010166029c2f98007005210ac36d80170006002c1768b1d14ee1c0c00a820f0862001420a804500821d7a006c44f090a000c00080b31615002600080b30006015c0714003800202cc00680070052000c09280cc8007023c0458d8d08e100060038029001219d4001800f0026004400c831b198a006c2158001002e0074544892f151e29dc27580850ae6029469381e111e217d40418d8c803b0024000848515b615ac571401980422ba2009c00900222684242898a8023001c014800905da19d4007800d0bca00444c9847b13410046003802905da2c74008831b15d2) (ReplayFast.packedGroup 1 0x70052005c00080a7016617cc176842b0db6000c58e800b001200141c7801b08f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24419 : (runProg 6 (evenMask 217) (s24419,get4 s24419 0) p24419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h56 h64 h74 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s24419 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,(R Z5570 u93 93),Z910,Z910⟩,⟨(R u7 Z1986 7),Z6596,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z271,(R Z4950 u78 78),Z271,Z271⟩,⟨Z1129,Z5766,Z1129,Z1129⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z7000 u28 28) u92 92),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3566⟩,⟨⟨(R u74 Z482 74),(R (R Z5300 u56 56) u120 120),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1393,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1393,Z1393⟩,⟨(R Z2503 u108 108),(R Z7636 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3875⟩,⟨⟨(R u7 Z725 7),(R Z5460 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R (R Z6312 u28 28) u92 92),Z1757,Z1757⟩,(R Z2849 u56 56),(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4817 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1002 84),Z5610,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z2041 36),Z6688,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3352⟩,⟨⟨(R u71 Z321 71),(R Z4986 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5792 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2334,(R (R Z7322 u28 28) u92 92),Z2334,Z2334⟩,Z3614⟩,⟨⟨Z525,(R (R Z5349 u56 56) u120 120),Z525,Z525⟩,⟨Z1574,Z6024,Z1574,Z1574⟩,⟨(R Z2584 u58 58),(R (R (R Z7734 u28 28) u92 92) u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩,(R (R Z4038 u56 56) u120 120)⟩,⟨⟨Z772,(R (R Z5491 u56 56) u120 120),Z772,Z772⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6384,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u121 Z2955 121),(R Z4588 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R (R Z5640 u56 56) u120 120),Z1046,Z1046⟩,⟨(R u121 Z2119 121),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3425⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1232 u120 120),Z5817,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2413,Z7397,Z2413,Z2413⟩,Z3713⟩,⟨⟨(R u74 Z574 74),(R (R Z5405 u56 56) u120 120),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6100,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,(R (R Z7757 u28 28) u92 92),Z2646,Z2646⟩,(R (R Z4120 u78 78) u127 127)⟩,⟨⟨(R Z807 u78 78),(R Z5513 u93 93),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1885,Z6460,Z1885,Z1885⟩,(R u57 Z3020 57),(R (R Z4664 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4888 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u54 Z1089 54),(R Z5739 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u44 Z2198 44),(R Z6866 u99 99),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3498⟩,⟨⟨(R u71 Z370 71),Z5261,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u74 Z1322 74),(R (R Z5844 u56 56) u120 120),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2451 u127 127),(R (R Z7529 u28 28) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3818⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5428 u56 56) u93 93) u120 120),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u1 Z1677 1),Z6244,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u54 Z2723 54),(R Z7802 u99 99),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4340⟩,⟨⟨Z864,(R (R (R Z5548 u56 56) u93 93) u120 120),Z864,Z864⟩,⟨Z1928,(R (R Z6536 u28 28) u92 92),Z1928,Z1928⟩,(R Z3119 u92 92),(R (R (R Z4727 u56 56) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z941 u20 20),(R (R Z5577 u93 93) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1993 7),Z6620,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z295 u78 78),(R Z4961 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1139 7),(R (R Z5771 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R (R Z7178 u28 28) u92 92),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3572⟩,⟨⟨(R (R u74 Z489 74) u78 78),(R Z5308 u117 117),(R (R u74 Z489 74) u78 78),(R (R u74 Z489 74) u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5972,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,(R (R Z7650 u28 28) u92 92),Z2507,Z2507⟩,Z3883⟩,⟨⟨(R u71 Z740 71),Z5467,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1761 u100 100),Z6328,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2876 u120 120) u127 127),Z4440⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4824 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1009 84),(R (R Z5622 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2071,(R (R Z6754 u28 28) u92 92),Z2071,Z2071⟩,Z3373⟩,⟨⟨(R u71 Z326 71),(R (R Z4990 u78 78) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5796,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2346,Z7337,Z2346,Z2346⟩,Z3619⟩,⟨⟨Z538,(R (R Z5370 u56 56) u120 120),Z538,Z538⟩,⟨Z1585,Z6044,Z1585,Z1585⟩,⟨Z2602,(R (R Z7739 u28 28) u92 92),Z2602,Z2602⟩,(R Z4056 u78 78)⟩,⟨⟨Z780,(R Z5498 u127 127),Z780,Z780⟩,⟨(R u36 Z1831 36),Z6408,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z2959 121),(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4868,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1070 u93 93),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2126 121),(R (R Z6846 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445⟩,⟨⟨(R u7 Z342 7),Z5197,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z5822 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2425,(R (R (R Z7446 u28 28) u92 92) u99 99),Z2425,Z2425⟩,Z3739⟩,⟨⟨Z599,(R (R (R Z5412 u56 56) u117 117) u120 120),Z599,Z599⟩,⟨Z1641,Z6188,Z1641,Z1641⟩,⟨(R Z2665 u99 99),(R (R Z7767 u28 28) u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4240 u117 117)⟩,⟨⟨Z811,(R (R Z5517 u93 93) u117 117),Z811,Z811⟩,⟨Z1895,Z6476,Z1895,Z1895⟩,(R u57 Z3030 57),(R (R Z4681 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R Z5746 u127 127),Z1107,Z1107⟩,⟨(R (R Z2236 u99 99) u108 108),Z6901,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3505⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5266,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1358,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1358,Z1358⟩,⟨(R u44 Z2459 44),(R (R Z7578 u28 28) u92 92),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3835⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5434,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z6260,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2745 u61 61),(R Z7821 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4360 u56 56) u120 120)⟩,⟨⟨(R u84 Z892 84),(R (R Z5555 u93 93) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1957,(R (R Z6548 u28 28) u92 92),Z1957,Z1957⟩,(R u126 (R u121 Z3156 121) 126),(R Z4738 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4802,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z947 84),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2007 71),(R Z6644 u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3319⟩,⟨⟨(R u7 Z304 7),(R (R Z4966 u78 78) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z5777,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3591⟩,⟨⟨Z493,Z5314,Z493,Z493⟩,⟨(R u126 Z1544 126),Z5988,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),(R Z7672 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z3976 u78 78)⟩,⟨⟨(R u71 Z748 71),Z5473,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,Z6352,Z1791,Z1791⟩,(R u57 Z2947 57),(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5629 u56 56) u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6793,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3382⟩,⟨⟨(R u71 Z330 71),(R Z5031 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5804 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u126 Z2382 126),(R (R Z7357 u28 28) u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3649⟩,⟨⟨Z544,Z5380,Z544,Z544⟩,⟨(R (R Z1603 u93 93) u127 127),Z6060,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2611 u118 118),(R (R Z7746 u28 28) u92 92),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4072 u78 78)⟩,⟨⟨Z790,(R (R (R Z5503 u56 56) u117 117) u120 120),Z790,Z790⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6424 u99 99),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u121 Z2963 121),(R (R Z4640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4875 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5652 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6851,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u71 Z362 71),(R (R Z5219 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5831 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2431,Z7455,Z2431,Z2431⟩,Z3760⟩,⟨⟨Z618,(R Z5418 u93 93),Z618,Z618⟩,⟨(R Z1654 u92 92),Z6204,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u36 Z2674 36),(R Z7777 u99 99),(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4256⟩,⟨⟨(R u65 Z840 65),(R Z5534 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,(R (R Z6494 u28 28) u92 92),Z1902,Z1902⟩,(R u121 Z3047 121),(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4923 u78 78) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1114,Z1114⟩,⟨(R (R Z2240 u99 99) u108 108),Z6923,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3524⟩,⟨⟨(R u65 Z427 65),(R (R Z5274 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R (R Z5860 u56 56) u120 120),Z1384,Z1384⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7591 u28 28) u92 92),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3854⟩,⟨⟨(R u7 Z710 7),Z5438,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1723 36),Z6276,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7835,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4369 u93 93)⟩,⟨⟨(R u84 Z901 84),(R Z5560 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1968,(R (R Z6562 u28 28) u92 92),Z1968,Z1968⟩,(R u126 Z3200 126),(R (R (R Z4748 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,Z5601,Z969,Z969⟩,⟨(R u71 Z2019 71),Z6664,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3325⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R Z5786 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,(R (R Z7255 u28 28) u92 92),Z2310,Z2310⟩,Z3596⟩,⟨⟨Z518,(R Z5326 u127 127),Z518,Z518⟩,⟨Z1557,(R Z6004 u99 99),Z1557,Z1557⟩,⟨(R Z2556 u117 117),(R (R Z7695 u28 28) u92 92),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4014⟩,⟨⟨Z758,Z5483,Z758,Z758⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z6364 u28 28) u92 92),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u121 Z2951 121),(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4837 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5635 u56 56) u120 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u57 Z2095 57),(R (R Z6808 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388⟩,⟨⟨Z334,(R (R Z5041 u78 78) u127 127),Z334,Z334⟩,⟨(R u84 Z1219 84),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2401,Z7364,Z2401,Z2401⟩,Z3668⟩,⟨⟨(R u44 Z553 44),Z5395,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1614,(R Z6076 u99 99),Z1614,Z1614⟩,⟨Z2620,(R (R (R Z7751 u28 28) u92 92) u99 99),Z2620,Z2620⟩,(R (R (R Z4111 u56 56) u78 78) u120 120)⟩,⟨⟨Z803,(R Z5508 u127 127),Z803,Z803⟩,⟨(R u36 Z1841 36),Z6444,(R u36 Z1841 36),(R u36 Z1841 36)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4882 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 Z1080 54),(R (R Z5722 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2189,Z6858,Z2189,Z2189⟩,Z3472⟩,⟨⟨(R u71 Z366 71),(R (R Z5231 u93 93) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5837 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2440,(R (R Z7502 u28 28) u92 92),Z2440,Z2440⟩,Z3783⟩,⟨⟨Z625,(R Z5424 u93 93),Z625,Z625⟩,⟨(R Z1658 u92 92),Z6224,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u84 Z2701 84),Z7796,(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R (R Z4304 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u117 117),Z6512,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z3060 121),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4934 u56 56) u78 78) u120 120),Z267,Z267⟩,⟨(R Z1125 u118 118),Z5759,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u44 Z2245 44),(R (R (R Z6994 u28 28) u92 92) u99 99),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3548⟩,⟨⟨(R u74 Z470 74),(R (R Z5289 u56 56) u120 120),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R Z1389 u92 92),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2495,Z7597,Z2495,Z2495⟩,Z3861⟩,⟨⟨(R u7 Z719 7),(R Z5442 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z6296,Z1744,Z1744⟩,Z2836,(R Z4390 u93 93)⟩,⟨⟨(R u84 Z905 84),(R Z5564 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1976 u118 118),(R Z6576 u99 99),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3209 126),Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4790,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z915,(R (R Z5571 u93 93) u127 127),Z915,Z915⟩,⟨(R u7 Z1987 7),Z6600,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z289,(R (R Z4951 u78 78) u127 127),Z289,Z289⟩,⟨(R u7 Z1132 7),(R Z5767 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2252 44),Z7001,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3568⟩,⟨⟨(R u74 Z486 74),Z5301,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1461,Z5956,Z1461,Z1461⟩,⟨Z2504,(R (R Z7643 u28 28) u92 92),Z2504,Z2504⟩,Z3880⟩,⟨⟨(R u71 Z733 71),(R (R Z5461 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z6316,Z1758,Z1758⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4818 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1003 84),(R (R Z5614 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u36 Z2048 36),Z6704,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3353⟩,⟨⟨(R u71 Z322 71),(R (R Z4987 u78 78) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5793 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2342,(R Z7325 u99 99),Z2342,Z2342⟩,Z3615⟩,⟨⟨Z526,Z5350,Z526,Z526⟩,⟨Z1577,Z6028,Z1577,Z1577⟩,⟨Z2589,(R (R Z7735 u28 28) u92 92),Z2589,Z2589⟩,Z4042⟩,⟨⟨Z774,Z5492,Z774,Z774⟩,⟨(R u36 Z1828 36),Z6392,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u121 Z2956 121),Z4590⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4864 u117 117),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1047,(R Z5642 u127 127),Z1047,Z1047⟩,⟨(R u121 Z2121 121),(R (R Z6842 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3427⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R Z5819 u117 117),Z1235,Z1235⟩,⟨Z2415,(R (R Z7413 u28 28) u92 92),Z2415,Z2415⟩,Z3733⟩,⟨⟨Z577,(R Z5407 u127 127),Z577,Z577⟩,⟨Z1634,Z6172,Z1634,Z1634⟩,⟨(R Z2660 u99 99),(R (R Z7761 u28 28) u92 92),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z4196⟩,⟨⟨(R Z808 u78 78),(R Z5514 u93 93),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1888,Z6464,Z1888,Z1888⟩,(R u57 Z3021 57),Z4668⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4891 u56 56) u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1103,(R (R Z5740 u56 56) u120 120),Z1103,Z1103⟩,⟨Z2207,(R Z6867 u99 99),Z2207,Z2207⟩,Z3500⟩,⟨⟨Z387,Z5262,Z387,Z387⟩,⟨(R Z1336 u92 92),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2452 u127 127),(R (R Z7530 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3823⟩,⟨⟨(R Z651 u93 93),(R Z5429 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1678 1),Z6248,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u54 Z2726 54),Z7806,(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z4344⟩,⟨⟨(R Z885 u20 20),(R Z5549 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1951,(R (R Z6538 u28 28) u92 92),Z1951,Z1951⟩,(R (R Z3120 u92 92) u108 108),(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4798 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1995 7),Z6628,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3306 126)⟩,⟨⟨Z296,(R (R Z4962 u78 78) u117 117),Z296,Z296⟩,⟨(R u7 Z1141 7),Z5772,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z7192 u28 28) u92 92),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3574⟩,⟨⟨(R u74 Z490 74),(R (R Z5309 u117 117) u127 127),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5976,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R (R Z7651 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3884⟩,⟨⟨(R u71 Z742 71),(R (R Z5470 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),Z6332,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2877 u117 117) u127 127),Z4443⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4825 u93 93) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1012 84),(R Z5624 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6761,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3375⟩,⟨⟨(R u71 Z327 71),(R Z5007 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R Z5798 u117 117),Z1182,Z1182⟩,⟨Z2347,(R (R Z7353 u28 28) u92 92),Z2347,Z2347⟩,Z3620⟩,⟨⟨Z540,Z5373,Z540,Z540⟩,⟨(R Z1600 u93 93),Z6048,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2607 u118 118),(R (R Z7740 u28 28) u92 92),(R Z2607 u118 118),(R Z2607 u118 118)⟩,(R Z4060 u78 78)⟩,⟨⟨Z782,(R Z5499 u117 117),Z782,Z782⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z6412 u28 28) u92 92),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R u121 Z2960 121),Z4632⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4869,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1072 u117 117),(R (R Z5649 u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2128 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3451⟩,⟨⟨(R u7 Z343 7),(R Z5204 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),(R (R Z5825 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2427,(R (R Z7448 u28 28) u92 92),Z2427,Z2427⟩,Z3741⟩,⟨⟨Z606,(R (R Z5415 u56 56) u120 120),Z606,Z606⟩,⟨Z1646,Z6192,Z1646,Z1646⟩,⟨Z2666,(R (R Z7768 u28 28) u92 92),Z2666,Z2666⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,Z6484,Z1897,Z1897⟩,(R u57 Z3031 57),(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4899 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1108,Z1108⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z6907 u28 28) u92 92),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3517⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5267 u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1361,(R Z5852 u127 127),Z1361,Z1361⟩,⟨(R u44 Z2461 44),(R (R Z7588 u28 28) u92 92),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3837⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5435,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z6264,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7824 u99 99),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4362⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5556 u56 56) u93 93) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1959,(R (R Z6550 u28 28) u92 92),Z1959,Z1959⟩,(R u126 Z3195 126),(R Z4742 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2012 71),(R Z6648 u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3320⟩,⟨⟨(R u7 Z305 7),(R (R Z4968 u78 78) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z5778 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2261 44),(R (R Z7251 u28 28) u92 92),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3593⟩,⟨⟨Z503,Z5319,Z503,Z503⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R Z5990 u28 28) u92 92),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u121 Z2542 121),Z7680,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3992⟩,⟨⟨(R u71 Z749 71),(R (R Z5478 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1819 36),Z6356,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4832,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1019 84),Z5630,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6799 u99 99),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3384⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),(R (R Z5808 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2386 126),(R (R Z7359 u28 28) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3656⟩,⟨⟨Z545,(R Z5381 u127 127),Z545,Z545⟩,⟨(R Z1604 u127 127),(R (R Z6062 u28 28) u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2612 u118 118),(R (R Z7747 u28 28) u92 92),(R Z2612 u118 118),(R Z2612 u118 118)⟩,(R Z4086 u78 78)⟩,⟨⟨Z791,(R (R Z5505 u117 117) u127 127),Z791,Z791⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6428,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u121 Z2964 121),Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R Z5714 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u74 Z2171 74),Z6853,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3469⟩,⟨⟨(R u71 Z363 71),(R Z5222 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2432,Z7456,Z2432,Z2432⟩,Z3762⟩,⟨⟨Z620,(R Z5421 u93 93),Z620,Z620⟩,⟨(R Z1655 u92 92),(R Z6208 u99 99),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u36 Z2680 36),(R Z7779 u99 99),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4263⟩,⟨⟨(R u65 Z843 65),(R Z5535 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1919,(R (R Z6496 u28 28) u92 92),Z1919,Z1919⟩,(R u121 Z3048 121),(R (R Z4700 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4924 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,Z5754,Z1116,Z1116⟩,⟨(R Z2241 u99 99),(R (R Z6961 u28 28) u92 92),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3545⟩,⟨⟨(R u65 Z428 65),Z5275,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1386,Z1386⟩,⟨Z2482,(R (R Z7592 u28 28) u92 92),Z2482,Z2482⟩,Z3858⟩,⟨⟨(R u7 Z713 7),(R Z5439 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1724 36),Z6284,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7848,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u84 Z902 84),(R Z5561 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1971 u118 118),(R (R Z6564 u28 28) u92 92),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3202 126),(R Z4749 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4812 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z997 84),(R (R Z5605 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2023 71),Z6672,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3326⟩,⟨⟨(R u71 Z318 71),(R Z4982 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7258 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3609⟩,⟨⟨Z519,(R Z5327 u93 93),Z519,Z519⟩,⟨Z1560,Z6008,Z1560,Z1560⟩,⟨Z2560,(R Z7716 u99 99),Z2560,Z2560⟩,Z4020⟩,⟨⟨Z761,(R (R Z5485 u56 56) u120 120),Z761,Z761⟩,⟨(R u36 Z1824 36),Z6368,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u121 Z2952 121),Z4548⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4856 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5636,Z1023,Z1023⟩,⟨(R u121 Z2112 121),Z6818,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3390⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),(R Z5812 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2402,Z7367,Z2402,Z2402⟩,Z3670⟩,⟨⟨(R u44 Z555 44),(R Z5396 u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R Z1627 u28 28) u30 30),Z6080,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2623,(R (R (R Z7752 u28 28) u92 92) u99 99),Z2623,Z2623⟩,(R (R (R Z4112 u56 56) u78 78) u120 120)⟩,⟨⟨Z804,(R Z5510 u93 93),Z804,Z804⟩,⟨Z1871,Z6448,Z1871,Z1871⟩,(R u126 (R u121 Z2998 121) 126),(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z5723,Z1082,Z1082⟩,⟨(R u44 Z2190 44),Z6860,(R u44 Z2190 44),(R u44 Z2190 44)⟩,Z3488⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R Z5840 u56 56) u120 120),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R Z2448 u127 127),(R (R (R Z7524 u28 28) u92 92) u99 99),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3787⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5425 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1659,Z6232,Z1659,Z1659⟩,⟨(R u84 Z2707 84),(R Z7798 u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4306⟩,⟨⟨(R u65 Z854 65),(R (R Z5541 u93 93) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1923 u117 117),Z6516,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R Z3069 u127 127),(R (R Z4720 u117 117) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z4937 u78 78),Z268,Z268⟩,⟨(R Z1126 u118 118),(R Z5760 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R Z6996 u28 28) u92 92),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3550⟩,⟨⟨(R u74 Z476 74),(R Z5294 u117 117),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R Z1390 u92 92),(R Z5868 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2500,Z7610,Z2500,Z2500⟩,Z3864⟩,⟨⟨(R u7 Z720 7),Z5455,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z6300,Z1746,Z1746⟩,Z2839,(R Z4392 u93 93)⟩,⟨⟨(R u84 Z906 84),(R (R Z5565 u93 93) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1977,Z6580,Z1977,Z1977⟩,(R u126 (R Z3210 u118 118) 126),(R (R Z4781 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4791,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5574 u56 56) u93 93) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1990 7),(R Z6604 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z292,(R (R Z4952 u78 78) u93 93),Z292,Z292⟩,⟨(R u7 Z1135 7),Z5768,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7020 u99 99),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3569⟩,⟨⟨(R (R u74 Z487 74) u78 78),(R (R Z5304 u56 56) u120 120),(R (R u74 Z487 74) u78 78),(R (R u74 Z487 74) u78 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5964,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2505 u108 108),(R (R (R Z7645 u28 28) u92 92) u99 99),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3881⟩,⟨⟨(R u71 Z736 71),(R Z5463 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1759 u100 100),Z6320,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4822 u93 93) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1006 84),Z5615,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2054 u56 56),Z6708,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3357⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5794,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2344,(R (R Z7333 u28 28) u92 92),Z2344,Z2344⟩,Z3616⟩,⟨⟨Z529,(R Z5351 u127 127),Z529,Z529⟩,⟨Z1578,Z6036,Z1578,Z1578⟩,⟨Z2590,(R (R Z7736 u28 28) u92 92),Z2590,Z2590⟩,(R Z4046 u127 127)⟩,⟨⟨Z777,(R Z5493 u127 127),Z777,Z777⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6400,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R u121 Z2957 121),(R (R Z4610 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R (R Z5644 u56 56) u120 120),Z1049,Z1049⟩,⟨(R u121 Z2123 121),(R (R Z6843 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3428⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R (R Z5820 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2418,(R (R Z7444 u28 28) u92 92),Z2418,Z2418⟩,Z3735⟩,⟨⟨(R u74 Z583 74),(R (R Z5409 u56 56) u120 120),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1635,Z6176,Z1635,Z1635⟩,⟨Z2661,(R (R Z7762 u28 28) u92 92),Z2661,Z2661⟩,Z4224⟩,⟨⟨Z809,(R Z5515 u93 93),Z809,Z809⟩,⟨Z1893,(R Z6468 u99 99),Z1893,Z1893⟩,(R u57 Z3022 57),(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4892,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1104,Z5741,Z1104,Z1104⟩,⟨Z2228,Z6875,Z2228,Z2228⟩,Z3501⟩,⟨⟨(R u1 Z398 1),(R Z5264 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5848 u117 117),Z1341,Z1341⟩,⟨(R Z2453 u127 127),Z7531,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3824⟩,⟨⟨Z654,(R (R Z5430 u93 93) u127 127),Z654,Z654⟩,⟨(R u65 Z1692 65),Z6252,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2729 54),Z7809,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R Z4356 u117 117)⟩,⟨⟨(R Z887 u20 20),(R (R Z5550 u93 93) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1954,(R (R (R Z6542 u28 28) u92 92) u99 99),Z1954,Z1954⟩,(R (R Z3121 u92 92) u108 108),(R Z4734 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4799 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R (R Z5580 u93 93) u127 127),Z943,Z943⟩,⟨(R u7 Z1996 7),(R Z6632 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z297 u78 78),(R Z4964 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1143 7),(R Z5773 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2258 44),(R (R Z7217 u28 28) u92 92),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3575⟩,⟨⟨(R (R u74 Z491 74) u78 78),(R (R Z5310 u56 56) u120 120),(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨(R u126 Z1539 126),Z5980,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2518 57),Z7652,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3885⟩,⟨⟨(R u71 Z745 71),Z5471,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1764 u100 100),Z6340,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z2940 57),Z4452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1015 84),Z5625,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z2078 u100 100),(R (R Z6769 u28 28) u92 92),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3376⟩,⟨⟨(R u71 Z328 71),(R Z5015 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),(R (R Z5799 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2377 126),(R (R (R Z7355 u28 28) u92 92) u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3644⟩,⟨⟨Z541,Z5375,Z541,Z541⟩,⟨(R (R Z1601 u93 93) u127 127),Z6052,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2608 u118 118),(R (R (R Z7741 u28 28) u92 92) u99 99),(R Z2608 u118 118),(R Z2608 u118 118)⟩,(R Z4064 u78 78)⟩,⟨⟨Z783,(R (R Z5500 u56 56) u120 120),Z783,Z783⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6416,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R u121 Z2961 121),(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4872 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5650 u56 56) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2131,Z6848,Z2131,Z2131⟩,Z3454⟩,⟨⟨(R u7 Z344 7),(R (R Z5205 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),(R Z5828 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2428,(R (R Z7450 u28 28) u92 92),Z2428,Z2428⟩,Z3754⟩,⟨⟨Z609,(R (R (R Z5416 u56 56) u120 120) u127 127),Z609,Z609⟩,⟨Z1652,(R (R Z6196 u28 28) u92 92),Z1652,Z1652⟩,⟨Z2668,(R Z7769 u99 99),Z2668,Z2668⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u1 Z817 1),(R Z5519 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,Z6488,Z1898,Z1898⟩,(R u57 Z3032 57),(R (R Z4684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4901 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,(R Z5748 u117 117),Z1110,Z1110⟩,⟨(R Z2238 u108 108),Z6919,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3519⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5268,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1363 u28 28),(R (R Z5854 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2463,(R (R Z7589 u28 28) u92 92),Z2463,Z2463⟩,Z3840⟩,⟨⟨Z705,Z5436,Z705,Z705⟩,⟨(R Z1706 u99 99),(R Z6268 u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7825 u99 99),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4364⟩,⟨⟨Z897,(R (R Z5558 u93 93) u127 127),Z897,Z897⟩,⟨Z1961,(R (R Z6552 u28 28) u92 92),Z1961,Z1961⟩,(R u126 Z3198 126),(R Z4744 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4807,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z950 84),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2013 71),(R Z6652 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3321⟩,⟨⟨(R u7 Z306 7),(R (R Z4971 u78 78) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R (R Z5780 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R (R Z7252 u28 28) u92 92),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3594⟩,⟨⟨Z514,(R (R Z5324 u56 56) u120 120),Z514,Z514⟩,⟨Z1553,(R (R Z5992 u28 28) u92 92),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R (R (R Z7690 u28 28) u92 92) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z3996 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z5480 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6360,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u121 Z2949 121),Z4464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5631 u127 127),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2083,Z6800,Z2083,Z2083⟩,Z3385⟩,⟨⟨(R u71 Z332 71),(R Z5037 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,Z5809,Z1210,Z1210⟩,⟨(R u126 Z2388 126),(R (R Z7360 u28 28) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3658⟩,⟨⟨Z546,(R (R Z5387 u56 56) u120 120),Z546,Z546⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z6064 u28 28) u92 92),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2613,(R (R (R Z7748 u28 28) u92 92) u99 99),Z2613,Z2613⟩,(R Z4092 u78 78)⟩,⟨⟨Z794,(R (R Z5506 u56 56) u120 120),Z794,Z794⟩,⟨(R u36 Z1837 36),Z6432,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4880 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5715,Z1077,Z1077⟩,⟨(R u74 Z2180 74),Z6854,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3470⟩,⟨⟨(R u71 Z364 71),(R Z5224 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1282 u93 93),(R (R Z5835 u56 56) u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2434,Z7458,Z2434,Z2434⟩,Z3763⟩,⟨⟨Z621,(R Z5422 u93 93),Z621,Z621⟩,⟨Z1656,Z6212,Z1656,Z1656⟩,⟨Z2694,(R Z7780 u99 99),Z2694,Z2694⟩,Z4284⟩,⟨⟨(R u65 Z845 65),(R Z5537 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u117 117),Z6500,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z3058 121),Z4704⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4930 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R Z5757 u117 117),Z1119,Z1119⟩,⟨(R u44 Z2243 44),Z6965,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3546⟩,⟨⟨(R u65 Z431 65),(R Z5281 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1387,Z1387⟩,⟨Z2488,(R (R Z7595 u28 28) u92 92),Z2488,Z2488⟩,Z3859⟩,⟨⟨(R u7 Z714 7),(R (R Z5440 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1726 36),Z6288,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4372 u93 93)⟩,⟨⟨(R u84 Z903 84),(R (R Z5562 u93 93) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1974 u118 118),(R (R Z6568 u28 28) u92 92),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3203 126),(R (R Z4750 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4813 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z999 84),Z5608,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2024 u99 99),Z6680,(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3333⟩,⟨⟨(R u71 Z319 71),(R Z4983 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5788 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7262,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3610⟩,⟨⟨Z522,(R (R (R Z5337 u56 56) u93 93) u120 120),Z522,Z522⟩,⟨Z1566,Z6012,Z1566,Z1566⟩,⟨(R u54 Z2567 54),(R Z7717 u99 99),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z4024⟩,⟨⟨Z770,Z5486,Z770,Z770⟩,⟨(R u36 Z1825 36),(R Z6376 u99 99),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2953 121),Z4582⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4857,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1032,(R Z5637 u127 127),Z1032,Z1032⟩,⟨(R u121 Z2115 121),(R (R Z6839 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3422⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R (R Z5814 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2404,Z7369,Z2404,Z2404⟩,Z3689⟩,⟨⟨(R u44 Z564 44),(R (R Z5400 u56 56) u120 120),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6084,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R (R (R Z7753 u28 28) u92 92) u99 99),Z2632,Z2632⟩,(R Z4116 u78 78)⟩,⟨⟨(R Z805 u78 78),(R Z5511 u93 93),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1876,Z6452,Z1876,Z1876⟩,Z3018,(R (R Z4662 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z4886 u56 56) u120 120),Z141,Z141⟩,⟨(R u54 Z1086 54),(R (R Z5729 u56 56) u120 120),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u44 Z2194 44),Z6861,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3489⟩,⟨⟨(R u71 Z368 71),Z5240,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5841,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2449,(R (R Z7525 u28 28) u92 92),Z2449,Z2449⟩,Z3789⟩,⟨⟨(R Z647 u78 78),(R Z5426 u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1666 1),Z6236,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7800 u99 99),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z4320⟩,⟨⟨(R u65 Z856 65),(R Z5542 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z6524,Z1924,Z1924⟩,Z3071,(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨⟨Z269,(R Z4942 u78 78),Z269,Z269⟩,⟨(R Z1127 u118 118),Z5762,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u44 Z2248 44),(R (R Z6998 u28 28) u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3563⟩,⟨⟨(R u74 Z480 74),Z5296,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R Z1391 u92 92),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2501 u108 108),(R Z7616 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3866⟩,⟨⟨(R u7 Z722 7),Z5456,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z6304,Z1755,Z1755⟩,Z2840,(R Z4396 u93 93)⟩,⟨⟨Z908,(R (R Z5568 u93 93) u117 117),Z908,Z908⟩,⟨(R u7 Z1981 7),Z6584,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3231,Z4782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R (R Z5576 u93 93) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),Z6612,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z294 u78 78),(R Z4953 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1137 7),(R Z5770 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2254 44),Z7029,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3570⟩,⟨⟨(R (R u74 Z488 74) u78 78),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5968,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2506 u108 108),(R (R Z7647 u28 28) u92 92),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3882⟩,⟨⟨(R u71 Z739 71),Z5466,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1760 u100 100),(R Z6324 u99 99),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4823 u56 56) u93 93) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1008 84),(R Z5616 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2058,Z6712,Z2058,Z2058⟩,Z3372⟩,⟨⟨(R u71 Z325 71),(R Z4989 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5795 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2345,Z7334,Z2345,Z2345⟩,Z3618⟩,⟨⟨Z535,(R Z5369 u117 117),Z535,Z535⟩,⟨Z1584,Z6040,Z1584,Z1584⟩,⟨Z2596,(R (R Z7738 u28 28) u92 92),Z2596,Z2596⟩,(R Z4048 u127 127)⟩,⟨⟨Z779,(R (R Z5496 u56 56) u120 120),Z779,Z779⟩,⟨(R u36 Z1830 36),Z6404,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u121 Z2958 121),Z4614⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4867 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1050,(R Z5646 u127 127),Z1050,Z1050⟩,⟨(R u121 Z2125 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3443⟩,⟨⟨(R u7 Z341 7),(R (R Z5056 u78 78) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5821,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2423,(R (R Z7445 u28 28) u92 92),Z2423,Z2423⟩,Z3737⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5411 u127 127),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1640,Z6184,Z1640,Z1640⟩,⟨(R Z2663 u99 99),(R (R Z7766 u28 28) u92 92),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z4236⟩,⟨⟨(R Z810 u78 78),(R Z5516 u93 93),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1894,Z6472,Z1894,Z1894⟩,(R u57 Z3029 57),(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4895 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5744 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2234,Z6876,Z2234,Z2234⟩,Z3503⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5265 u56 56) u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1355,(R (R Z5850 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2454,(R Z7551 u99 99),Z2454,Z2454⟩,Z3830⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5433,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z6256 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z7817,Z2735,Z2735⟩,(R (R Z4359 u56 56) u120 120)⟩,⟨⟨(R u84 Z891 84),(R Z5551 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1955,(R (R (R Z6544 u28 28) u92 92) u99 99),Z1955,Z1955⟩,(R (R Z3123 u92 92) u108 108),(R Z4735 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z945 84),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1997 7),(R Z6636 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3318⟩,⟨⟨(R Z298 u78 78),(R (R Z4965 u78 78) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1145 7),(R (R Z5776 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R (R Z7248 u28 28) u92 92),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3589⟩,⟨⟨(R (R u74 Z492 74) u78 78),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R u74 Z492 74) u78 78),(R (R u74 Z492 74) u78 78)⟩,⟨(R u126 Z1541 126),Z5984,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),(R Z7671 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3886⟩,⟨⟨(R u71 Z746 71),(R Z5472 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1773 36),Z6348,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z2941 57),(R Z4456 u117 117)⟩⟩,⟨⟨⟨Z35,Z4829,Z35,Z35⟩,⟨(R (R u84 Z1017 84) u92 92),Z5626,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z6783 u28 28) u92 92),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3378⟩,⟨⟨(R u71 Z329 71),(R (R Z5020 u78 78) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5800,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u126 Z2380 126),(R (R Z7356 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3645⟩,⟨⟨Z543,(R (R Z5379 u56 56) u120 120),Z543,Z543⟩,⟨(R (R Z1602 u93 93) u127 127),Z6056,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2610,(R (R Z7743 u28 28) u92 92),Z2610,Z2610⟩,(R Z4071 u78 78)⟩,⟨⟨Z784,(R Z5502 u127 127),Z784,Z784⟩,⟨(R u36 Z1834 36),Z6420,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u121 Z2962 121),(R (R Z4639 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2136,(R Z6849 u99 99),Z2136,Z2136⟩,Z3456⟩,⟨⟨(R u71 Z361 71),(R Z5218 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),(R (R Z5829 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2429,(R (R Z7451 u28 28) u92 92),Z2429,Z2429⟩,Z3756⟩,⟨⟨Z615,(R Z5417 u127 127),Z615,Z615⟩,⟨(R Z1653 u92 92),Z6200,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u36 Z2669 36),Z7771,(R u36 Z2669 36),(R u36 Z2669 36)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z5520 u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,Z6492,Z1899,Z1899⟩,(R u121 Z3046 121),(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R (R Z5750 u56 56) u120 120),Z1113,Z1113⟩,⟨(R (R Z2239 u99 99) u108 108),Z6920,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3521⟩,⟨⟨(R u65 Z424 65),(R Z5273 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2472 44),(R (R (R Z7590 u28 28) u92 92) u99 99),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3841⟩,⟨⟨(R u7 Z707 7),Z5437,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z6272,Z1712,Z1712⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7832 u99 99),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4368 u127 127)⟩,⟨⟨Z899,(R Z5559 u93 93),Z899,Z899⟩,⟨Z1963,(R (R Z6560 u28 28) u92 92),Z1963,Z1963⟩,(R u126 Z3199 126),(R Z4746 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4810 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R (R Z5586 u93 93) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2018 71),Z6656,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3322⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2295,(R (R Z7254 u28 28) u92 92),Z2295,Z2295⟩,Z3595⟩,⟨⟨Z515,Z5325,Z515,Z515⟩,⟨Z1554,Z5996,Z1554,Z1554⟩,⟨(R u121 Z2548 121),(R (R Z7692 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4010⟩,⟨⟨Z754,Z5481,Z754,Z754⟩,⟨(R u36 Z1822 36),(R (R Z6362 u28 28) u92 92),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2950 121),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4835 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5633,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u57 Z2089 57),Z6805,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3386⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1213 84),(R Z5810 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 Z2391 126),(R (R Z7361 u28 28) u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3663⟩,⟨⟨Z551,(R (R Z5394 u56 56) u120 120),Z551,Z551⟩,⟨Z1606,Z6068,Z1606,Z1606⟩,⟨Z2619,(R (R (R Z7749 u28 28) u92 92) u99 99),Z2619,Z2619⟩,(R Z4104 u78 78)⟩,⟨⟨Z801,(R (R (R Z5507 u56 56) u120 120) u127 127),Z801,Z801⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6440,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z5717,Z1079,Z1079⟩,⟨(R Z2183 u108 108),(R Z6856 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3471⟩,⟨⟨(R u71 Z365 71),(R Z5227 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1288,Z1288⟩,⟨Z2438,(R (R Z7491 u28 28) u92 92),Z2438,Z2438⟩,Z3780⟩,⟨⟨Z623,(R Z5423 u93 93),Z623,Z623⟩,⟨(R Z1657 u92 92),Z6216,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u84 Z2696 84),Z7788,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R (R Z4303 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),(R (R Z5538 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u117 117),(R Z6508 u99 99),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z3059 121),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z4933 u78 78) u117 117),Z247,Z247⟩,⟨(R Z1124 u118 118),(R (R Z5758 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z6992 u28 28) u92 92),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3547⟩,⟨⟨(R u74 Z469 74),(R (R Z5282 u56 56) u120 120),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R Z1388 u92 92),(R (R Z5866 u56 56) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2489,(R (R Z7596 u28 28) u92 92),Z2489,Z2489⟩,Z3860⟩,⟨⟨(R u7 Z716 7),Z5441,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z6292,Z1743,Z1743⟩,Z2825,(R Z4386 u93 93)⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1975 u118 118),Z6572,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3206 126),Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4816 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1000 84),Z5609,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2030,Z6684,Z2030,Z2030⟩,Z3351⟩,⟨⟨(R u71 Z320 71),(R Z4985 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5790,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7298,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z523,Z5344,Z523,Z523⟩,⟨Z1569,Z6020,Z1569,Z1569⟩,⟨(R u54 Z2579 54),Z7725,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z4030⟩,⟨⟨Z771,(R Z5487 u127 127),Z771,Z771⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6380,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u121 Z2954 121),(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,Z5638,Z1044,Z1044⟩,⟨(R u121 Z2117 121),(R (R Z6840 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3424⟩,⟨⟨(R u7 Z337 7),(R (R Z5050 u78 78) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2407,Z7387,Z2407,Z2407⟩,Z3708⟩,⟨⟨(R u74 Z573 74),Z5401,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6092,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2634,(R (R Z7754 u28 28) u92 92),Z2634,Z2634⟩,(R (R Z4119 u78 78) u127 127)⟩,⟨⟨(R Z806 u78 78),(R Z5512 u93 93),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1879,(R (R Z6456 u28 28) u92 92),Z1879,Z1879⟩,(R u57 Z3019 57),(R (R Z4663 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4887,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,(R Z5731 u127 127),Z1088,Z1088⟩,⟨(R u44 Z2196 44),(R Z6864 u99 99),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3491⟩,⟨⟨(R u71 Z369 71),(R (R Z5244 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z5842 u127 127),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R Z2450 u127 127),(R (R Z7526 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3806⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5427 u93 93) u117 117),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u1 Z1672 1),Z6240,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2722 54),(R Z7801 u99 99),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4332⟩,⟨⟨Z859,(R Z5545 u93 93),Z859,Z859⟩,⟨(R u54 Z1927 54),Z6532,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4724 u56 56) u120 120)⟩⟩,⟨⟨⟨Z270,(R (R (R Z4949 u56 56) u78 78) u120 120),Z270,Z270⟩,⟨(R Z1128 u118 118),(R (R Z5765 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R (R Z6999 u28 28) u92 92),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3564⟩,⟨⟨(R u74 Z481 74),(R Z5299 u117 117),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R Z1392 u92 92),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2502 u108 108),Z7625,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3868⟩,⟨⟨(R u7 Z723 7),Z5459,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z6308,Z1756,Z1756⟩,(R Z2848 u56 56),(R (R (R Z4411 u56 56) u93 93) u120 120)⟩,⟨⟨Z909,(R (R (R Z5569 u56 56) u93 93) u120 120),Z909,Z909⟩,⟨(R u7 Z1984 7),Z6592,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3232 u61 61) u64 64),Z4788⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24419 ok24419)
