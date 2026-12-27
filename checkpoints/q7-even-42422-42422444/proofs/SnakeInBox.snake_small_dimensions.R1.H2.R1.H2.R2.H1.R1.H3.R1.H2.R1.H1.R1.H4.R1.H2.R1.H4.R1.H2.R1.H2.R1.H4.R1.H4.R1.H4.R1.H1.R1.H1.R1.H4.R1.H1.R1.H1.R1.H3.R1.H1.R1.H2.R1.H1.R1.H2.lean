import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s31014 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571943768088) (lf 8781623061066245931070) (lf 90117)) (node (lf 2886000675) (lf 8412724189696705167388) (lf 2886000675) (lf 2886000675)) (node (lf 581641) (lf 8634031101774372962380) (lf 581641) (lf 581641)) (node (lf 9224444023324234498250) (lf 1130522266477199422) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 352267) (lf 1008918475777507404) (lf 352267) (lf 352267)) (node (lf 10994736881380184383498) (lf 131948912230444) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 794703) (lf 9150639022727563657306) (lf 794703) (lf 794703)) (node (lf 2007221) (lf 6125057697579801018376) (lf 2007221) (lf 2007221))) (node (node (lf 46730922074117) (lf 8633886957998994522136) (lf 46730922074117) (lf 46730922074117)) (node (lf 1499191) (lf 981883680853770292) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 134702523580428) (lf 8120967257) (lf 8120967257)) (node (lf 3293453) (lf 828753600833699860) (lf 3293453) (lf 3293453))) (node (node (lf 972861642219094152) (lf 954848888547016732) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691372703) (lf 954875276826345530) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 1103473179177041956) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 891817184522125344) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 85770967695388) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 981883680853491756) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509478091) (lf 1053958868151484500) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574823) (lf 1103512765085892696) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918820095555379338) (lf 1026943869403299936) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879702695) (lf 1117019159478976556) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 9150666050922397696102) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 7305703361494888349704) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 1080947480969297944) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 100061329965110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 1130500273425743892) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 882787994900365334) (lf 3162395) (lf 3162395))) (node (node (lf 981871590655615114) (lf 8855247889082935050268) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953518256) (lf 1008926169741606970) (lf 12953518256) (lf 12953518256)) (node (lf 195719848542276) (lf 1130534359360454692) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375461) (lf 7969885242734605287460) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483134469) (lf 9329164332) (lf 2483134469) (lf 2483134469)) (node (lf 1324114369164140550) (lf 112155286781996) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 5167947789) (lf 9150639019429028773972) (lf 5167947789) (lf 5167947789)) (node (lf 1076488969238724782) (lf 6051198663690790535176) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433759) (lf 131950456062064) (lf 1433759) (lf 1433759)) (node (lf 167133284139057) (lf 8855256909476329340980) (lf 167133284139057) (lf 167133284139057)) (node (lf 9003002018649834406036) (lf 1130493675550572552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438225983) (lf 8191237149027105013768) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84022336846697872777953286) (lf 8412670144302153367576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622837) (lf 8855301946572114755638) (lf 16711622837) (lf 16711622837)) (node (lf 14832803997) (lf 1130507970141470742) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 7305766419586253045782) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 954848888547131420) (lf 1302559) (lf 1302559)) (node (lf 5704884293) (lf 136347898544186) (lf 5704884293) (lf 5704884293)) (node (lf 13208400242012121219142) (lf 138001058709546) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408241) (lf 972878685991010346) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1105927) (lf 100064618856502) (lf 1105927) (lf 1105927)) (node (lf 1368201) (lf 1035933474257109036) (lf 1368201) (lf 1368201)) (node (lf 647239) (lf 1080990361923141718) (lf 647239) (lf 647239)) (node (lf 2007251) (lf 7305586267904576503816) (lf 2007251) (lf 2007251))) (node (node (lf 3422773267) (lf 83568655433752) (lf 3422773267) (lf 3422773267)) (node (lf 12148170915) (lf 8043645206227906461748) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1130514566271811592) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 7969759128750899150860) (lf 3416479) (lf 3416479))) (node (node (lf 48929945346057) (lf 8855446045267516456984) (lf 48929945346057) (lf 48929945346057)) (node (lf 532525) (lf 9150639002936354357302) (lf 532525) (lf 532525)) (node (lf 1008928926708908190) (lf 1130522264061280282) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162439) (lf 1071957876719599642) (lf 3162439) (lf 3162439))) (node (node (lf 14966841503) (lf 918820091662532636) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 8265123235300205346880) (lf 1630279) (lf 1630279)) (node (lf 1974503) (lf 1130525564072607792) (lf 1974503) (lf 1974503)) (node (lf 3187075) (lf 999906881764573252) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 1026904286984699928) (lf 8781560015069509140550) (lf 286731)) (node (lf 11476967587) (lf 8855464061865049227292) (lf 11476967587) (lf 11476967587)) (node (lf 5973254153) (lf 1117004865827684428) (lf 5973254153) (lf 5973254153)) (node (lf 9224444022773874507946) (lf 1130512371275055172) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1400971) (lf 1008922873824018516) (lf 1400971) (lf 1400971)) (node (lf 1053937981793255562) (lf 1117012562409111596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7584096333) (lf 9150612004428334268512) (lf 7584096333) (lf 7584096333)) (node (lf 8121147479) (lf 7231862342004387381256) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 7084369463003828371480) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578646) (lf 1080962874132316212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930389) (lf 1130512367516958732) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 882806691967041556) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 1053928081825562652) (lf 1269787) (lf 1269787)) (node (lf 105565935485086) (lf 1080976068271767610) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181459491) (lf 134702523777060) (lf 7181459491) (lf 7181459491)) (node (lf 3408215) (lf 999907975236206624) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335435) (lf 3892674571) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 1053941275965161516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416439491) (lf 8855419056655101018196) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076833871) (lf 5534653800828964536328) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1216014782356865030) (lf 1117015861950873696) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 12819226795) (lf 128651317035052) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522515988) (lf 1117021358905032810) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 25233924184) (lf 909828288926007304) (lf 25233924184) (lf 25233924184))) (node (node (lf 6641530511650192507012) (lf 864774697110732824) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 1035927976698921014) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 1130514567077117972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178785) (lf 828753600967917590) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 7822239228152575868956) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644359235) (lf 119855223881786) (lf 6644359235) (lf 6644359235)) (node (lf 195719848296484) (lf 138001058676774) (lf 195719848296484) (lf 195719848296484)) (node (lf 3506533) (lf 855785095410728998) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630814725) (lf 98965375107124) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 123151745237036) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 1035947767908483158) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 7231790284410349322248) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 7084252369413516525592) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 954862082686664756) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721031) (lf 1130496974085505032) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884026638398) (lf 8191246156226359771144) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100615985504407) (lf 9150539907251877609496) (lf 100615985504407) (lf 100615985504407)) (node (lf 136902151184537) (lf 8855392018564662329398) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825498701915) (lf 1130525562327777302) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 7969876227838769135638) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 1026906483658801180) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 8265096213702441074752) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007367) (lf 1130514568553513002) (lf 15504007367) (lf 15504007367)) (node (lf 3359091) (lf 8781505956480817807402) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 128649974464519) (lf 581639) (lf 581639)) (node (lf 12416491657) (lf 105561572507692) (lf 12416491657) (lf 12416491657)) (node (lf 6375989323) (lf 128651317035094) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 828747002958528520) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 1035911484024389656) (lf 12013707411) (lf 12013707411)) (node (lf 819754100241744018) (lf 8855301945472603127860) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106603545) (lf 1130525561388253192) (lf 48934106603545) (lf 48934106603545)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567))) (node (node (lf 10330573011789929414664) (lf 8855464059666025971736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 368669) (lf 1116992771602710582) (lf 368669) (lf 368669)) (node (lf 6510338137) (lf 137999849668640) (lf 6510338137) (lf 6510338137)) (node (lf 3457353) (lf 101166075904032) (lf 3457353) (lf 3457353))) (node (node (lf 53328528777241) (lf 8486457122796149047324) (lf 53328528777241) (lf 53328528777241)) (node (lf 6912860231) (lf 981890280339488832) (lf 6912860231) (lf 6912860231)) (node (lf 2040037) (lf 134703329247300) (lf 2040037) (lf 2040037)) (node (lf 3383707) (lf 999907981276201030) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 1053925884748972056) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 1080949680932519964) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 1008918475173527628) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177957) (lf 1103492972668338246) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652997285959254020) (lf 123154362794070) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941055131685) (lf 123153758814252) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 9150666047623862812768) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 7231871349203642138632) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670547) (lf 8486322012608304431128) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841255) (lf 9150593965840568942644) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007636) (lf 1130534357749841932) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195157) (lf 7305793440084505690132) (lf 3195157) (lf 3195157))) (node (node (lf 85231410240267290920763402) (lf 810733698726395932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592305) (lf 1053958868151468090) (lf 4362592305) (lf 4362592305)) (node (lf 15369789603) (lf 1130511269615927332) (lf 15369789603) (lf 15369789603)) (node (lf 3473755) (lf 7969759141945038684196) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 119852807585799) (lf 1597603) (lf 1597603)) (node (lf 12148056197) (lf 100059450884140) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 1008922873220038740) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090855) (lf 828739306377019400) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433745) (lf 1053968763756265479) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 819754092120686644) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 1103463281693196296) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056427) (lf 7231979435594699227144) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957683957892) (lf 9150449835259330035736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184567) (lf 100064014319670) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 137998775877654) (lf 15101305051) (lf 15101305051)) (node (lf 3178789) (lf 7453250300183650320406) (lf 3178789) (lf 3178789))) (node (node (lf 18143888187405) (lf 8412535038512355262492) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 125352782102586) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 1130512369261789222) (lf 15369543845) (lf 15369543845)) (node (lf 3457383) (lf 972878685722574886) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221568645) (lf 1080962875676033076) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 131948912001068) (lf 12416508069) (lf 12416508069)) (node (lf 1062970472097464516) (lf 1035951066443415638) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974947) (lf 8191020976244990836744) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 8486204919017992585240) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1026919677798334516) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 138001058430984) (lf 47834326425623) (lf 47834326425623)) (node (lf 3219847) (lf 6272586616372495335436) (lf 3219847) (lf 3219847))) (node (node (lf 819742003801809030) (lf 1080947480969527320) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4228341787) (lf 100064014549046) (lf 4228341787) (lf 4228341787)) (node (lf 105784551419033653416149022) (lf 1130494776270176282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260721) (lf 891797393312579610) (lf 3260721) (lf 3260721))) (node (node (lf 4228112407) (lf 1116978477548388380) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 8855392024062220468288) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 134702523875376) (lf 16577781959) (lf 16577781959)) (node (lf 3252619) (lf 7969876242132420296752) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 981890277923356679) (lf 1630343) (lf 1630343)) (node (lf 1515697) (lf 1026937269984591916) (lf 1515697) (lf 1515697)) (node (lf 7449862223) (lf 8634085152666482901082) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 747672307484590088) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 83571339788312) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 954862082821095476) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901719) (lf 1130488178260787212) (lf 8120901719) (lf 8120901719)) (node (lf 3227913) (lf 828744804740546580) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507029) (lf 9150666008041444212760) (lf 119307280507029) (lf 119307280507029)) (node (lf 69823350956087) (lf 981890277923356730) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457315872) (lf 16845832224) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244363) (lf 891806189405683744) (lf 3244363) (lf 3244363))) (node (node (lf 10625756950164884652056) (lf 1008892084881113116) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1035941177349128326) (lf 1026926276613275712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 134704671424600) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506559) (lf 1071975470918910040) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 83571944439832) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 864790088797028396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 1080976069211586636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1130534361642156102) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 9060728918) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 1117018059967332396) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 1080989263351119972) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 7010528434717234380808) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525703317) (lf 864774695634288664) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505322647) (lf 1116991672091082804) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354476007576) (lf 1103472078591655956) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227927) (lf 8781541973183208931348) (lf 3227927) (lf 3227927))) (node (node (lf 120407194837147) (lf 8264952078723155656732) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624272048) (lf 125351037157434) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772442819) (lf 1103500666968145956) (lf 15772442819) (lf 15772442819)) (node (lf 3342687) (lf 1071957877390688292) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 131950455947308) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682161262724) (lf 1053942375476805676) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058124478159274122) (lf 8855473099850629562452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080995317913796814) (lf 8190984947447971807240) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695883) (lf 1080992562489983082) (lf 1695883) (lf 1695883)) (node (lf 167130062790700) (lf 819754093999734836) (lf 167130062790700) (lf 167130062790700)) (node (lf 121510599237781) (lf 1130488177992351752) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007277) (lf 8781505937789120135176) (lf 2007277) (lf 2007277))) (node (node (lf 47830433718291) (lf 8855355973274968883224) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953526453) (lf 8043645207327418089526) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 1130496975025029142) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 909828289865531414) (lf 3211559) (lf 3211559))) (node (node (lf 120956816408724) (lf 9150404801462079504412) (lf 120956816408724) (lf 120956816408724)) (node (lf 8338874188302428700867) (lf 1080992560946430010) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 1130525563401519142) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457387) (lf 7969885243834116915238) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074183301) (lf 981884783653765174) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 954868679756480556) (lf 11879637129) (lf 11879637129)) (node (lf 8707854107422429315212) (lf 123153758814294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1666396739890462770) (lf 6124994647185017716744) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5570207763) (lf 810731499300421656) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 1116991671687921716) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1130511267736879112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 891789696731185164) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 8412697165899917639704) (lf 13745439023113) (lf 13745439023113)) (node (lf 483381) (lf 1026920779055136822) (lf 483381) (lf 483381)) (node (lf 123710025195679) (lf 1130507970409906202) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522871) (lf 882806692369694746) (lf 3522871) (lf 3522871))) (node (node (lf 12819095707) (lf 8633941003393546321948) (lf 12819095707) (lf 12819095707)) (node (lf 954875284410613892) (lf 1035933474257289280) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175128805) (lf 1103490772168654896) (lf 16175128805) (lf 16175128805)) (node (lf 3449251) (lf 1071961177267748926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10268844169) (lf 1116998269764829248) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 119852807929900) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 8634112174264247173210) (lf 14966972615) (lf 14966972615)) (node (lf 9224480056518695862450) (lf 891787497707929608) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46730922074131) (lf 810731501582188568) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098979476296319124) (lf 8634031088580233429044) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769429) (lf 1103473177566429196) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 101165002129428) (lf 3178765) (lf 3178765))) (node (node (lf 119307280490633) (lf 819740897712635932) (lf 119307280490633) (lf 119307280490633)) (node (lf 11732696719620923932702) (lf 1053947873035026490) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15101313244) (lf 138001997414432) (lf 15101313244) (lf 15101313244)) (node (lf 3244369) (lf 108863999754272) (lf 3244369) (lf 3244369))) (node (node (lf 1335331) (lf 1080949679992782876) (lf 1335331) (lf 1335331)) (node (lf 581701) (lf 8855491103254022799424) (lf 581701) (lf 581701)) (node (lf 1630361895557480490) (lf 1130511271360757822) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 123154362793995) (lf 7969885257028256448574) (lf 123154362793995) (lf 123154362793995)))))) (node (node (node (node (node (lf 155653) (lf 918817895927611416) (lf 7969885260326791331908) (lf 155653)) (node (lf 3422871587) (lf 8486511165991677591580) (lf 3422871587) (lf 3422871587)) (node (lf 5973270537) (lf 8855392030659290234956) (lf 5973270537) (lf 5973270537)) (node (lf 9224444023324234498218) (lf 1130525565012131902) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 614411) (lf 1080976069815566412) (lf 614411) (lf 614411)) (node (lf 10994736881380117200906) (lf 136347495612460) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 925775) (lf 1053962168028708954) (lf 925775) (lf 925775)) (node (lf 2023543) (lf 6272631650169745866760) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 8855247886883911794712) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 1008905279020646452) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288921) (lf 138001058463756) (lf 6510288921) (lf 6510288921)) (node (lf 3326221) (lf 7305658332095684329492) (lf 3326221) (lf 3326221))) (node (node (lf 972878684850667668) (lf 85767678689308) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864796144030826654) (lf 981896874993221690) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806339) (lf 1130494776941264932) (lf 6778806339) (lf 6778806339)) (node (lf 3473749) (lf 891820483057057824) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335431) (lf 98959536521227) (lf 1335431) (lf 1335431)) (node (lf 55528357404677) (lf 1008905279020367916) (lf 55528357404677) (lf 55528357404677)) (node (lf 120410282221763) (lf 1080980466318360660) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856897103) (lf 1130534362850115672) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 918820095354028164) (lf 1035951068658057312) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12819243183) (lf 126452293746732) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 1117019159881777254) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161176) (lf 855785093397463048) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108525670533) (lf 1116976278525132824) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 981884780365168694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 1130507970007253012) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 891795194289324054) (lf 3195163) (lf 3195163))) (node (node (lf 981870491076804746) (lf 9150395794262824747036) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1597507) (lf 1035947767908483130) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 1130496976098770982) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391845) (lf 8191246171619522560036) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630618117) (lf 819754091852234759) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 116553870164012) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495237412451287052) (lf 1053958869493825620) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 6124985639985762959368) (lf 1974385) (lf 1974385))) (node (node (lf 1695903) (lf 136348771008632) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 819754096684089396) (lf 12953460911) (lf 12953460911)) (node (lf 9002984002601856041108) (lf 1103473177297993736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884563640414) (lf 8781532959386884407304) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84023517438318590189256710) (lf 8486457120597125791768) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136901614280857) (lf 9150449851752004452406) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832738461) (lf 1130511268676403222) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 7453340372176197894166) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 85767678803996) (lf 2214846491) (lf 2214846491)) (node (lf 6778626117) (lf 8265060184905422045248) (lf 6778626117) (lf 6778626117)) (node (lf 13208400242012121219110) (lf 1130507971483648042) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441009) (lf 7231979454286396899370) (lf 3441009) (lf 3441009)))) (node (node (node (lf 73735) (lf 112159514787898) (lf 73735) (lf 73735)) (node (lf 12416589989) (lf 1053947873035026476) (lf 12416589989) (lf 12416589989)) (node (lf 778319) (lf 126452293746774) (lf 778319) (lf 778319)) (node (lf 2007219) (lf 7453160220494521352200) (lf 2007219) (lf 2007219))) (node (node (lf 5570256915) (lf 981868287690637336) (lf 5570256915) (lf 5570256915)) (node (lf 12148170899) (lf 8265006135112823734324) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1103500665089097736) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 7969786150348663422988) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 9150593950447406153752) (lf 18143619751945) (lf 18143619751945)) (node (lf 532509) (lf 1053942376819408950) (lf 532509) (lf 532509)) (node (lf 123160269275294) (lf 1130525562596212762) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227975) (lf 7305793443383040573466) (lf 3227975) (lf 3227975))) (node (node (lf 999903581552459926) (lf 954848888681562140) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5839052867) (lf 8412697187890150195264) (lf 5839052867) (lf 5839052867)) (node (lf 2040039) (lf 1130534360165761072) (lf 2040039) (lf 2040039)) (node (lf 3219847) (lf 1071964475802632260) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 1026904287253135384) (lf 8191327255104513048646) (lf 548875)) (node (lf 12013838499) (lf 9150611967044938924060) (lf 12013838499) (lf 12013838499)) (node (lf 729097) (lf 8265123241897275113548) (lf 729097) (lf 729097)) (node (lf 16175177963) (lf 1103500669115629636) (lf 16175177963) (lf 16175177963))) (node (node (lf 1663115) (lf 1035944471588290644) (lf 1663115) (lf 1663115)) (node (lf 128654538793098) (lf 119855223881772) (lf 128654538793098) (lf 128654538793098)) (node (lf 925793) (lf 8855473106447699329120) (lf 925793) (lf 925793)) (node (lf 8121147447) (lf 7305649318299359805448) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657363) (lf 819738700836945944) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512780695877238806) (lf 98964502921268) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622493337) (lf 1130514566540247052) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260687) (lf 891813891221798932) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 1080949679992438812) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144030826654) (lf 116554004594746) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 138001058660388) (lf 15504023779) (lf 15504023779)) (node (lf 3424599) (lf 6272640672762163413028) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 9328607276) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 1080962874132037676) (lf 12148056227) (lf 12148056227)) (node (lf 129206509461699) (lf 8634085149367948017748) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826438324303) (lf 5682227753418909384712) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 1117015862219309152) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1117024657037197356) (lf 16040452267) (lf 16040452267)) (node (lf 12544182333624451366932) (lf 1117024657439916144) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130777) (lf 972878683709308936) (lf 16712130777) (lf 16712130777))) (node (node (lf 7822122132367603810436) (lf 8412580072309605793816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107974297) (lf 1053942375476838454) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029675162) (lf 1130525562193559572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211553) (lf 7305658333195195957270) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 819740899860201500) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 123153758814266) (lf 13356277955) (lf 13356277955)) (node (lf 15369789637) (lf 1130507971215212582) (lf 15369789637) (lf 15369789637)) (node (lf 3359079) (lf 882806693175001126) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9463472261) (lf 98965106901044) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 125351036928044) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871693) (lf 1080983764853276758) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194289) (lf 7305577260705321746440) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456909) (lf 7822122132363240767512) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 98961818337332) (lf 16174817457) (lf 16174817457)) (node (lf 52232775720983) (lf 1103478674856214536) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 8191327221019652587528) (lf 3162371) (lf 3162371))) (node (node (lf 6715326495144419672198) (lf 954846692342661144) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622809) (lf 9150539923744552026166) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 1130534358420930582) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 7969885235038023893014) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 1035913683047759900) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 8412670166292385923136) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 1130522265135022122) (lf 16577847527) (lf 16577847527)) (node (lf 3391859) (lf 855785096081817648) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122439) (lf 128649974464523) (lf 1122439) (lf 1122439)) (node (lf 1515685) (lf 112158642372652) (lf 1515685) (lf 1515685)) (node (lf 7449731147) (lf 131949851967574) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 7231817306008113594376) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 1053925882802307096) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 864790092957876276) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1103512759717183496) (lf 6510288983) (lf 6510288983)) (node (lf 3383707) (lf 972878683977744396) (lf 3383707) (lf 3383707))) (node (node (lf 10330573015638421454856) (lf 1026904286380720152) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564735) (lf 918839882200645690) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 138000118136864) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490121) (lf 891802890870751264) (lf 3490121) (lf 3490121))) (node (node (lf 53330676293661) (lf 8634031075386093895708) (lf 53330676293661) (lf 53330676293661)) (node (lf 6912925767) (lf 8412724209487914467392) (lf 6912925767) (lf 6912925767)) (node (lf 2040049) (lf 134703463465030) (lf 2040049) (lf 2040049)) (node (lf 3408255) (lf 1071965575314260038) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080947482513244184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1116978477951549468) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 9150611993433217990732) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177933) (lf 1130514570432561222) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887797112474035109892) (lf 123151745466379) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3288703019) (lf 1035953265466703916) (lf 3288703019) (lf 3288703019)) (node (lf 6107603027) (lf 1080987064327864416) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 7305658325498614562824) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 8855256894083166552088) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841239) (lf 1008905281033994292) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159866671256) (lf 1130485979774369812) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227925) (lf 7453376399873705295892) (lf 3227925) (lf 3227925))) (node (node (lf 85232590831888008332066826) (lf 7084360458003596869660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592289) (lf 1117009263874179130) (lf 4362592289) (lf 4362592289)) (node (lf 15772475619) (lf 1103490771363348516) (lf 15772475619) (lf 15772475619)) (node (lf 3490139) (lf 7969786163542802956324) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 119856096297004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 864791188308672556) (lf 15369412773) (lf 15369412773)) (node (lf 8634004080183119200394) (lf 8855464092651374805076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090799) (lf 7010393326728413020168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695889) (lf 1053968763756265483) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 7084369478396991160372) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 1130484879457419272) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056411) (lf 7305766411889671651336) (lf 2056411) (lf 2056411))) (node (node (lf 7822230220957885309060) (lf 864774699795087384) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639129) (lf 7527136373262611120182) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 1103472078725873686) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 7305703369191469744150) (lf 3195173) (lf 3195173))) (node (node (lf 2214830101) (lf 8486322014807327686684) (lf 2214830101) (lf 2214830101)) (node (lf 13624729795) (lf 1053968763756265530) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 1130514568285077542) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359083) (lf 999900283486847014) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000375941) (lf 98965107228724) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 136347495383084) (lf 11208532105) (lf 11208532105)) (node (lf 990904631520952460) (lf 1053965465221333078) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 8781316786604770230280) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 8633778871607937433624) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1035926877187293236) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1103486371437723656) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 828747003226963980) (lf 3227907) (lf 3227907))) (node (node (lf 819742003734659206) (lf 1116976278525362200) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959775259) (lf 981884782781349942) (lf 3959775259) (lf 3959775259)) (node (lf 105785658228184424664121374) (lf 1130496975293464602) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309873) (lf 828753601236353050) (lf 3309873) (lf 3309873))) (node (node (lf 6375596055) (lf 85770363158556) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 954868682575216704) (lf 125907840311429) (lf 125907840311429)) (node (lf 15503777959) (lf 138001058758704) (lf 15503777959) (lf 15503777959)) (node (lf 3375481) (lf 909831590682116158) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 1008911878707740736) (lf 1122313) (lf 1122313)) (node (lf 1450121) (lf 1053958868151468076) (lf 1450121) (lf 1450121)) (node (lf 13893198023) (lf 8855446081551400173658) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 792708304429383688) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 810731499703140376) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 8265096207105371308084) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401625) (lf 137998104789004) (lf 5973401625) (lf 5973401625)) (node (lf 3260681) (lf 7305586274501646270484) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462601) (lf 1080947481909264408) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705591) (lf 1008911876090232890) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212121) (lf 138001460477984) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391821) (lf 891809487940616224) (lf 3391821) (lf 3391821))) (node (node (lf 10625756967207516225564) (lf 1026906483659030556) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 126457193447558) (lf 8634112159970596012096) (lf 126457193447558) (lf 126457193447558)) (node (lf 58830516477995) (lf 138003206307928) (lf 58830516477995) (lf 58830516477995)) (node (lf 83571943604235) (lf 7305793463174249873470) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 1335429) (lf 83572212875288) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 918833285130780716) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 1117004866230616140) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 1130525565817438282) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 702640716170477700) (lf 1008926172358901850) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288703013) (lf 125352782102572) (lf 3288703013) (lf 3288703013)) (node (lf 14698586323) (lf 1117018060370149476) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 7231889363602151653384) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190661) (lf 954846689523875864) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 864791188308705334) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454554264) (lf 1130493676355878932) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3277079) (lf 828747003898052630) (lf 3277079) (lf 3277079))) (node (node (lf 120407060603027) (lf 8412526031313100505116) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272048) (lf 126450683002938) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772442787) (lf 1103503965503078436) (lf 15772442787) (lf 15772442787)) (node (lf 3440993) (lf 7305766427282834440228) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 136348502523948) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1080963973643681836) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 9150621005030519259220) (lf 1679437) (lf 1679437)) (node (lf 1080995317913796782) (lf 5534689829625983565832) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302663) (lf 1117021359777448042) (lf 1302663) (lf 1302663)) (node (lf 1369155863667154988) (lf 8412535051706494795828) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 119311307415701) (lf 134699301470216) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 7305793433487435923464) (lf 2007261) (lf 2007261))) (node (node (lf 30238650343447) (lf 954846689658306584) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288703129) (lf 8412580088802280210486) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 1130500273559961622) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 972878684648833046) (lf 3227943) (lf 3227943))) (node (node (lf 120956816408716) (lf 819740902544556060) (lf 120956816408716) (lf 120956816408716)) (node (lf 1613893) (lf 128651317035066) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 1103512761730449446) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244399) (lf 8191246172719034187814) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221666949) (lf 1053942377691824182) (lf 13221666949) (lf 13221666949)) (node (lf 1450151) (lf 105558888153132) (lf 1450151) (lf 1450151)) (node (lf 1062970472097415308) (lf 1080989262411497558) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023669) (lf 6493929528659879837704) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 83566776385560) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 98964502691892) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 1103490769484300296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 7969732107153134878732) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 8486484142194890063896) (lf 48929945346069) (lf 48929945346069)) (node (lf 483373) (lf 8634112154473037873206) (lf 483373) (lf 483373)) (node (lf 123160269373646) (lf 1130511268944838682) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244351) (lf 891813891624452122) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 8855301932278463594524) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878448541828) (lf 1053947873035206720) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16711999717) (lf 1130512369932877872) (lf 16711999717) (lf 16711999717)) (node (lf 3473785) (lf 891820490707484740) (lf 3473785) (lf 3473785)))) (node (node (node (lf 684626317392527492) (lf 105562176995392) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831877675) (lf 123151745466412) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 8855473103149164445786) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 909801896485847048) (lf 2040053) (lf 2040053))) (node (node (lf 46732801122323) (lf 8264952076524132401176) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002839869819446395028) (lf 8855392017465150701620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901717) (lf 1130494775330652172) (lf 8120901717) (lf 8120901717)) (node (lf 3195149) (lf 882786895388737556) (lf 3195149) (lf 3195149))) (node (node (lf 119309428007061) (lf 85765799641116) (lf 119309428007061) (lf 119309428007061)) (node (lf 11732696719620923899934) (lf 1080969471201902650) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15101313240) (lf 138002265882656) (lf 15101313240) (lf 15101313240)) (node (lf 3342673) (lf 118759604551712) (lf 3342673) (lf 3342673))) (node (node (lf 2617548835) (lf 1116978477548617756) (lf 2617548835) (lf 2617548835)) (node (lf 5973270597) (lf 1053947874377547840) (lf 5973270597) (lf 5973270597)) (node (lf 131407546245323) (lf 1103490773108179006) (lf 131407546245323) (lf 131407546245323)) (node (lf 126452897726475) (lf 8781541996272953114686) (lf 126452897726475) (lf 126452897726475)))))) (node (node (node (node (node (lf 286725) (lf 83571944112152) (lf 8191246189211708604484) (lf 286725)) (node (lf 6644097059) (lf 8855446047466539712540) (lf 6644097059) (lf 6644097059)) (node (lf 729157) (lf 9150539935839179931724) (lf 729157) (lf 729157)) (node (lf 9224444023324234301610) (lf 1130534361105285182) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155211) (lf 1117004867103031372) (lf 1155211) (lf 1155211)) (node (lf 129204361715875) (lf 8456421420) (lf 129204361715875) (lf 129204361715875)) (node (lf 794701) (lf 1080983765792981082) (lf 794701) (lf 794701)) (node (lf 8523817079) (lf 828752500516749320) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801187861) (lf 810731504266543128) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 1026919677798563892) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 1130507969470382092) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 7305703368091958116372) (lf 3162383) (lf 3162383))) (node (node (lf 972878684850667656) (lf 1026906483658686492) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565935550638) (lf 1008918473160097850) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181492323) (lf 1130496975964553252) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 999906875724562464) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 98965375057964) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 1026919677798285356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206375243971) (lf 1117009263874195540) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574799) (lf 1130534363252768862) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647175) (lf 1080987063388209159) (lf 647175) (lf 647175)) (node (lf 16040468655) (lf 1080992560946429996) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 9150666053121420951658) (lf 1744981) (lf 1744981)) (node (lf 25233924214) (lf 882806691161735176) (lf 25233924214) (lf 25233924214))) (node (node (lf 117110136348821) (lf 83571339903000) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 1008906378532044854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1103490770289606676) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 6272631657866327261206) (lf 3244315) (lf 3244315))) (node (node (lf 981871590588432522) (lf 810733703289798684) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 1053962166686400570) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 1130500274633703462) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424613) (lf 7453250308979743342630) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483200005) (lf 819754091852234763) (lf 2483200005) (lf 2483200005)) (node (lf 12282290339) (lf 5771837484) (lf 12282290339) (lf 12282290339)) (node (lf 121509793849541) (lf 1080980467258097748) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210993) (lf 6493920521460625080328) (lf 7584210993) (lf 7584210993))) (node (node (lf 1695919) (lf 702645107706527768) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 864790088797077556) (lf 16174686383) (lf 16174686383)) (node (lf 9003002017000365523092) (lf 1130494775062216712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563640382) (lf 7453376393276635529224) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517546408279781031942) (lf 8634031073187070640152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526425) (lf 918834387998048310) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 1130512368188047382) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 8781505945485701529622) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 981870486714007580) (lf 2214846487) (lf 2214846487)) (node (lf 6778691653) (lf 8855355995265201438784) (lf 6778691653) (lf 6778691653)) (node (lf 13208400238163494748198) (lf 1130511270018580522) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457393) (lf 7453340383171314171946) (lf 3457393) (lf 3457393)))) (node (node (node (lf 188423) (lf 119856096297018) (lf 188423) (lf 188423)) (node (lf 11879620745) (lf 1080969471201902636) (lf 11879620745) (lf 11879620745)) (node (lf 909391) (lf 1080992560946430038) (lf 909391) (lf 909391)) (node (lf 2056439) (lf 7969669054559328321544) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 1008889885857513496) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 8486367063997741006900) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 1130522262853320712) (lf 5973401685) (lf 5973401685)) (node (lf 3482023) (lf 882806691430170636) (lf 3482023) (lf 3482023))) (node (node (lf 48929945329673) (lf 1008889887871205400) (lf 48929945329673) (lf 48929945329673)) (node (lf 434221) (lf 9150666024534118629430) (lf 434221) (lf 434221)) (node (lf 122610177917086) (lf 1130534358689366042) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293511) (lf 7453376403172240179226) (lf 3293511) (lf 3293511))) (node (node (lf 53328528793625) (lf 8265096193911231774748) (lf 53328528793625) (lf 53328528793625)) (node (lf 6912794691) (lf 8634058116775067467840) (lf 6912794691) (lf 6912794691)) (node (lf 16712081637) (lf 134702926594110) (lf 16712081637) (lf 16712081637)) (node (lf 3416479) (lf 909835988728627270) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 1035911486239457304) (lf 8781623065464292442182) (lf 286739)) (node (lf 15235063971) (lf 8855473069064303984668) (lf 15235063971) (lf 15235063971)) (node (lf 1477229060987322376) (lf 981896877409255500) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 15906726117) (lf 1130525565414785092) (lf 15906726117) (lf 15906726117))) (node (node (lf 1155085) (lf 1080980467862077524) (lf 1155085) (lf 1155085)) (node (lf 128654337392778) (lf 1026943867054456876) (lf 128654337392778) (lf 128654337392778)) (node (lf 1513271053890732108) (lf 1035951068054077536) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 8523800679) (lf 7969732104954111623176) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108257235091) (lf 8264961083723387158552) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 8265123228703135580212) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026649) (lf 1103500665357533196) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293455) (lf 972878684514615316) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 1116978477548273692) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015575691422) (lf 1008922871206674490) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772459235) (lf 1130507971080994852) (lf 15772459235) (lf 15772459235)) (node (lf 3490135) (lf 828753601907441700) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335443) (lf 105557411594247) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 1116991671687872556) (lf 15369281699) (lf 15369281699)) (node (lf 129207314800843) (lf 8855446078252865290324) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503521126143666995278) (lf 630578716770140168) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1187975) (lf 1080989263955099748) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 131949851967532) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 1103458883646619656) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16711884985) (lf 999900281473581064) (lf 16711884985) (lf 16711884985))) (node (node (lf 7822230220957885309074) (lf 8486367048604578218008) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526455) (lf 1080963973643714614) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 1130534358286712852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244321) (lf 828755799991205910) (lf 3244321) (lf 3244321))) (node (node (lf 2214830107) (lf 8043600157037493141532) (lf 2214830107) (lf 2214830107)) (node (lf 13624713411) (lf 1053967664244621370) (lf 13624713411) (lf 13624713411)) (node (lf 15906676933) (lf 1103489671985922086) (lf 15906676933) (lf 15906676933)) (node (lf 3408231) (lf 891813892429758502) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000343173) (lf 1008905281637974068) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 126450682773548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 1117012562409111638) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177905) (lf 7453151213295266594824) (lf 16175177905) (lf 16175177905))) (node (node (lf 11879456905) (lf 702645110525100056) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 981883680853540916) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106488855) (lf 1130500272620437512) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 828743704692031500) (lf 3187075) (lf 3187075))) (node (node (lf 711652314142883974) (lf 981868287690981400) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9150449853405433594008) (lf 954863185017077814) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364451415) (lf 137999044313114) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 8191246163922941165590) (lf 3211569) (lf 3211569))) (node (node (lf 4228112411) (lf 1053928081825677340) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 8486457142587358347328) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911047) (lf 1130525563669954602) (lf 16040911047) (lf 16040911047)) (node (lf 3424627) (lf 972878686393663536) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1237127) (lf 128652189450298) (lf 1237127) (lf 1237127)) (node (lf 1351817) (lf 116554004594732) (lf 1351817) (lf 1351817)) (node (lf 6375989319) (lf 136347898544214) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 7305604282303086018568) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 1080947480969183256) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 7822338320538517733428) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 1130534357481406472) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 1071957875780075532) (lf 3178761) (lf 3178761))) (node (node (lf 10330573015638421438472) (lf 8634112137980363456536) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356244535) (lf 954868679756480570) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338081) (lf 138000520839200) (lf 6510338081) (lf 6510338081)) (node (lf 3162443) (lf 101166210138144) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293657) (lf 8855392004271011168284) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821735768159698950) (lf 8855446067257749012544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549855972) (lf 138001998348358) (lf 136355549855972) (lf 136355549855972)) (node (lf 3441023) (lf 972888582535184458) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 1080947482781679640) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 819754091852234796) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 9150639015030982262860) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676941) (lf 1103500669249847366) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797121270128132100) (lf 131950455947350) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941055131661) (lf 1053967664244621356) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 1117015861346893920) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 7969741112153366380552) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321931657349) (lf 9150404799263056248856) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015642742935) (lf 1026919679543509044) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454554264) (lf 1130488178797658132) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3277077) (lf 7969885233938512265236) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897477251082) (lf 7527082315773431414812) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356162593) (lf 116556688949306) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 1130512369127571492) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 909828290805055524) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 126450682658827) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 954863182198259756) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478226456714) (lf 9150611997831264501844) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994831) (lf 7231754255613330292744) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302667) (lf 126452897923174) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 7527091336166825705524) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 1103464381204840456) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 7453340364479616499720) (lf 2056429) (lf 2056429))) (node (node (lf 1237015) (lf 7822338305145354944536) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 7822284278442500816950) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 1130493676490096662) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 855785094336987158) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 8633895967397272535068) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 1080990361923141690) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1103500667102363686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391851) (lf 1071957877524906022) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074117765) (lf 100064886734902) (lf 11074117765) (lf 11074117765)) (node (lf 1368229) (lf 8456192044) (lf 1368229) (lf 1368229)) (node (lf 1062962225558880396) (lf 1080987063388209238) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 675614713043927048) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 8855139800492854706200) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1053941275965210676) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907479) (lf 1130507969201946632) (lf 65427317907479) (lf 65427317907479)) (node (lf 3252619) (lf 7305604284502109274124) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 83571340132376) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 1008906380545622070) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424395685918) (lf 1130500273828397082) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391797) (lf 7305658335394219212826) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 8043645193033766928412) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1008911876090413120) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 1130507971886301232) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408249) (lf 972881985465417790) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1188963496369373188) (lf 1053947873035026439) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515657) (lf 1117009263874179116) (lf 1515657) (lf 1515657)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 101164196823048) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 7084360455804573614104) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 8412670159695316156468) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882073) (lf 1103472078054785036) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293449) (lf 828747003763834900) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507017) (lf 1116976278928293912) (lf 119307280507017) (lf 119307280507017)) (node (lf 69823216672799) (lf 1026926274868150330) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709958095064) (lf 138001863180320) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178833) (lf 104465953177632) (lf 3178833) (lf 3178833))) (node (node (lf 10625756967207516225560) (lf 1035913683047989276) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 126457663250566) (lf 8855473088855513284672) (lf 126457663250566) (lf 126457663250566)) (node (lf 1630363545429098570) (lf 138003608961118) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 105562176487435) (lf 7969876249829001691198) (lf 105562176487435) (lf 105562176487435))))) (node (node (node (node (lf 1597573) (lf 85771235459100) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 954862082686615596) (lf 55528357404707) (lf 55528357404707)) (node (lf 99740291233317385788735498) (lf 1008922871206690900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 1130534361910591562) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7526974222789667537028) (lf 1008926172627337306) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 1053968763756265516) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 8855491124144743727206) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 7305676339897124077576) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235077) (lf 1026904284635545624) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 918834384642457654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1130494775867523092) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 7305604289999667413014) (lf 3293463) (lf 3293463))) (node (node (lf 711654513434574986) (lf 8486313007608072929308) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953567416) (lf 128649974693946) (lf 12953567416) (lf 12953567416)) (node (lf 8634112179769926238370) (lf 1130525563267301412) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490145) (lf 7969849213937586257956) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 136348770959404) (lf 4630585349) (lf 4630585349)) (node (lf 1324087979878400006) (lf 100064014286892) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 5167996997) (lf 1035944470984310868) (lf 5167996997) (lf 5167996997)) (node (lf 1080995317913600174) (lf 5682263782215928414216) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1433735) (lf 1117024658043895920) (lf 1433735) (lf 1433735)) (node (lf 167133284016172) (lf 8486322028001467220020) (lf 167133284016172) (lf 167133284016172)) (node (lf 121510330671253) (lf 137997836353544) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 7453367386077380771848) (lf 1941725) (lf 1941725))) (node (node (lf 47830836387863) (lf 8043735262827291246616) (lf 47830836387863) (lf 47830836387863)) (node (lf 136902151184565) (lf 8486367065097252634678) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101304989) (lf 134702523662358) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 999900282413105174) (lf 3260711) (lf 3260711))) (node (node (lf 990878240020267148) (lf 864776894657544220) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5704818755) (lf 1117024657037197370) (lf 5704818755) (lf 5704818755)) (node (lf 61029808136231) (lf 1130534359494672422) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 7969786166841337839658) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 1116992772206690358) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 1008911876090232876) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 1117018059967332438) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 828744803935240200) (lf 2056437) (lf 2056437))) (node (node (lf 3422740499) (lf 864774695634173976) (lf 3422740499) (lf 3422740499)) (node (lf 3959840787) (lf 7822284277342989189172) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 1130512367248523272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326211) (lf 828753600296828940) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768329) (lf 981868290106933272) (lf 18143619768329) (lf 18143619768329)) (node (lf 483357) (lf 8855473083357955145782) (lf 483357) (lf 483357)) (node (lf 1008928926708908190) (lf 1130512368456482842) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277119) (lf 972878684917268506) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 864776898818342940) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 1080969471202082880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 1130514568956166192) (lf 1892581) (lf 1892581)) (node (lf 3506553) (lf 909834889216999492) (lf 3506553) (lf 3506553)))) (node (node (node (lf 106507) (lf 112159246434380) (lf 106507) (lf 106507)) (node (lf 10994520700901422022666) (lf 125351037157420) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16040845519) (lf 1035947769519194202) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 972852292208558088) (lf 2007269) (lf 2007269))) (node (node (lf 29139004497941) (lf 8412526029114077249560) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 9150539922645040398388) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385241) (lf 1130496974353940492) (lf 5973385241) (lf 5973385241)) (node (lf 3244301) (lf 891794094777696276) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007049) (lf 864776894657429532) (lf 119309428007049) (lf 119309428007049)) (node (lf 11732696719070832541726) (lf 1116998268757737530) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15101296856) (lf 138003608223776) (lf 15101296856) (lf 15101296856)) (node (lf 3375445) (lf 122058139484192) (lf 3375445) (lf 3375445))) (node (node (lf 2885984291) (lf 85770363387932) (lf 2885984291) (lf 2885984291)) (node (lf 4765294601) (lf 1080969472141819968) (lf 4765294601) (lf 4765294601)) (node (lf 130307900137643) (lf 1130512370872401982) (lf 130307900137643) (lf 130307900137643)) (node (lf 131950455947275) (lf 7969903271426765963326) (lf 131950455947275) (lf 131950455947275)))))) (node (node (node (node (node (lf 286727) (lf 1008889888475185176) (lf 8781623064364780814404) (lf 286727)) (node (lf 11208532131) (lf 1008892086894460956) (lf 11208532131) (lf 11208532131)) (node (lf 565257) (lf 1008918473160179788) (lf 565257) (lf 565257)) (node (lf 9224435015574619766954) (lf 1103490773510832196) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1269899) (lf 116557292945492) (lf 1269899) (lf 1269899)) (node (lf 95668988559498) (lf 1026940568519524396) (lf 95668988559498) (lf 95668988559498)) (node (lf 925773) (lf 1117012562812010586) (lf 925773) (lf 925773)) (node (lf 8121147495) (lf 7010501413119470108680) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 819738698957897752) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424633159703) (lf 1035926877187522612) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901657) (lf 1103490769752735756) (lf 8120901657) (lf 8120901657)) (node (lf 3211535) (lf 855785094202769428) (lf 3211535) (lf 3211535))) (node (node (lf 972878684850651272) (lf 1035913683047645212) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105565935550622) (lf 1053954470104891450) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181459523) (lf 1130500274499485732) (lf 7181459523) (lf 7181459523)) (node (lf 3359063) (lf 972886377069330464) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204363) (lf 3892674567) (lf 1204363) (lf 1204363)) (node (lf 10773348927599370608674) (lf 1035926877187244076) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 129207314784459) (lf 116556688965716) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324327) (lf 5460866824533992112136) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 1080987064931844192) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1117021358502264876) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522516036) (lf 1080992561886003306) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 206716307161176) (lf 891813890416492552) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117110136283269) (lf 7822284261949826400280) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719541) (lf 1026920777309962294) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245001371) (lf 1130512368053829652) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 7305649325995941199894) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 819740897981153308) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 1080983764853276730) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 134702523793446) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457381) (lf 828759099599880230) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630683653) (lf 98959939239947) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 119852807700524) (lf 15503515811) (lf 15503515811)) (node (lf 130305886871749) (lf 1117009264277127252) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317723713584) (lf 828743704423596040) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7600842271574581133446) (lf 702645108646051864) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 918833285130829876) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834291348) (lf 1103475376321282056) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1720444884563509310) (lf 7969885227341442498568) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100615582834835) (lf 8855392002071987912728) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711688377) (lf 8486457137089800208438) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 1130514567211335702) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 7305793441184017317910) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 1008892084880883740) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 954868679890862144) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 1130512369530224682) (lf 16040911075) (lf 16040911075)) (node (lf 3482023) (lf 7969849217236121141290) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 126450682773515) (lf 319495) (lf 319495)) (node (lf 1450149) (lf 1116998268757737516) (lf 1450149) (lf 1450149)) (node (lf 5302214727) (lf 1117021358502264918) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 693629111553441800) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1026904284635430936) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 8633941016587685855284) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1103503963624030216) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 891813890684928012) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233353) (lf 8486529178191163850776) (lf 48930482233353) (lf 48930482233353)) (node (lf 434205) (lf 1080963974583681078) (lf 434205) (lf 434205)) (node (lf 1843297) (lf 137999715434528) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 8191246166121964421146) (lf 3342663) (lf 3342663))) (node (node (lf 35736342732825) (lf 8412670146501176623132) (lf 35736342732825) (lf 35736342732825)) (node (lf 5839118407) (lf 8855419045659984740416) (lf 5839118407) (lf 5839118407)) (node (lf 1974501) (lf 138001461477438) (lf 1974501) (lf 1974501)) (node (lf 3359103) (lf 972886383511928902) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 1035911486507892760) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 9150666010240467468316) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 1130534361507938372) (lf 15906726093) (lf 15906726093))) (node (node (lf 42334217805837) (lf 119855827861590) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053937981793255562) (lf 1117015860944044076) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 1053965466563592288) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 828753600028393480) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626131) (lf 8412535036313332006936) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 981883683269722164) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930329) (lf 1130525561656688652) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326223) (lf 7305766418486741418004) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707987) (lf 85770363043868) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 1026937269984591930) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1103489671851704356) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 828755800930730020) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 9060401196) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 98964502642732) (lf 125906229436579) (lf 125906229436579)) (node (lf 129207314768067) (lf 9150593983432754987092) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503584177088541540430) (lf 6124949611188743929864) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1302673) (lf 1117018060974129252) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 136347898544172) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522401300) (lf 1130480481410842632) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 1071957875511640072) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7822230218758660702340) (lf 8633941001194523066392) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719513) (lf 1116992771199549494) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224362949183415074970) (lf 1130488178931875862) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277089) (lf 7010528442413815775254) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 8264961085922410414108) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1117018059967332410) (lf 14161584323) (lf 14161584323)) (node (lf 15906676901) (lf 1103490771497566246) (lf 15906676901) (lf 15906676901)) (node (lf 3424615) (lf 909828290939273254) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074084997) (lf 1035926879402246196) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 128649974464556) (lf 11879637157) (lf 11879637157)) (node (lf 130305886822541) (lf 1026943867054456918) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990128) (lf 7969660047360073564168) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 96766755176584) (lf 8412417942723020161048) (lf 96766755176584) (lf 96766755176584)) (node (lf 1080969475564880016) (lf 1008905279020417076) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232641470487) (lf 134702523547656) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))) (node (node (lf 819738705199775878) (lf 1008889885857857560) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228341803) (lf 981884780365398070) (lf 4228341803) (lf 4228341803)) (node (lf 52232909938719) (lf 1130493676758532122) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244337) (lf 101165404782618) (lf 3244337) (lf 3244337))) (node (node (lf 6375596059) (lf 1080949679992553500) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 8634031095177303195712) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 1130534359763107882) (lf 16040911015) (lf 16040911015)) (node (lf 3506547) (lf 7969849220534656024624) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1368199) (lf 136348770959418) (lf 1368199) (lf 1368199)) (node (lf 12416589961) (lf 1008922871206674476) (lf 12416589961) (lf 12416589961)) (node (lf 7449731143) (lf 8486511200076538052698) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 738665108095631368) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 1116976278525018136) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 918833288486420532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348761) (lf 1130485979237498892) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 8191246158425383026700) (lf 3211529) (lf 3211529))) (node (node (lf 84122774184073) (lf 1035911485635477528) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956091) (lf 105558888153146) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288929) (lf 16443179040) (lf 6510288929) (lf 6510288929)) (node (lf 3195211) (lf 891803990382395424) (lf 3195211) (lf 3195211))) (node (node (lf 10625612834976808796184) (lf 954848891365916700) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 113263053914246) (lf 8486529200181396406336) (lf 113263053914246) (lf 113263053914246)) (node (lf 1925227) (lf 138002266783818) (lf 1925227) (lf 1925227)) (node (lf 3473791) (lf 999917876880851032) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 1116976279532273688) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 98959939239980) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 9150666036628746534988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994218402152652) (lf 1130525565549002822) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112710479126669) (lf 136348502523990) (lf 112710479126669) (lf 112710479126669)) (node (lf 3020251173) (lf 1080989262411497516) (lf 3020251173) (lf 3020251173)) (node (lf 5839151171) (lf 8855473108646722584676) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 828755799051681800) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339658901) (lf 819738703521300504) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505322663) (lf 1035926878798266420) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354006204568) (lf 137998641659924) (lf 136354006204568) (lf 136354006204568)) (node (lf 3162391) (lf 8191246162823429537812) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 810733700605444124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 119852807929914) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 1130514568150859812) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 972878685588357156) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 128652189450284) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 1026920777309929516) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634058123378647646346) (lf 8634112170965712289876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994799) (lf 7305541231908302716936) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433739) (lf 1080992560946429959) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 7822239241346715402292) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237829) (lf 1130485978969063432) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056413) (lf 7969849198544423469064) (lf 2056413) (lf 2056413))) (node (node (lf 30238247673875) (lf 8265060162915189489688) (lf 30238247673875) (lf 30238247673875)) (node (lf 136901614297241) (lf 864791189785149494) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853149) (lf 1130494776001740822) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 891813891356016662) (lf 3162407) (lf 3162407))) (node (node (lf 86321998758028) (lf 8855256896282189807644) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 126452293746746) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1130522264866586662) (lf 1892455) (lf 1892455)) (node (lf 3441003) (lf 7231979452087373643814) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221601413) (lf 918834388870463542) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 918839882200645676) (lf 12416589991) (lf 12416589991)) (node (lf 1062970472097464460) (lf 1117015860944044118) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 679987) (lf 6051207670890045292552) (lf 679987) (lf 679987))) (node (node (lf 3422724115) (lf 702645113209454616) (lf 3422724115) (lf 3422724115)) (node (lf 3557187619) (lf 1080962874132086836) (lf 3557187619) (lf 3557187619)) (node (lf 65426780905495) (lf 1103489669972656136) (lf 65426780905495) (lf 65426780905495)) (node (lf 3285391) (lf 101164465258508) (lf 3285391) (lf 3285391))) (node (node (lf 18143619768341) (lf 8265123213309972791320) (lf 18143619768341) (lf 18143619768341)) (node (lf 532539) (lf 9150611981338590085174) (lf 532539) (lf 532539)) (node (lf 123710025195727) (lf 138001058578458) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359031) (lf 855785094605422618) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 8486367050803601473564) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964839618) (lf 1026926274868330560) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870067985174806694) (lf 1103489672657010736) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424633) (lf 999903583229689918) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9731907717) (lf 1080969472745799744) (lf 9731907717) (lf 9731907717)) (node (lf 828759099600830600) (lf 116556688949292) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714443) (lf 1008926171754922074) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 882780298318970888) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 7822230218754297856024) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319140) (lf 8486457135990288580660) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288981) (lf 1130493675819008012) (lf 6510288981) (lf 6510288981)) (node (lf 3326217) (lf 7305604288900155785236) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007063) (lf 810733698323677212) (lf 119309428007063) (lf 119309428007063)) (node (lf 11732417495893935570974) (lf 1035933474257109050) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 123709958095064) (lf 134703462531104) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211601) (lf 107764488110112) (lf 3211601) (lf 3211601))) (node (node (lf 10625756967207516209176) (lf 1053928081825906716) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1035941177349128326) (lf 1035933475868033088) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 138004682702958) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 9060401163) (lf 8781532989073698357310) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 1138823) (lf 1008892087498440732) (lf 1138823) (lf 1138823)) (node (lf 55528894275619) (lf 98961818288172) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416455883) (lf 1026937269984608340) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929871) (lf 1103503968992739416) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 918813498284261508) (lf 1117012563684425818) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702699) (lf 1080990361923141676) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 9150639029324633423974) (lf 14295916691) (lf 14295916691)) (node (lf 136356019617974) (lf 7231916385199915925512) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 117110136316053) (lf 1053925882802421784) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 954863182198292534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1130496974890811412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 101165136347158) (lf 3490073) (lf 3490073))) (node (node (lf 8043492070650799079562) (lf 8633886960198017777692) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953567408) (lf 8456421434) (lf 12953567408) (lf 12953567408)) (node (lf 1876069) (lf 1103512761596231716) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 7305793448880598712356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 8456077319) (lf 1409392645) (lf 1409392645)) (node (lf 1324114368157466630) (lf 105557411708972) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5167996941) (lf 8855491114249139077204) (lf 5167996941) (lf 5167996941)) (node (lf 1080995317645164718) (lf 666607513789169672) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 1117024658312331376) (lf 1695879) (lf 1695879)) (node (lf 1369155863667154988) (lf 8633895980591412068404) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 9003002018649834406084) (lf 1103472077786349576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 137455329968348) (lf 7969876220142187741192) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 47832447000599) (lf 8265096191712208519192) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 8633941017687197483062) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 138001058545686) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 1071957876451164182) (lf 3309863) (lf 3309863))) (node (node (lf 120956816359564) (lf 918820090991296540) (lf 120956816359564) (lf 120956816359564)) (node (lf 6778560579) (lf 131949851967546) (lf 6778560579) (lf 6778560579)) (node (lf 65427854647335) (lf 1130500274902138922) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309935) (lf 891813892698193962) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7231862348606289805445) (lf 1116992772475125814) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515687) (lf 1026926274868150316) (lf 1515687) (lf 1515687)) (node (lf 647243) (lf 1053968763756265558) (lf 647243) (lf 647243)) (node (lf 2007267) (lf 7231799291609604079624) (lf 2007267) (lf 2007267))) (node (node (lf 5570224147) (lf 954846689523761176) (lf 5570224147) (lf 5570224147)) (node (lf 12282405043) (lf 864790090273521716) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 1103492968507588616) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233367) (lf 8412724187497681911832) (lf 48930482233367) (lf 48930482233367)) (node (lf 532533) (lf 1035927978309894198) (lf 532533) (lf 532533)) (node (lf 123160269373598) (lf 1130514567479771162) (lf 123160269373598) (lf 123160269373598)) (node (lf 3350935) (lf 999900282681540634) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 7822338307344378200092) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839556) (lf 105561572687936) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16712081639) (lf 1103500667773452336) (lf 16712081639) (lf 16712081639)) (node (lf 3539321) (lf 972885284000301124) (lf 3539321) (lf 3539321)))) (node (node (node (lf 221195) (lf 981896878281670732) (lf 221195) (lf 221195)) (node (lf 10994736873683535806474) (lf 128649974693932) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1071978770998051014) (lf 8855491117547673960538) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007253) (lf 999873890375434248) (lf 2007253) (lf 2007253))) (node (node (lf 46731190542357) (lf 8486313005409049673752) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296204436) (lf 954862085505450036) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426865689) (lf 1130500272888872972) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260685) (lf 7305649324896429572116) (lf 3260685) (lf 3260685))) (node (node (lf 828746454143238280) (lf 918820090991181852) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691372719) (lf 105561572507706) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 138004682096672) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 130854232637472) (lf 3391829) (lf 3391829))) (node (node (lf 6644080675) (lf 981870489130188828) (lf 6644080675) (lf 6644080675)) (node (lf 729159) (lf 1116998269160849472) (lf 729159) (lf 729159)) (node (lf 131407411765419) (lf 1130514569895690302) (lf 131407411765419) (lf 131407411765419)) (node (lf 136348502523915) (lf 8191327250706466537534) (lf 136348502523915) (lf 136348502523915)))))))
set_option maxRecDepth 524288 in
private def p31014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57400180749063019c0ae81410e2308f438d87bd0e791b860a080750e2e19763f086ec866b1cac16ac7e30e21084e109865d05aa0e1437086b304262a2c32e82d507120ab41c290992106373c338866506d6352c1908a9b066a0ccc3478a8911c61b1480d90168cbb1acc419883121321ac405781e103ba07647128d4b1aca036c83f8e1d2092197216ac38f2106373c3598213106620c484c808105aa42ba40ec25b0741197670c84d314f1084e84c90831b9e020440e883f1082426c109838f21460b5605880c52159084e1c286e12106373c40e909b07120ab41c286b11552295484c865d042619c43328d4b06422a6c19a8329066612545578a2f11e21a2480b82d5203e1f4c858c7e90f91426e35986b103c207740ec8e251a96359428f8e1d2092426c70c50a3a106373c40e90a3072e37da851c38f2106373c41f90990102378c85181e11c4a418c84650a3871a427619683a0a137134c54250838d6229ee044909a903b42741c78a7b21464264040881d016202dc06282ad054636f46f1806721052076040806d071a0c0418783151b7a019c100823d0e761b5438483a121320b2440e80c708ba02a240ecd7f0d6e02140438d11037635940d5881ca13b427453dd0a30d6629ec71290b1071242ae0628564953742ac06880db153542c66a58065214642641c790b1016202dc06282a30552378c6e78081210542c685190af871a0cb46fb50ad8546378c841d0831afd42ae032838507120c0415681451b7a42a638e8201214f08f4852c6db0e7d29ee2a4854d0a8a1adc53d50a38d6e0784712854d0a9229ee2bc8a7aa1431fac3dac7e50f69427e39f80a90db61c3284ec6e10709423e359908ea1370aa414550999afe425e0e086b3038607146b28d4b212b021c8475093840208f2848c5651c49423e07681a4a11b0ae4845c0a921131d2c843c7e10e09421635986b105721d2c36687050152117c2308aa0a1071acc15c874b0ea21b3436b87050e5e02a48318e250ac2159c0f981a720f206846b2508184ce0e8283fcd651afe41e4831807f0a3e064c391907d8da241ee38380a8a0f3069c0d481ab1a5a3444834c0530135418e35986b108da11a4550ce19209238723e2c0bb017a0e32375c0af01620e3232ec5e90cb91b963f786470dc71b943e2465d8cba2abc3588aa706d61bac67685dd1542161434686c50fda1b8c3d784010b811bae13a8df68cbb1974270836b0f161bac3439062a03b0e841c446eb8cba138435187d30dd60dac3c5901d20c71774551501d8f561ac455485850b820fac5424e23819201ea3c5c68506621b1232ec5e90f1619742f38aaa8cbb1e2c32e4a9b952e359232ec83b1c460ffc202848b1c32383c54785dd0cb92a5e3598a8d810e06923c5c36b0f152a1e23c85648f171d6471184f115091d66342901c8cbb0eac35b83f108f215d2109c36b1536084c54c86850d8a1f9c37587d30cb91b861878df68cbb2a6c1c3c6850d49084e10986b3150e2a6c1b5865d0d921f9c3f686eb0dc61df43c5838709c2143c2848a7d11ce29c46bf868f092a136c0ab84a8870f41a41c3465d8d662a1c32e8a9a870f084c54d836b146e1a443ac8a99070e1f2c37087eb0d89084e3598a8715362a342a482131c4919762a68a7c870f0e145258a3705b22a6c34886b3150e1ac454a86650cba178c54985850cb2124c1a38a710a121aba1c2c38701820e123acca3715360dac348901c84771ac4158864101860e22109ca8d14fa08ec10946e98dd21d6211dca8d09da08ea109ca971531084610882130cf12a5e2f5848b152d08ee11d9062a0ef0d744c250758f0a1a9c373c6e70fb9418e51b868b06d6151454d906306630cc43f3505f83c20e3211dc36b151a151411d8a9915361a1483787e70dd61f4c82f5073812e116a838c6870d4541be34286c68eab1f943aa506b8d0241aa198c6eb0fa61a9a11dd06909c229f40f0836b0a8a297c54d85630ab61a3c23a847d0d661b1c3f686e30f161ebc34d8331153608ec2f18a9284771a3c1f5906d09be195409a85c10b8a1884313823b152e2a54190860b0cea1802836c69307d61362835c2df05f141a68338a5f94be0d5c52550678d3619ec19886aea0cb1a1435350638d221b1a3abc7e90ead418608c81b8a0bf1404353505d8a6a1afa82dc13f06111f363e686588f031f643c0471f8dce1c7a3c3c4d90efa0b363f48786858f0b3416380c68b3b00b4017859ca0b3150c04b81baa0af19b432f9028a0ab0aa41435053854e0a223cdc7d70fb21e6a828c4e5209f1244253504d803200bc1ec504b85520a22817c3b3205d41260458473076610e2823c68106720bda822c7370fc21d2a821c47903be1572820c07107dd40fe3de871aa07b17242e88678841b02e405f80328417082c1068678a07701c423983eea07311f406350378a76115a81ac45f091940ce29d845aa0631ac45dd502f811611cc218455f99c2147c674455b8abe030c2ad502d846e08bc019502b8cde1984814c5430d7d409e1078286a04b1a942d190238faa1e8e3f287a2a04314ec35f501f8b02196280ec6a50d8a406e3e990198fd21f9a80bc68909ea1a9a616d017185a139c62a501789da13e461150158d161a9a809c49d093e00ca808c61f0151403e2a384950a412f56278850117a9303e243848b181d) (ReplayFast.packedGroup 6 0x1784458910d18f122de35986b1116e31fc886d0ed0a3e3542885c081176a1ac43599049217a357c6d98e1b00ce43b423881cf213d2ed623c8aac814b1d4c5da8293000e199433685d7003e1ad432786b1153a2a8c30e80a4a213070c0d580a90126441e38287e10df12ed65da9083199210046e3510580ae027a5dac1dd176a0aa41c4838d061e0e82881c29d05794406042804b013543fe03686b721e601ec0b781b8a1e71adc874c04b009a06f25dac01f1b8e11bc0ee90bd2136001c87a86650cda175c03687530d6a1acc327864518f62ed487983ff07f202c46e58dc502ea43a236fc0a90dbe1c3a87ec6d521f71c2405450f98fa21d8a87bc2a91b8143ce0ee90bd07120e341c7830105821d2c36687050e6e02a412090f2993b1ac464e8bb504f60af287ac06700d236c2879c18d1aa143c611f90ef83f20a3a876c201047d439e13d8bb4a16f19c43328321216b0e841c2508f874a134c1f64753803e43943a981c103ba07646aa807f21691d4e3a98085000e369400f90ef21e236fc85b80bd018a43b484790e6a1db080487280670d661ac485e8d5521e608fc2db85bd1bb641248768ddd015217c438386d10ede2ab46f0851f083a0e8c1f850f3a17a355487280670e761b5438480a9039e2ab46f050b7800e369400f875321e236fc100808521de439403386b30d6219c4336866507120e341968301042642dc190823d018e42f439d8d550daa1c2405481cf1bc211e423a85d71bb637742de85f11766063463c50f18552425a877c6b100fe02046aa8dbf152e0aa4875c02d051d439e87290b59ba609ac13a90b4a11f02148474753803e43940038da500ce33fc841807d1b7e1d4c87590e701520e3405b908f9ada070c0e28d55211e34ea876c6b3217a35540e785651bc143ae100807d00ce1acc35887070e121b4436a87450e7608fc2de8ddb209237742f8827f0532361c1358dd2a1d3014403d4753800e36948418dbf040233fc00f90e500ce0c0411e873b0daa1c243a990e780fa070405447539b4a420c6df820100ce0c0411e873b0daa1c2467f807d21ca1d4c05450e58d661ac4235846f21c337748248dda8ea71d4c85e8d55038635b285ec087211d2ab635985648ea734ec0e28d6c800f0ab400381c1212d02963588a9f014a2a92003c01f21c21d4c00340a58c4e2ab2003c2ad000e0e841c2838906020c540f081d9010234fc13090bc800f020484182ad04a20c3412e8385071a0e3c0f081dd014a42d40038cf319de33dc8608caea16b35b46c38ccd218234ea003c081052a001a052c6b30d620294235847108de42d4871d0491c2d438684190b8a1bf1c640a050dd9aba41246af50db80ea000c0a042bf857e02a286cc5f11bdd435e04882b921ab1bec869c7e30e992a2654480a8a1a31f4438c4bf58d622ff45fc862717e9433e38c90cd8fa21c2285eccd100ca35c46ab90bd02ba036c544c70b207e05023a9c25515110afe38682bf0db71b6c3a950cba196358c0e98d2ea197072c0e78d48800f1acc35882b9211a1d2c003806500d21b3469c8d450e86412413f85f11a8d426e03f80811aa52a261568a89213543263138a26a18f354c0e58d38a18b362c1488dc0a1771f8438b4a89855a0214859801f015e07040f081dd03b242e404090bb1a6a353c6b38d9d08e2430c544815d1b16097466050c3810a069c0d4809b00a6346a85dc01f055a021485990b9010207740f081c1217635b469d8de108e243048618ccc9513019454450c384ba374a860c0650076057485fc075210f02a484386eca177007c1568085216642e40ee81e103820a4412f808121761d2c3668705217b34fc6fa806508e202a285dc645057942e612f8dc08e4f1ef439350b7815e40726c8cd9119820ff46ca50b5810237746cb8e1b052211c484650b38d62083c14750af872e0c341c250ada08a0ae2853c06701524234384838f0daa0e1439d83010479428e849838f06020e1284dc38d07120c341d0465d8cba1cda84cc7e10e6d425e1c6909d071141fe3f18722a0f30824147501f88ea159280dc7e30e0d007e00f8df6a02f1ca40f848e381b601944714a9ba14e1c32545c389018e0e3c22e81ef108302a4843872883431acc04381a08f8b41e40d580851a21098e1c682a30741084e338866500da01bc19087c4803f420c6e78213003e008403580ad017602f454b8ced071235941cb8d7f20f221046f14213a106373c6bf82131bc60e5c1c28301061e0c346a58dbd00ca0804131826f047a3684676873700760574419c6cd0dda01d2109d0831b9e084c1488da1052a344402a808510661acc6bf909704d233b442081a7013602bc37581a106020c3c1868d651a9636f406d8201106121060319097010221040f081dd03b238946a58d6520c60574544c0db0152238e38287070e121b3436886d50e521c8c38c81f10326151c0a1484181020e341c4830f061a0e3c6a58dbd02ba1b5a41fc1d9152d20ce10990831b9e020405880b701820ab41518dbd1bc60a4414a8da11a22015404d81a710660e141c78d7f107e09a4676483f8dae05540b1815d1a5a352c072814a8daf425c03381ef0e521cbc36686d70e0a1d440548483058120ce8418dcf04260a8c6f182911b420ab46de820106020c3c6a5826919da35fc033823d0e6e1b3437690971062)) (q (ReplayFast.packedGroup 6 0x44560ec82b5014a0ac484b506f82ba056468b47e78fd21f9c83750b59aa617c46af455f8abe32e280ed115056a42d488a911f056a029415886710cca0c840ee901ca24b173432051238d62444a890c47d0ac1447e15a80a5074208ee1c2824b047518a623684690c5144760ee830f0719446e0649100a233039c41f5069815e02d48344d1b9a36055c69a5115a22a444288bc38d065e0e2288ac2b10d621b4406191138c82178431e5111856a0292887cd7b038a351a87ed1111a5e070c6984c65838235ac0e181c51aa642f469c48b39166319467e50c782ba01d285bc6b30d6237248248dc6a14f1ac41454d83840216f41214c9d8f76424a5adc7d10e7525ce69c8d1f199222de0ac814091670a7414a8d848ea71cb43a1c7d10de11b5603388b68d9b1acc358846b08de18a66d990491b610d4e03280a9219e0512052c6cd000e18a46d9801f014a42dc36a8da301021ac435983528d9b029400390b704d61b3236ac08b0d661ac4154828f006210e406186d187120cb41c646cd80ce1b4431480a5003e1d4c35986b104ea1d0c8248d471b2e33840fd803b12e61b5415e861b0d991b56033874f0daa1bc445949738522429a3a1c2750e8636542008cc08d9b08fc39b86cd0dda22ce03a815d1af51d0e00f80a50e860ccc36886b5116616f430d862719ba193c5ad8972916707ec00386650cda175c033823f0e6e1b3437688b319ba00ec03a8b5b82ba35e2459c7370d9a1d2c200801f0ea61ad43278645193a420c6644743996e10046a246d1800e19943148743070a19c405283210da21ac45ad8d8300ca0e14180801f0d661ac43368665011641242eb90fd018a0aa421c8da31b8e00bc23785bd107e22cc12090c7213d43f635886b32092022c1c480c303c210e4018828f221e368a5adc6b30d62351c69c808b05520a3c1c48031018610e23a1c629014a001c35986b10e862d6c6a38d39011643f25adc7430c520294003801f0d661ac43368665214e022c82485d716b6368c87ec2a9051e00c485b8439065a43de061838c96b719c43328b5b064243dc8894b5b8d621acc824808b00ca0ccc1969113018a0aa421c8dc71ad600bc1d1846f0b7a071441f8b5b12da04fc1f68763213643f2889c6b10d664124045838d0186078421c8031051e443e6e38dcd0b7a134c62f50a78d62360e53d8dc88e87001c05290b70da3020431480a5003e001c35986b10da236cc1a9cd371ad241241a9846f1b611b463a9826b010218a4052801f0d661ac436882911a6a365c3a19049038a365423790a68c53007c88985f1221e360c314846b01061d4c85381c50da20a443a150a38d622fcc5fa862117f51d0e1358d668da30804033827f0e861d1436686d10e961ce485182b886670d141998384a14f080414990a6a227443c6c1801f08d6020c8418d6b222609d46645113838a43041358d84a22307140e58d4ca21f360c314801f014a1d4c358910f14f634e2887c0830d6217c4100826b1a6a0a44458827f155218843a2910ba1a60af26c1c007014a42da632c29119ed18a600386291b5122de01c80748c53001c6b4801f000e029469b846b01060d4e0e2827504d633148608d82814b420c05242bb9b6616f470940a5814a077485e801f0ea6001c35a86b30d62426c45b835318ca0aec6d9904921ea36c423786290c36189c327910a8df71f8c37d510b8d6632145df827b031a422e84582bc8c531d4c00f8645003e001c35886b3209236c423790f50ea61ad431482bd0e961b3488891128c530a446c1826b1b510aee00f800703ba42f4052835318ca22dc84d801f0402019c3a9910b0c5209fc3a187450d9a1b443a5873921260c041c2838f0c8a0aea314c01f0c52186c31387530d6a1acc3278c85177e0634853510b803e1d4c35a864f08ca1914885862704f62efa885c20100ce1acc3588c7f1772443c0c686cd01521d2c38482c10daa0e3c39d8385194f0c048494c658d661ac46a88d5f0b7a41246ae4353916e077485e909b014a1d4c003801f0d6a1acc35885f106a635442de8d5d176a358c88582911a9e09ac88a864f18fe329c2a68c64a22b1ac431082b707422fea885c20100ce442a1a9c01f116e1d4c2f886b105260d4c52751138c9e31fa888c7050e860a040c680a8a21f1c143a180a9031a0a0a886d0190f41442e358827f0e861d1436686d10e961ce48498301070a0e3c15d8621155142c632c90b10f4143fe1a98ba4916f077485e909b014a007c3a980070d661ac46d18d5300ce16f46e39049176a37246e6846b039e147c05487050e0e1c2436686d10daa1d2c3b7873b116e08f41808385071e0b04310861b190522de35886b30b7a371c8248dc908d61ad4008841d0c36189c3278c848c5b015404d40a583ba42f400f8753000e1acc35880a520922ed431690831b4637346a98dc908e2020c03381dd176a37340e788b701524234384838f0daa0e1439d8301048122de0ee8bb51b9a147c0e7808300ce22dc05450cda1fe440245bc08300ce1c1c38486d10daa1c8c3b7873b048208fc180800d00221bac1c68193082e02dc0d3843b011e028467e48b18102019c10090ed04fe1ce43f187448c5b007c0038753014a0774322862c8f77433439d462d976a42f4885846b0be218b43dd86d50e7622c46dc806721d922c635986b1116e) (ReplayFast.packedGroup 6 0x70406080631a2640c46a4916722d202a438487d10e7643be06080b50d62424c11e90ef1a7140c668981db217a070403186e1128a057468b8d7d225633cc03e90db0e7e1e5c81850db818202d43589093047a1c768778d6a8dc3018c37a87970e7e08f400680050dc11bd603186f50e3a436a8b9c47120c51eee3dd8240a2e335fc31e864b1afd45be3598b5306de2c8a8b6cd7b209235e28b5c7bd0eb945966b591491acd458e0e080b500c61acc0ae814103de03448b24d13a2c633be85e81db1a92459c0e080c3018202d403186b30d6245a405487050fc21be48b58cef006e45b44a28d1301ce068c0d38093087610d421f8d46a2db42f48b58cef006e076c6a491670382018c0609169217d20ce4198704a2d742f40ed8d4922ce34c40e08063018245a405487050fc21bb48958d130072058c03a5169810201f469c915319dd459e35986b108d211b46a390491a89458e0ec8063060a44b46b9815d00ea1bb43f087050e2e458a8b2c1a70345458e0ec8d7302ba076c70181c100c61acc35891631a46034c0a184d31bfa41246ff808308d202a28b1c1d903b6380c0e080632256341403e8af8a2c337541828d3aa2bf0a8c89a515d96c62de280dc0130152406c36750798d62361c6df808920f1456e1878a9ca2b3347c6e680e522ad45568aa8d64a29308248a4515780da077c0a6515586aa373a3b3c75f0ecd454e04290a6a2a30a948a7c64b0c79441e88380a8a29b36fc1aa8dd4a29702241074d03834e06ac3168d02a2931ac48a3c089051925160ac8944a28b1d4c0f7514181b60502885c1d905460e22837c08104f9414e1ab8ad4841f1ac410750318e1a2be623180a893d7018c0e281ef02824344396499f952e039c85e906f1a2625160b18d3092031dec3af87028e931d243cb87008c5b0214065862c8dbf1b7c3bd420f841e414a469c8d312022be407f899e91a7234c07e810313d5234e4a2810511a51b663cb86d8908321040f94c538f7a1c2a373c6e70f092a761cb83848f1f1f943c747d78fb21f5a458c70d015121ae6ac90bd1a8120de85e8d568eff1e343cf87f0849f1f943bf423b8d661ac4435823b049e20dc54e90bd206237546a080651ae6071462980c10186076c70188b11b860a3c0188209087236346ff808308d24502458c6b10102442c702863d0c82190c2db908b116211b46d585d51bf9442e238914498a742f48188d411ae6071403288370d661ac40d2802f2266370c8858c531c0a451422e846b087237fa8a2c08101521c1c6f387e30e8a097c13f82011b55314e6b98d410d6e1ac4891847d08f6380c2bc8dfd0ada134c629510b9baa370c04086b1018a45141578dab116208042db827f0c721d14321910aa28b0acc8a1c25f1bcd4506860913b9bce44be13a8cd4a23f363488ec2511bcd44561478dc2a06342f481891150ce2199418f832d155140c61c78aa896c70e3c3588b63227640c288ac39f154b1ac45524aa98d62293c554836f14c52a76127823b10d635643588a9d149e2aa41b78a6321670cb41cd4a9d953a3562552cb6316f12a763589143149d20de35888368da3019c3589093047a43bc6a9424f8476445480e8d54847721ac33886650d624474894912f047642f489b81d90da20e2419082cb04962a9431d911f153908ee435911d04760e141cb8d56847721ac897911d22521ac411d82cb21062a946a9825b0d62354445885b7228108ee435911d225219c4332838903ba08ec1388320847744a41c481e11ac6077469781c1016a35341278259047642cc6a78cb9003e426c23890c0a25f1ac4554511da25e356488e86710cca1ac4554836f06e6298c51c832d04b60c728a1caa906e628e25b1c6b116c60db41b98bfa96c71ac45b1836f167d44be13890bd223a19c433286b1063e2aa451c83731bcd44763588a4e90d719c433286b106b640c4435912f2252447485e913703b21b441c483210596092c5dc8bb3228318ec88f511da25e21ac1ad8d571a9a44a4358833304de44748a0891ea25f21ac1ad912f04e2355a89dc371165544e6127831ca25f40c433886650d6242f4138831f16560e748a18b7890d70d6c81886710cca1ac48979139217a45144358dd5073e44ec5bc486ba28a1ac44358b7906720d9456a486ba28a42f481886710cca1ac4435913b86e22cac12f832490d744cc85e86b110d621a46a08dc322760a4414a8dab1b1a3414100826922560a0c66a8d230e8e44b40ac87d10de201d28a2d0bd206219c433286b107360c7c5bc8b2b22870dc46f351399aae35541ad912f0d62450c89c8d4f0522354c155914517720adc1cf8b78a28b1ad4327513986b644bc6aa91430d6221b412891391aa203146ac8d550d6221ac43490311aa60acc10082830e8e1d143e887e30e761d3484990ed06e216dc16086430c71450e358835b10da0a2c6a9829104d6353a897c6b1210644a488a8d531aae0ccc88e912f123e35348a0cd2f02ba32e288ad12903b244543688dd2a27f1a3c2a586c6a27b379c89dc25104ae36341488dd4a267021c3589132a27308241465137a25244d60ec838ca2670a34145802d01822a5a898c1f9051944be13782691aaa0a446a750bd83ae42f2895c0870d6644aa896c0870d6600dc01c8d051a4644ae07381b5034544a615891278546029288fc621003d))) (q (q (ReplayFast.packedGroup 6 0x1c343ad80a906ee0d5469c828f006210e422f8d46828b19c43328135035a188c392814506d60c940e0830519de01fc06180c100c61ac438b90db0e7e1e5c38680a922e21acc358846b08de45b238bc30519de0dac358839f07de1c5c59f471d8e3a0902677c2071a9905160a281ad1ae52ce606186b10182453a4a2c0c301821ac4320863d0b6e190c11f871da08a0b020a2c1ad167235f43928623040e35340a280c3018202d403186b11ae20e5c6b689451afe190431e85b70c860b043a787d10e7608fc876871c96c70a3c6b549458c320292392c1ad040e1c9459c89451a992ce60f08d72928b06b43928d7d071e05146b948e38fca1f2e3e58658828b188c0d683850602018c06d81451af611a403f81c10dad05160e080c3018202d435986b1209210e46bc803109a60a3c0a290a91ad51c9631181ad026a081c338866506d60c14192916f16c6353438bc30500fe1c5c6bc81c100c6118436b471780fe070403186b30d6241246bd84130daf02a438487d10e76436a311c1ad1ad115ae359916f06da0dc45d443ef8d662ce45f4837316e10cce2a68b6e835b1c940d6833307de15ac1808a9d1b5115ae39281ad066607846dc82071aa205740e0806322821c5c3f087290ada07d21f7c1ad0e4a0ccc06180c10d62029432085cd12890cce0f0815d00c60fbc68183330e5a1cbc3e887bd0de21c6439d870b0ea201d40ae81c100c6000c0a1815d0186030405d80630ad641e46f090ed09a616dc1fa8dda8ad700dc0028001006a070406180c100c61ac42b582c1015208fc0d386430c4618f436b433387de07840ae81c100c607d40f781a706661c5c38d87e10f7a1bb43a5870b0e7a01d401a8001000a00dc2b5856d1bc115ae0e080c3015e030405a86b1058202a411f86430c46026c31e8d10866707040ae81ef034e07d46818cef06020e141f783a103c2081c03188e31a9e358c2b583331ac2050c06880d31a2a016417a817b0251340e6778301070a0fbc1d0815d040e070406080b500c61ac40f186ed0de21f843e887170e5a1d3c0fa81ef11c6355415c82910516354a471c1a703c2070406d81a90356050c1998d0f20d234aa199c6b30a8e152c199895c87df33bc18081e102ba081c0e080c30176018c54e8d571bea01fc06d88e31b1600ec0fd81e30dda1f8436587170026050c1d184d307de37b2471c2071aae01fc0ae81c100c6340c4718af883c7018c86f41ad838206b46ca81ad026a081c0f1872502ba35446d580db22fa27ac67d81a7035241a468e4db786aa0dda0d6c135040e078c8ba8d511b5606b46db517f8e861d3a6dbc2071aa205740e080c1016a1ac46db517d840e35440ae81c1018202d435881ab1b6f224c1aa828b1b45224e06d807f1b6e0642392c38f11260c041c291750e49445606080b50d6207e41009114a2eb0c148b1c0c3017610042038dfd1bf2431e1d583ee9b6f1acc39187e30e5607c42b3855a8e4b0e3c4498301070a057410381c100c61adc6a88dab00fe036c1b683711b52249486381a70372064408c817b0e4a1c8c5ca8db70fa21f8c38c872b0286138c0f850c7840e354435b89d3035207ac68e8bab02f615f2449c15d040e0704031889319de35448a087170fc21bb486350df807601d2863c0af016a018c03a8035006e026c67d4d9582ba1b82689cdcf22923682449c89319df05740e086e09127081c0d3815d026a070403186b30d62354403f80db22821c6c38c87bd0fa21c2c3928193112636cc8248945880236c2449c07f038219c4332851f1b7207841928dab16c6104c054420783b6344c1038d951b71081e67781db2296431c4498761040d224e35b8081010635ac85b84d30af215b44494207a296081c67781c100c625146b5815d01521c248b187d10006437a8b1ccef229635ac0ae8832928b33bc85e81c1016a018c359917d128a05746b891631a2e00dc07380a903461c140d387e10df2024414a9174a2fb081c67781c100c645f40018a88a2fb07048bdc063217d20ce0318832a2c733cc8958d16a18f452c1038cef03b607640e080631c0635f46e68081218e02a438287090fc21f44394871922c60e546fa82571bc1431e0ed86b30d62431c70d904908c2385a103ccef1a26076c0e080c3016a1acc35882071b7235f48a58dcd1bea02041288d9d2182431c8bcce1b2092383621c8e17075a0ff470650c781860304358846708d6385c712908f8baa1902103cd13040e36566ca91331b45365668987630c5233bc6b4815d0382018c04090be8ec700dc01c8cfb22563472314c6b30d6218a2103c2070ec311c48b49062840f423c01d82070ec21f84376914b19de018c3b190c71ad51d8e10387630fa21c240e08d94a2eb095c6b6508f840e1d8c3e887090382018c8478081015136560408063015136461ca82c0840f081c6ca8255018602d403986b30d62365c8248439075a3642847d14b1b8209446c24d95a29642e40408cef0382430412f8d70840f452c67781890476070404182070be235ac6e0825121823612103c30119de018c8ba82070b6e423c8bb85d51b2a09446f651779b4209446fb42078186030405d86b1049a19041038da0a2eb020c67781c10186030435891750c82020c03185b7211e17548608d78a2eb43046bf51698186030435890318b9e1902689c1db217a) (ReplayFast.packedGroup 6 0x63e0a29169031e05140038d730c3e05148a58007031e081c3588d7f1a9a35ac1cf835516f217c4128461f828a063c00383911ae5094606180b50d661ac46bd9049087235e41d683fd1ae906b62698352831f051406180c10d6206b431e8007031e0e548a1418f835a051406186b1018218f4003839f031e09448a58207213607040319085040e05148a5909b0382018c84682bf8d62187c3128bfa84a305148a582511b860a4488f4251856e030c35880c10c7a05148a5820704a22de455291550496428a128c2b701861ac4060863d028a452c1288b7f0c3a373c148917684a305148a5827b2171063e0a280c30d6203040d6863d000e0e7c8a582070d66094415f8bfd17ce2dec5fc827b1b9e354c6e186c1031e062c1b98dcd03be34e4237c15d13d50afe8a58395227a370a128c1452296030c35880c1035a18f4003839f040e0704031825121361ac415f8bfd16f62fe431591551c0909461ca8e0508ca081c0a2914b21360704031908a835b051423781ad000e0e7c12846f182ba4502128c643040e05148a5909b0382018c128815502ba058c378889315520a443b04893a2b234e2378ce0303be3502128c643040e05148a5909b0382018c378825116c6224c14a916315530e5438b8aa9057e29a43158d6491271adc103808d0376077c0a2914b0382354c6e18d3903560e5406d889313d60dcc4ee46f180c600ec03a86f10fa21d3c15e8d910522370a5b1c1452296081c0e080af04a2077c5b18d351b1a353c67b90c31b0a0d544494b6384aa05124a2c70501511d860a2876103be09466ce82511be91d860ae8d3504a234fa38bc39506aa28fa237c1450ec2190c10381452296426c0e08063035a001c054846f0e0a1f843a58d91223911be054908b0e0a1f843a58d911b860a446c641ada2d2051610381c10186030403186b1035a1c5c0ee846f0c7a190c0a28d511ad236ac6dc862900fe02a438287e10e9625146c88da4928b2ce4237414581821ac423781ad016a018c0a28b631afa2ce46f08395128a07e4100828f1b992d8e06180c10d6211bc32085b7040e070405a80630d662d8c84490db051e00c40fc843919de020c6af50dba136354c1008ceea1131acc358846908da43725b1c0c301821ac423786410b6e070403186b300fe42245b18cef08d211b48b64b63818202d435881f904022d8a844c07f028a030c35880c108de18f432181c100c62ce487790db01520e5484482c0a1df030c06086b10c8202d4234846d21c60e544a281f904020a3c85b50e38b9a376a86dc0c30d620304237864116721734834c4011bb51c961aa8ba0828b030c06086b108de19042db871703ba06b40a281c100c621ac88a8e0300fe118c677446f8e2e07740d680c1016a1ac42378d7f1c0a389439290638516373a3e2c2cb073d1c961038d6500fe0704031906301521c1c3f18723018602bc05a86b30d620d543e281950a3e387482484391c320eb4238c3fd1c1d11be38b81dd035a081c35986b108e236e47018d630e4a37341aa906908d611bc84fd0e31c3541a63928dcd0402081c6b1807f0382030c05a80630d661ac405487070fc61d1414185f122f11c961038d6300fe070406180c1017602d403186b30d620a3c01881f90872386c2358cef0b6e16f41f88e1688e311c410380c3016a1acc35887250476354483490b5209210e46ae83ad07fa356a834c2070382030c06080bb016a018c358828f22a600c40fc8cf100fa33bc2db85bd07e23572392c4710e2e070406080bb016a018c358807f01521c1438487e10fa21bb439d872520d235a46b59165051e078c01690db02aa0c040a7506988e20704031807f01521c94834870b0f7a1e5438b81dd018202d435890ef0d82427c28f90ff85163722877c0c1016a1ac486fc28b1b85427e0e0856d0aa541e61a88ba8a0d3030c06080b50d661ac4207843900620eb41478dc507fa42da808c5bd21d91c9635986b10e2e077423881c100c601fc054870b0f7a1d743929049202210046bc5011835a1c5c35b85790d621acc0ee84710382018c03f80a90e161ef43ae872520921d6c3608355175715b45d5475b880237f2392c1c10d661ac43928d8b0eb637fa6c5c6c106aa0e4c1bc47258d661ac43928d729ac317c45d247259af60d542f8851f17491c5e0a280b50d62030438b828b1a711c5e0a281ad1a92459c69b8717040e34bc03f81c10186030403186b10e4a352c6a1c6411a0716dc677d09f047d1c960a281ad1a92081c69786b30d621c946a3875b8a3e1d1e2f890fe8e4b030c05a86b30d62412421c8d45075a0ff46a146238d62453a0d6c14503be07846a08d31035a34fc1ca82711a7506b60a281df1a6e1c5c1038d2f00fe07846a081c10186030403186b30d6206b411f85b70c82352c2de8d452092351c23580a90e0e1f8c3a286231a720d542f882828e2f030405a86b103f208041478d38835b018c0a281df03c235041038d2f1a6e06b403f86710cca0c940e080c301821ac439f87370f2e1f84386874b0e2e45841cf82c1154a190c808863d1a951c5e0ef8145040e34bc03f8d3703c235040e080630e7e1e5c38680a90e761f443ad87470186030435886231a7208041aa8379050618ac8a78d4a8c47030405a90a6835b01fc0e080c3018202d435986b121de1cfc39d87970fa2)) (q (ReplayFast.packedGroup 6 0xe3431e8641071e0c0432185b70b9a438c38e8db084f309e4359814511261592861c189038643f46b98315071942e635986b11b0b022c21c48939b0a09e423c847d080237f40528145018a361413c8479112535e65da8d78a1570c14851c5f11655423e03782a1018d187e39187450c3d36163598279028a407c6c2503381161acc3588439075a009421a86b50542031c06590329b0b09e40a286b31b0a11742b24251855e0942842c39516f141a635891509b0b36140e6827900fe051403186b301521c1c3f187230e8a1004834861f150e384a834c40104f2051435990310ac938363588e0c8c470a84311506380c6340a818c47908fa3862808c36904f9187e1aa81cd00fe187a706c2af2061362e0a28aac9b0b09e46c58d8504f13816112835f057137e635990ab17f9362e0a286b308022a1c6e34d858112051435986b10aca03141454d138e121f4439d87050fc21bb46e78089041e36f40a280630d62344c14f81fb03c60a3c11e8155004600b418083050296352a6bac3050dc1350e35882ab2249350603186b11b62371c04482ab21e133de3598145177f11f42b242818b7a33ba13cc27905021ac435990491a852eae2de8bb290630a7c8a9428184f2386c1408e03106209e4052847f828a0a8c6c2838888e3070c6be4281906209e4712846b00fe018c0e680a90e0e1f8c391874508e2452c6e685f106aa0a04141800d032111c641882791c4a11ac03f81cd00c602a438387e30e8a36e42388dcd0be20d54100828288e309e44188e2508d601fc0e68063058a37841bcc64501521c143f0874b07220b02162c0890d620a3614f828a84f30a34418837904f20b1423880071a8111c6418828d06f209e416282a117550b161aa825b058a1b0435886b320921ad43278bbf0c8a41a2162c25f1bed09e64188379051a11c413c808b0d661ac40628439075a449c67b89fe84f31acc358904904f20dac1aa82b30cca19b42eb86b108fe1b045db8bbb0c360b145df4471851a20c423886b10d660de48248d751b1645cc03f81cf0de2018c05487090fa21cec80880a51b55362e0528dfc9aeb11c41bc8bab8d621acc8248145112710046fe8389072e37b2238c83106f20a340e7807f06aa11c436086b11776199435990490cda175c5db861b177e1ad4449864e88b70eb4065845a91271ac43599049080209c46f644719b7a080435886b32092022c8b9806301521c1c3f1874504fa11fc6f18471052a0eb46888449086d11fe1388df6851b0a341bc808b0d661ac423f8bab018a0aa421c889313fd33de1fe8df8975711fc1bc86b101160a2a378c01f1c0911fe20089ea851b0de404586b30d6211fc0628439075a0a348a589eb07fa3712146c37901161acc358847f018a10e4018828d0de111c62388e188de320c43788dce88ff20c423f914b1b9e1b0435a835104b6193c6c58dbe88ff20c43588379011611fc14586f18d8220c433286b10d660de4824866d0bae27ac6d185bd06a22eda23fc08b0d62418a1bcc8310a3e45cc0e7807f00c60de4054870b0f7a1d7423f8dc91aea44a46ff447f9c3a1ad4154829f1bfe193c6ee86c10c8a0d445df43798a3e20c470e9173039e01fc0a2806308fe33dc6e480a90e0e1c2438587e30fa21ef43a287190e761d741bc8bab1bfe0e34180831515521bc46bd4bab9c3a0d543608baa9b1719145df4bab8d6e15e45d58d7a86f305146d983791bfe0e341808d8a86f336cc10081cf00fe0d54360827d06c20de267bc0630d620224107828f1b66008c01881f919de16dc1f882ba88ff147c4189173039e01fc0a2806308fe0f8467b8dc901521c2438587d10f7a1cec3ae8d7513fe0e341808d8b1b660c346f74d8b80c6424a6bac51f1c3a073c28f8d8b1af533de05f80b91062147c8b981cf00fe051403186b1041e0a3c6d9802d03f208246cb80a900761c1438487e10fa21bb439d8075047a0554180814b071a2aa41828dfe90631acc358883119ee022c82484771c1933de4188e1b00fe018c358845f1aea031415282af05620aac6f08db91c06373410081cd19ed411631c86430526422a6bacd75224536761609045212536161cb8df49aeb20c423d8d438802385a5b1c29304f920c65b182af054a031405b851f039e01fc35986b11062350c8248439075a10042038e089a87018c3588ddd1b66118c1008cf7815233bc38285b70fc218e43a5864305260af2418cb630556147c6a142c7828a0e3418085cf1b6608044188d7a84270b1c1cb82128e2f0a5438b4b6396c633dc28f81cf00fe018c358846301521c243e8873b1aea19042db84011c2609448768db29aeb147c23d84011c252f9e0aa814c96c7147c0e7807f16c62f9c6a1c401216d2d8e3588dc90112083c147840103f22d8a6a0c40113fd33de23b912297fb1ac45fcc08905152a6e54d80a897cf022435882ab051e00c4359847708712d8e03186b11c2636cc23d84631a850a061aa85f105012aa66a4851f1a8d2a8635986b1154127fe35986b11bfa380c824851f1bfd27ae85b851f1b99224e1fe83ad1bf1063e6b581a91a3d05160a2825b031d0a061b482808ec308ec85a8d64883b17c420e470f8d661b0428f89fe8c4b1c3c054461f8be20a0c140800d06d20642128c6b1211d081e1aa800f0022065c20a8282831f063c0a2825f1ba5) (ReplayFast.packedGroup 6 0x44044820f1b4a073413c807f00c61acc35880c508f20a3c6f081f90d8233bc071cc830c363212070c401028a0384158838d01c63834186889c81c7004438e814505620e34180807f00c611f423d8db11c2e073c84180a9193a371a070c40104f201fc03185f301c2452c706847d08f6084c6fe8dc701520d5438387e30e461d140cb800d16c5038620085f3028a1acc3e58623080217cc3e5827900fe018c35986b101c237f46d590491a8637fc6e180a904021c1c83187e30c8218e4391876f016e02c4321908b052a0a446828d8d00aa027c04d843b034e106c13d819481c3100430c827900fe018c35986b101521c1c3f187231a260d545d28ba9032e003407180e11a7e2e8c2c2868d1a83170447187ac9a7f17348318db09a2701fc03184010be602a438487d10e761f2c6898dc700e2173420383f107563712689c6b10556350c32085b71a811f2e13c807f00c61ac405c80c508fa11ec1098db11bfa02a438287090fc21f443a5873b0f9616dc31d8643058215ac14583012126371a3e5cdb100c643b46a045f38c32004413c807f00c61acc3588dd51bb60734824847b1a8637741288dbf229a36941008ba51752418c05485f317461c1c34687e30b821c8c3d681970fca038c07087ca972f19145cb4c7b9bfe17c463f4c718d661ac48a68de3174a2ea430e8ba6972f1acc3588c8518fe189c63d4471818a02e4853418f831e372a008c145002211c422e86b308c2119422f8c0d1542158412890331c252ab635983550d822ea2238c0110542051423881cd2185188e2b2821288e311c4008814505420e3418a8301215e2ab2238c4710022051420086231c1a2e5c7018bb51bf92e5e8a58279028a1acc3a3c5650e4b1acc3588e171b9a389482483551ac2386a311c07f00c6004420080a9229609e435986b10c461c943a3462388e2188c00847258e161ef43ca85450022452c13c86b30e4a1b045d4855306aa15b46b5487f887e21fa238c01105420514238836b071a42bc8618301062a2ab603f806301521c243e887191a7e45040ae8d70913b11ec6f6441d874a1072387c6b317522e842a58b9688e3100423881cd042611e46fe4471880200448a5847104f21acc358870f0e8f370c6fe86f120921d1c6ff470f8022452c238807f00c602a420082790d661ac4877847f0e1e0d545d28ba90be2189c5d185d31c2e11d4709470f9b9a11e46e3447f8d6641e2238c011229609e403f806308fa11ec10984011bfa371c1aa80a90e0e1f8c3918745032a065c0069010842707340e78e0280230514008845d08c22ab460640118e1e00441518145071209e435b86b30d622ab42bc84711ad236e42b68c7718e22274109863d18e6187400f447188e20a8c0a2838906d61ac423f86f1059618f2387c1451a261c3c0e18d7908e11c3e68980110e1e007c151814507120e5c6d482a3028a0e241cb847f176a37b223fd0dd028a0a8c1c683010d6e15e4704847ea1bb05141518389072e35c2704c07f00c609e435986b10ada31dc63886270f75344e008814505460e241cb8d13038635c2689c70f0022007c151814507120e5c6d4814500220a8c1c6830100fe018c2de87bb8f7602a2387c01108f60a8c0a28389072e10046f64471839e11c2325c1ab0e1d0b16358864a80230b1400881450d66159423c875a9a131f8c3b742c5858a1174230846508be41a455042c58022051435982c50ac9340e0458434858b004403f81cd00c602a438387e30ede11d423c80c5017209e435884012062384c684841b0be23822008c27900fe018c35986b10802437460682c51c0636ac6fe81cf00e241246ff90690de202a438387e30ede00448714c0d8d661ac4231845f213d0b160e690dd080209e403f806320d202a438587bd0f2a0b146068db91b7a1b042a9856d1ad1303635886b3209201fc0e6806301521c1c3f1876f04f2340c878870b0f7a1e5438387e30ede073413c807f181a344a681c07100fe073403180118746004468183f0a1e30d545d48725083a4412162c6b31c2e38643608ba906aa0b146e350dd880209e403f80630d661ac422e90dd1c0637f40e7904908f637fc37880a90e0e1f8c391876f21c6003c0cb835d0325438e20e84171b8610fc4188d04a1bb1174200827900fe018c35986b1039a437405487070e161f8c3de876f0f2a438c82490ef21e230341aa841d175244163608e1a981b1adc35986b5220a1b042a98485082e303485b883108ad441670d8dcd082e20c421f8d0ea1e31004031827921ba117403f81cd0152438c87887090fa21cec05f83a300220fcc2db823ea1df1c1c3f187450e46073403f8aa11a26081c87750f18d6636e46de90798d8241e2877c7070fc61dbc39181cd08ba02cc05c827900fe2a84689841706aa10ec21e843f032a383c68881a700ae0272871c0c5017209e435986b11c2e38643608ba906aa382286ec1cd08ba031405c807f0d6211dc23d8e1301521c1c3f187230e8a1dbc6848417040e38261458dc69a1302cc05c843b087a10fc70491051a111c9635b857904f21acc7128d7f1a2615b4392464b8b6e192c31d418f817e19c4332818f02a605340bb831c831f073406280b900fe1ac401680d101ca0a3c0cb819306aa063a84bc6f10562051484b48938152433c0a1471d828a018c35882b10712)))) (q (q (q (ReplayFast.packedGroup 6 0x5142008d5d1b6242f40d280e70dc10fc635886b3209200440a28477217200bc1d68a971ab60ff46ae4035802208ec1f880352296303485e8ba907e200d48a58c0d0d66021c0a281a501ce42f403187251a8e34a46e4803902b2020441980a908ba45cc2b28e1a8e4b0fc401a914b181a1acc0438145034a039c85e806301061c94054845d08d211ac8484725802208ec8a586f500c61c143f086ed0e4a17c45b18d1e8e4b1c143f086ed00c62d8c696403588020fc400881450d6600d485e872503a21c345438d448e4b0fc420080350d66021c0a281a501ce42f43e583f1080200d489986b3010e05140d280e701a242f445b8972806b00440a28d65181a357c6ae8d51010611ac01a8bb50e1900d6044801100c61ac405487050e121f843e886ed0e7600d46978305226208f201ac011006a039468a86d502c6353201ac07101120044031872503c601d46a78035007a082401983ab1ab51c960a2807117cd1bd65d38d4a8c5337746df85f11bc50fc63928e0d0e4a1d1c39281450d66159421a8725080231c404390bd028a1acc0d280e718fe0aac03183f11b461d8c69b8d1d1b7202040ac8629217d0fc621a8725080231c404390bd028a1acc0d2802101ce31fc155802f18f61b841f8875b0402020403185b720c643b4234873f1a9234ac3cb830502b21bd263fc6b10c8217346d887470dc335143708d2698f7347c3708d3898e300440a286b31abe35442b280111aba350c6a982010106355403186b10e1a358c844906320891f2e6d9875b9a8e34a4370c30502b21b823a3c011028a1acc2b2870c8e4b00440a280630d6602e422e847d08f61c3439290bd034a039c2008e131a8a349c041803902b242fa392c01108b711ec2008d5c886b004411d86b30d621f2c21a86f108b617c438dcdff20921d6a22dc4350e4a0a7c6e144358f96051435b86b30d6a1ac43a3871b22960a845cb8c0d011610d421c845b211d1c6e3a38011028a1acc35884010e36022c82484391aba00bc0d2471b88021f2c3a381450d6619c43328c71217a2e5c19285650e3525ce0318d4b1b9e36f40e88305215225ca38dc29f217a004411d870d0e3622dc85b820f1b66351c3608305166209ec51e48b78d66021c0a281a501ce034485e80110476018c041846b0be2368c68f88b71a711c6e008870d0d66021c0a281a501ce034485e80631b9e38944b9808122e61c6c3de8c798e1602a2638c6b1181a0a36044828c972f1adc3598b96981b00443b0476f9a7211bc6b5474784b60044200876f0e1a1f2c3a3476f818a02e4008823b028a40c45da84750ede17c4709474788ba031405c814500c61acc3588c0d217a069401680d101ce0a3c3a3840f209242dc6d88d451a4e020445bc30502b22a223a3c45d002208ec0318747010202a438487d10e3225cc2f88db31a8e22dc694497380c6352c69688b71b791d1e22e80c50172018c03987471b4634e404183050152433c4b94c0d818a02e4008823b0d661ac46ae8d6520920a2c85a4ba983a2352c6a38ba78be234e245bc305116d2e8e6e785bd1b45227635b86b30d6a021c042808b19e2115c43f8d5e8f970a9400881450d6e1acc3e58d59010e06840d2802101ce227423d875a972f021c0d081a50042039c44ec89d018d1f2e834801108fa1c3423d845d01721f2c040806301521c143f086ed080200440a280630d66357485e81a51a8a039c6938b638072056403a41ad860a06b244ec0cb037d1c9600881450d661ac46ac8dc3010e1c923e5d069054a02e423d84010edf00440a286b30d6235743928dc68e8f00440a286b30d62357c6e48725a1d60692386c1d103aa352485e8d628c4736ac37886b30cda199435885d71bfa16f463c45f380c636722b5c39516e111fe2b28e0287df15ac1f74279872a0fba107c6b30d62427a103d0e51bc50046008846108ca117c6068cf71541038e1aa83051645038635986b121c1004600880e1014a004435a80e10c9e100413c81450d66038c23f820f22961c34103841b0e8d081e070820f229601fc03182790802004435a864f01c61c340e680a90e0e1f8c3b787450e4606243598206841f11fc0a286b30c46038407180110d6a193c200827900fe018c358820f0de236ac3868b97011216dc8988cee841f038403f806301521c143f0874b01c6004435a864f04f21acc1078645190a2e9c1b782c0841f038413c840100221ad432780e3041e01c423f8407218e383a23fc0e300221ad4070864f080209e42f9914b0e1a073423f470d8d661ac43788dfd1b8619148248c7a88ff01fc03180a90e0e1f8c3b787450e46452c00886b501c2193c200827903121acc38684790e4a11fc103470d8d6638646e3864506aa2e9a2f9c0e300221ad4070864f080209e4107847904261ac435982790802038400886b50c9e038c1079049018a02e42f986f11bfe191463f85f121bd17ce13c840101c2004435a864f041e11e406280b90d620a2c03f806301521c1c3f1876f0e8a1c8c00886b501c2193c200827903121acc392841b040f2a846e79155040e2e9c243841688371acc32286c11909083e33686651c32175c5cb40e380221ad4070864f080209e435986b11baa376c6f18c71041e362c6f086c101c6073403f806301521c343cb87bf0e161ef43ca82790d82154c245862e841f) (ReplayFast.packedGroup 6 0x6ac4da9109082226b2071c6710cca0aec192821301c50aee109803503be09cc00886b719da157c6748cbd155a332441881bb0c9632ba0c7c51f031d084e59c803483d3343c6be81ab087e26fa0d6c6b70af20044359855f19d232f42b68ba0831b00440cb40e384e6038a0a2c3552145038e0088cc906aa051201ac6b1051a00d2070d107012900d633686650d6200d40708761039a084c6ff8dab1b861bc45da85f10bae37f431185bd031a2eca070c0e11ab210d438640e1886a084a01ac011006a03843b080e303d2065c3388665064a1acc1aa81ad1b66351c70e830516621b045438e1a835b19c433281ac83d300440cb866501c219b42eb80e30ec219c401a832506aa07a46d98d471c3a0aec1828b2883d3038c07087610ce2199401a81ad864a0d54139814580221ac46628cb7215633b2071c0e10ec219c43328035064a1acc6e18da31a72373c18280e307c22a1c3598dcd13d61b045a940e38cda19946e385d717460d4459440e18ce2199401a832500221adc35a82a501c208ec6ac8d5f197235446a98d2f00d6033418280e308f6031c04281451139038e6a88d2f060a10d46ae8d6309a60d3c59040e1806a03840d6807107c211ec5da82a50ce2199419286b70d661ad407180cd018e021422b81e91bfe27fc43f8d0483d31acc358835510aa21944368863155210441828db2835b19c43328325213610d407181ad04de379a0d6c43520d20d5422e90f50d6e15e41868aa903d2036c6d98e13035a386a186c6b316461c3c6dc83051a9107a622e851f155236e46be80db060a2c9405487070e121f8c3e887230e3206440f4814081c719c4332832500221acc6628cb719aa157c07140e1854a19c4332832500221adc35986b50d6233246e18dc91b4634e403580cd060a038423d80c7010a216c42c814588ae104442b40e19a721acc21a8dc71b9a134c28f8b4e806b038401a81450ec1063e35b818e841f0b0c063418f8af2063a0a2c2730289063e3598355155a2e842b68d7e828b0044359866d0cca1ac46628cd519c233b41aa85f1174a157c5da85d71756337201ac03520d103860088cc904de370201ac47b21ea11f422e909b002202a401a814501c2063c65c826f1aad063e23e8011031e065e1398cd4831f0c0400883ef0abe09bc6f7851f1be9038622e847b21ea02a438487d10e7602e415280e10da23542070c45d08f643d405487090fa21cec23e86710cca038418e90931b5636cc6dc851f07dd038622e847b21ea02a438487d10e761c1c3f1872308fa00440708355031e09bc11e8cc4831f003410081971b66147c6dc414584e20e72070c01104de335201ac70b0f7a1e5438387e30e4611746e18dc91aa6371c6e68d6b0a3e15b42a884c9031d00460a28035041e00441568389071a0e3c180831501c20c3487e846f08ea2e5a186c3f101c300d40088145055a0e3418683890742038401a8011028a0ab41c6831506020e241c7914b172e1b84237847d003d038601a8011028a0ab41c683152296083c865841b1819004601a81450d661ac422d808b002206940178439018a11d41c4838d071e0c04237401188b6022c01a80110d661ac40708d5305520a3c01884710871038607080111aaa354422d8035014a00d40a286b1056211dc1c4838d0c7a0e3c18086430be5116e22d80e1006a11fc05247158f7a1c52370c20f002208ec63285f1221d11fe01a81450d660ac41c4838d071e0c045df846f8d66021c0a281a501a206840d390bd041e11fc23781d31af911fe69881c91a91116e0708035002235446aa9083002200d40a286b1181a354c1588389071a0e3c18085f30c86116c31e443588fa41a2107c035041e11fc21a8747000d10d623f86e1028a00d421a847f841e03841f8c03507e20292107c035041e0514156838d061a0e2423f83a10dc31acc0438145034a03440d081a7006a4464156838d062a0c041c4838f229601bc0318b97133e1dbc059845d01022a2c0548d17007220ca23fc035041e051421ac2ad071a0c340088d56858f442c8af83970641083e01a81450d661ac41078087034a00b482580e1006a029421a845d0d66083c0438145034a03440d081a7006a42f407086b1056219041c4838d071e0c043b7871d08ce0b1c6a34435806a083c89486b3010e05140d280d1005a06840d390bd006a018c3588389071a0a3c1c78301133e1dbc04080a90e0a1c243f087d10e521c640f781411a61083e070803506d600446af8d51041e11ac84b420f8022357c0418035028a018c05490830e1230346a987d105621cec653838c81c300d400881450ce219941518389071a0e5c41b8320806b1acc35880350e36004401a886b1ab21acc0438145034a039c6918159225a08ec04180e11b56452c6e185f10de2083c8bd81d31c06106e23e8e0c841f117423382511bf90386008803510d603840e28d7281c300d4008886b1ab21acc0438145034a039c69181590daa1bb43f087050106018c054845d08d211fa01ac4350022051435980350dc2452c3a387250d621acc824808b081e00440a280630d6a100455080e11aba42dc0d28081005e10e421b845d08ea10ec054864f041e1c14322841b0d821f8463587750a8e12323a3c4771c191b863598035002205143708725a03e1c32370c6b10d6600d4824808b0022)) (q (ReplayFast.packedGroup 6 0x1f8489991010e52069c10941a197fa06841ca88b32119068667f8d871b7e0a6402080e081a342f40c681eb010e1acc0d280d101ce06846b48d671a2e0c140fd8045047a004c36c873e83431acc04381a501ce06840d381d1217a063410383950152423438287e122661ca4109c1ef02ae346c1488d1e840f06346d28d211b0e45840fd8711035907ae85e8d311a7634d40e38395211a0a448998d3883d3004466a839f226607a20b9d14b0d6201a443a8d4502e61bd20f4c083217a00446668cb7197a01940e8839503d232cc069815703d6076c674846901521c1438487e10fa21ca438c81f50282050c180854707dd07ae00890bd196e019404186b30342069c0f7872f0f7a1c2c054845d08d2159467441e980223324666912b195e0a541a78a3e835b034c0ab8140831700440c5825704b233420cbc273031d0656017801907b9063e0088cd0831700440cb803504e6062a0c6c06500ce34da0c5c189047642f40438011198a338465e8cb7038e0c140718ced0be244cc66440e38106019c00886b1054a117c05487090fa21cec071824303f208041478cc881c70a941624035802200d40718cb904ba355a071c0e3228600d2071c0e3073e00d48a586b1031637746bd8dc9072a0d545bf8b79061a106c70e861d0c4e2dec2f08b76831700d4071839f04c2452c0088ccd03d6106c0ca40e3806a00440c680350022062c07180352296426c12c81cd229600443588ced199211ac2f8835510d241f430f40e3806a0a8435880e308fa453a071c0350022038c0c6c25919a9062e12c8ce081c700d48a5825901c505ce23d825081c700446648355035900d601a8d57002209d465c4035806a038a0a2c011225d038e008913a80f711e42eb403581c600d433886650d620e7c0c580b5018205146d98ddd1af6019c1ca807b1c36077c1928d47060a2c6c1aa90fe828b062c06080b5006a038c358817303be0a2c3388665064a0e7c358818d031e35a46b58d7f1a620c140a2418f87de073403f8395154a104c37a806501521c2c3de875d031e17c411f8da2831f07346de8dcf060a36da0c6c6b10c5245348ae4173806a0e7c0718011031a33346d28d6d040e378c6f0806702e5062e01a839f01c6073403f80110d66063c6708db31bba38746bd8067072a07a403d8e1b031611c42b082130e5e1ef4385875101520afc6c8418b9af601fc35b86b30d62342c0dd8bfd035603144ee89d90ac218ac2b3884080f70044670806b1af638740e6807f0d6e1acc8b986c101522fa45bf870503161f844ee872921e606ec0f780c900f507a66ee8d7b072a38741cf86b50d6237241aa8b7916fe18743278b7a831f00d4071818f03d237e40c6423f860a0d4458d42138ace0324025806b03ea01ee0aa807a831b00d41cf80e30d66084c11f8395031a36f43668db90a3e21c40b9423f87e235f20c6c39f031a11ac03381cd00fe0de20c6c067039a01fc71291730a3e02a40c682790e120c043e8873b04d208f40fd8da0842700443598ced197a157c67483950d822fa20f4c39f039a01fc00886b3199a36946b682071bc6019c0b98de103d215920f6c067047d07a603380890d62031423c828f1bb607e41404173839a01fc35986710cca147c360818d07de2fa4192817312ba07b42a980a918a61e520c7c035073e038c0e6807f0cda199435a82b3086a063c0ca806b03d2021406480c708f2193c87a85d705760d5410987070fc61d1413e82010c3e36f213ec27d05060a442f8826d1b410aee6e78d6b072a19145fa41e9806a038c1cf84350d6e06ec0f48315006a038c1cf84350d6e06ec0f4820100ce073403f82bb0fc61c1c10942bb86aa01fc3a2861f04fa0a5468841e99ad633f41ca81ab12fa0d6c4de419580221ac46768cc9197a17c41aa9084831f00d4071839f03d20aec0f58195031e36e221ac6b10c5236946df914d1bc621a45dd8b790d820dc430f8de10fc61ce45da8d831bb5038e07182ab17f90fc628f82750319038e07180c30d62030488943159ad21c5c67d41e9806a0e7c0f440e3806a038c18a433380d601ea18acdc906aa3774359839f1af60e545df830d8d662dc45bf83331c350aee35b81bb05760d5418683150a3e35f438b8d0e862b1acc5b88a47072a0a54679430d8d6635b467f8de10356147c4e242bb8d6636fc67e8d6b1b9a06ac1ca851f13a907ae00886b31992333465e855f06aa15aa071c0e31b460d5401a8da50d660e7c6b4839516e2147c5df8db8831b19c4332831d07360fba071c03501c61acc1cf818d177e06560648067039a01fc0f4835504261c1c3f18723220207ac0d381950322036c554421388be02a20f5c0c9219907a635b85790d6636fc6b58dcd072a147c2b68be0831b00d41cf86b70d661ad422b81bb177e1adc3598579031a0d540f4851f138a2e0c5d08b71148e023c0f58cf2831b1adc2bc8dbf19fa35ac6e6843f072a15b45e140e3802233241aa86b3177e06b201ac6b1006a02d406080e3031a0a2c3b0418d9aa2019c6af80830382030c06080b50d6219042db845f031a0a3c0fc8cee831b357c22f80c101861ac432085b71aa2070403390da81c70634071801119c209bc6f740e384261adc338866505760c940719149106206ec139807f00221acc3588cc5196e33b465e8cc1195e019c182846b0082) (ReplayFast.packedGroup 6 0x25ce335834321020bda4a2c52d0f411e062488780916f1fac2bf87a30b451e06271913f09521e043f648b38a1e227629e857690ff14f42be4875868621c608b82f890db045c19f82f890d714e435f48698a720de2099c0e7033904b609980190259219e30e86c490cb0dac1ce48638c161afa42dc34906291ede1d981a487bf192c3db43d787ae00741ef485988920f7a42bc6b10d7d2156299849b0835210612787a30b42195425348378cfa1afa41ac49b06a120ce19d82fe8fcb14d4342858d084e0fcc3f2831e90630b2c1cc47e984660bfa3f2c6190a8a1b0a3f1c3cf07e11f8634086be8fb3163418f47d18a6a109c1f9479b8f361a9a3e7c2cb07411f363ea86a68f9719f412b47c982460d423e3c5910b1e00ca3dfc49b07e51ef609282fc8f77046420d47b984660bda3d9c34507411ec60bd81b88bf3020c04085f88f5f1f5c3db47ab90ce0d6c41a45f98b0217e23b2c2a922690026033876521f2429487d800903d91e9e041846b0c3d1e962a19059018e1e7e04281ba8f3b14d41fa479980ae02723cbc593063d1e5629e81be8e8b02443a281f08f2703cc0ce478d83a20c140a047378c1a1cda0e6c07f00ce073454d478583ba053211fc59b047d1dee29f87738cfe1afa3b7c5410d7d1db61db83b50cf1065e0cb8fd286ab45ac1aa476b8a8e07c232ec1fb03c6197411e476985be0bda3b1c60f08251d8601b80748ebf184c35f475d8d5a146a3adc1e10e7d1d4e095813301d20bda3a8c63f0c7a164c209474981ca054a3a3c1f101261d1637d872a8e871b741ee431986320c4c33c473f856240e239dc479058d1cde2c684128e6b188c37e473381ca0532397c75303e11c961d5872388f2410213fc29904fd1c8622080928e3b14fc20d471b8756410238cc6ad0a2d1c5e33d86be8e27187c80b4711856218fa387c53f0d7d082e1058238809f013c199470d8c1e1afa1c5c2b107151c2e01680ef05f208e2384c5b107b91c1e30184c28e0b0e3c1c146f58e8601d2378c5b10dc30eac1ee427f808207f4048874904fd1b761d883af0cf11b662a081ba8daf010414e86d686472d6c11e431b863619ac19140a980ce02a236bc07d21ad038603e80e08da7019c67746d180ce1eea367c04d06651b360e290c0883b020c20e41ad838a06b2365c1c51b29157e008855e80eb018c03a423d80ce08f204ac07d012909fe040827e832701fc0c9409180fa024220cc08308310fb603483ec8487019c121424180ce09020a1c065028505060328140882f020c20b409380fa024a357c7d90f9919663ec87ae8c971f643d2462b8fca1dca25fc7d1097d18a63e887348c471f44389461f8fc225121bbc7e106ed18263f0876c8c0f1e7c3ce46058f3e1e4a301c79f0f1918063cf87848be71e7c3b545b58f8e1ee22b5c7c70f61154e3e387688aa31f1c3d344c18fd21302297c7e90f6514b63f487aa8a571d7c3cc45298ebe1dea264c7970f7d131e3de872e88ff1f8c23f44c58fc61cca261c7cf0cb113063e4865880271b7400944bf8da6004a23fc6cf00250dde365801284a3018c128435586aa07341bb447180c6070c0b1803903520942237c54120c106460e1819088b7022482a4431811610c2051c0850145027e042809e85f71a0417d42fd8d020bf2219c08b086510de045843688731ac4301424d80de0932143c089050d0a260448288886b0224813441b8cfe130220ac6b30a55104e358860687ef1acc29643f58d6614ba1f9c6b30a51052e036814a82a701b40a9409d810a027204dc0850135028604280a0829b01b40a643f18cfa16d21f7c67f098d0e5e33f84c286f319fc25f43518cfe13121a7c6b10c090c963588608863f1ac430042f98d020be217fc68105fd0bde34082f6862b19ec357419f810e067a0cec0870339068e04381a2861b01c41f942c780e20fd2068c40f01a10b161d9903a857f004467442bb80223392150c01119c10a3e0088cdc8517004466c428380223332140c011199109f60088cc484f3004465e426f802232da134c011196509760088cd484b31cb40f742578c2a1afa129c155042509468a28074832301fc06a81a9032108fe2cc8032842703940a7c06d029d05460368150840f434c3a241eb809601ac71141e995f2118c2b687050fc21ca43ba81f5056e12320d2c07107ed06863568518832f3ebc1828f3881a300d4338866501a242f416340d1806a034454e81968317152c53c40d184e6063c137830101a200d415183970712078400886b30d62157c5f283571749034601a908301a105ce37c80e38fc21c82068c03505460e5c1c480b522b643f41378011198a33242f880e319d900d606880351bdd02a6849827b215900d60688de7006a062c068818f010606243388665217a0c7c11d839b07de104c054914b04a605cc6e98d7103a201941ca90c5211905ce04190bd1a6234ec0f5839502e502a601a80d10316063c13680a8831b01f414e80410121034601a818b01a20044670825d1b6609a46cb81fb1bfe42f46a38065060a08f439b87e10e9619c433283251bba062411d839f1af60e5458d82b904f644cc6e440d184ea07a2054c39f217a06343388665064a07a4041818904760fbc2098415082207ac0e880d1018202bc0548d69060a1b5a054c1d1217a06340d0912b040e0e54054908d0e0a))) (q (q (ReplayFast.packedGroup 6 0x395a0b6cd0b117a1aa43ee86070a7e19fc38f87fd0ac201bc0358d3b02da071441c8e9104ae35662f6826b0b6e3a246a9c1fb0da520e60358d53107209c41358e45053639026abcd0b0a21354e0bd84bb0a35352e1fc840107fe342c05f80bb00d6352c75f8ea51d82354c2ae8d0b093614cc1a88d5582f61462687c0bf004a343a6a9c06b07f210041ff85111d7d35461d284169a9f02ec0109029033d352e01280151a96179c1ee4d4b9a860ffc2b080bf017619fc6a58d2f0aba353629986be8ac302fc05d806b0d66158415f4d4b9a8612dc3b94d499a9238b40d78e669a9306c40d48e2a9a7f0fe4200867f00d6063c75284b71a7e351e35f8d43804a005430985ad07b534fe20083f900d63a9425d806d1cba391c270848b1a1622f435487dd0c0e350c6958d3b82ae15c2689c6070ae11cd604987350211343e309860b0865342e0358d130d5a342c2868d0f08020fe475284bb1a3a34ac2ef880c9a1f14343568d0f1a7d342e038806b004a005469d8ea71a1634d269dc06b004a005420083f91a7521de69a8ea690e721cc24588769173184c30788b89a8b15fc2d04d4380d601b40bf4d3f8bd634aa69dcd0b1d4934e64038d2b090a184c4014d3780e234dc20084071e2134de038806b1c960fe47244d1d80da01ac68e4137827604dc80d4d358802101c7ed4d31804a00542d683dc9a27344c6918d2f80e201ac7658401201534b6038806d08023d2c0ae8f869a57201c24588129a27349c1a58d2307fe344a694c07100de01ac1ff840b1d25349e69384f30a062242693c80709d62012691c0bf0176158a690ceab02be397268ecd1b1a3a391c036806b1a3f055c72e4d1d80da346c0358e749a37346c0ae81631de1346e77c81591e3d345e30684329a2b05747be4d1380e23fa2387c6130e1d344629b86be9a1f01c4036806b1e6e3a9c0ae8f78901b20341f588049a1717a41ee47078d261c1c8364d058ce619dc10c4cef83ae1c860ba814c82e7073c0d7851f0e4205cc6774cff93e613b45004cfd83f607b267dc12f025215041bc4cf788f60692679c44919e30eb42184cef81aa06bc0c945258a4a2a32676c5bd010633a610086d293cf06ec3ca80e715192506196839c91fb23f44a088cf0206279a4a0c0fd020a250247ec8fd133603fc57a4ce58faa1e8c2d04ce1893a0f6a66ec3c519b316042d04cd58a7a15e2195c32b20d517d61e185a08b6b15242da86550ca617d485086c299a31ac400f82b10c7516d62a485b50a4133361e2884099931af4662c1bb0372014c04f4cc185c6044c17e45218a92148265ec50b10a932e602b80a2996f0e6c659c2b50c8d1f0e7478fab07fa3eb2325c64b0f8532be1dd8396994f189c79f4c9d81fe2eaa63fc037217d31ee02187208993132405b80b5071a0e72638c08b010a185422b44c38986319630084a698a718042614c0d8c221afa5fec54308ad2fd620983250c1618fa317cef91dea06ac76644c9899218bc19c8359104918be41584c986b60ce41b2884888d711ac31784c911612f9e1b9875897cb3c941828f8a97c3124c2544bb58d2e416a5d5c49109d212a25d4c27b08223f1479883051f492e9e35e81ba974b171c33c4ba38b02168a3efc68b0fbd1ba637483088fbf0c2435386e98dd21f7a5d0c26507412e5e04280870a7a06ea5c1c027016a054a357c6af0fd92d8e02b809e96a7194432a84d8969f085410b86789673020c234861e9663075487d4b2583f60892591c33b15f3046c17f4adb8d1a1b1255fc4071fbd2ace2038f08955b11ec1634a9386c22a4a3f3c7e70fa52aa62c09024954b408c3524a73979e0d8453947af8f5e17da550c6470dc61f6a54ecabf06be2cfa54dc3250c1e10c2545c037087e024a53cc40b080e3d222eac5d5049927ae37a86fc937f183c21c40f381e62a32449c47f0ddd1ede0328892840f0ae4103906e8f23075c07681528c0b11cc3db438383b20aa41c145b58c0a1fc43c885b50c3a17d432886c2933f032c04f478184f618747e443438d361e043358343133e0d5c1ac835b14320d6c1ac835d069229e44bb499f93d61a6c3c089bf151619ac1a18adb133e2b3a545c3490a1e060c1ce83a103ba2a1e151838c933f26fc1a487810d36267c1b3836512f629e61ce83a105460e3405781d903ba06e40db817f0a86012c04f499f937e0d243c0866b06862b2c53c899f13220da450b499f873a0dac89f87eb049e1e3c4cf4a798cd61e041a189bf06921a6c50b836913220e741d089ffa2be06e24dfc7810cd60d0c4df836106be285a4cfc5410a8614dc5648ac7133e2b324dfc66b0f020d0c5628365147d267e24884e3094e10f4807434386860be24b9c99f0a961df480c86c28f0325cc3c089bf13fe2b141b08a1693ff1e044f5c9bf06ca0d7c51f49d995b60d9452a49d5959e0d9452449bf86920e7434d83a105460e340ee86ab04e606123c0c97306ba0d641ad8781023225da459c5390af91e064b9835b06b20d744bb8973137e0d241ad835901ee1a6c1ce83a106d60a8c1c681e11166288c50f8a1d0f0228ba4e2c6e50d8926fe1ac835d06ae03dc34d8ab313262bac56f837302322b743c08ae3136b143c43f49738cd621d44b9897d936a0d5c1ae835b12f926d64da89bd06c225ea4dac36306d228fa4d6c57f0b45267e24884e30951) (ReplayFast.packedGroup 6 0x34c441b438b801e00440388025002a0e2c3e58d348717003c0a085610f4e22242b9838b002213842f9867f0a12201435f88170d12100435187d50fa61e8c1668b530b42184440445f3802201c40368021002a04bc095868105ea069c35f8d3108023d1c7cf81c50be5184630a86111006121c4094889802201c40128015109a20e4441c4011ef121362008f828f4f004401280150f4e3e1442687cb89760f743e583d8909b05ec7be483989760f741ec817b0f97185424047a7871601c40368021002a10048028fe91e9a12ec0bd81c5025e04ac17a81a70be63e8a384c025002a0f743e583d88be71cbc0f1438b80220094010801502aa0e2c25d83dd07b204ac33e85bf8c2a40a21c5c07100da10043d341418b7e342c00781410716100403585f30d970fe475245f38b7e342c6aa800e8b7f0e2c20085bf017e02ec03587090ac63b2a2dfc38b0ac2342c454806b111213ec2f985bf07f23afa2dfc5611a1622a444484fb077616fa2f9c5611a1622a444484fb07160ff444485bf8b7e1aa21c5c5611a1622a4038806b071617cc44484fb1aae16ee2dd8ec68be71b2c007838b0ac217cc403807100da101c3d3c8ad1e8d1b2e00786cb1a1601c40358d551d4d1b2e038806b0d961c2476346cb871601c438485bb880e400a1c5c5610ff2003c05d807100da01ac3d384bb0b761c247638fe71e9609ac0af8f871a5a071436586cd100e35d41808465068a3fe41c5900c8f4f342c45487f900e201b40358025002a22241ee84fb0a223b1c7f38f4b04d6057c2f388a709061b347c347098ac2342c454800f0a0e201c2f9c119023e207c1b3884c8b7701c40378d291f71057e2058fa0801f158401280151a6e057c00785a591020f6c24385ba801f057c007807100d6392c0368ef30ac21694403815d1df916962b0800f00e201ac7258f0b08163c54356815f11521fe42038d3700de3c0c03081550be60f3c44885a5114117ce038806b1c96102c78a86ad0a2116ee2f388a682bf003c038806b1c96102c78a84071a6e349478b806d1de609a42b98efd02ba0ea40af806b00e2392c0368ef31e2a3bf40ae8f0b0d5a01bc78188170b76145a2dfc7d5049e12ba2ddc7f300c20f3c40288090b4b1a2435187d50fa61e8c1668b5309b2169424b8499007607ec44981e2875301c40358e4b08163c5469b8025002a0f641ed850b1006121c2f38812801f1004007415f8a1634e2007c06b1ca217cc035806f1c8601b471d8e47017e38fc0e2815f1c9e34dc23083f90d5a003c1f584d109ae0ea41d3807d010601fc7138e4d1c7a149c67943a980d6393c72386ad00de390c0fd8205040639043d087d30b62169435188ae874f07143694203840a080c260400f80d601bc721806d1c7601843fb8897074e1c2418290fb06a643e400780dd01be0fb42df85bb0f4d0e9e2de90fb21f20fb400783a9074e0d4c18383030f4f1a8c3b8c4c10fa5057e0af84cd10091c561ff8e4e8be701ac728806d196209a40c085f30ae6142c69c8d368e131d6444c45f380d6348c72845618ace000a240c021002a04bc09581ef8d0240a20f2c5f30fb904de030907b11621b4c23f90a50b7e16ec06e80df047a130409b87d30d46205a0d5c07f221105b619f813081c7009400a87088007342c038806b02da000c753840b1a6a3f9c0718f0b028312ec28840e3800601ac03680f702fe22e2001c16d00e201b40018d2b1e99000e685848b090a05b40f288bd1172220c2888155080e102c2408561017e02ec03887151a6e3c5c77e84b70aba14740d580e3001e000c06d8ef70a4e3c4c20b86f50ee1038e0388efd01c6078c1358efe81c714740e2806f00e23c0c05d80610dda1bcc85d80e3098e1e340a0819303de3c3c1808ef7071e0e2c2938f190f4e3c4a0d5c67f00e2069c69f8ecf03563bdc293888d079e20e422b4d3f815a005404e8d3b889e1afa38acd0b091612140b681e5117a22e44418511094a055420380bb015a01c401080150072034c6958f89200a12c425b87351dde1c540d381a9013a3d9c22483f3033d1c5603780711f7600e408487150de61b5239ac1b10e6934ae0f28d0b091612140b688bd1106144433f84070816158405f80bb0aba126c2998351111a0f3c695488d804a005444683da9a5f34bc7a881af1db134be0d881a91da9220e203840b0ac202fc05d80711c2a34bc801855d1106215429a8d399a621afa45ec0bf0176079420588b902f634bc2ae848b090a05b403884072006220c29a8e150ac2342c45e8d2b90721afa45ec0bf0176157429a85611119220e01280151106179c1ed48b983ca102c0b684850ac2342c05f80bb00e2146470a8d2f1a5a15744018d3920b922b60ae8f82911b19f435f86150c22220a439c5ad0d7d2146038806d1e46056477e48398c2622e445e88ad0b02339435447fd8d0a1b0a303c427063d07960b6806b00e2348c764416d8916342c1ff83f91a9622f435487d5049e05b44469051112905b620083ff00d605b469f8eaa82db122c6a5816d068a0cfc439835f10a105b6685848b1a9622f41ff86a90fba1c7c24288830ffa0fe4200848100de01ac69581e502da3a5475f83cf0bda09ac2db8e8d03f61b4c0e28e7c82db342c3fe88bd0d521f7438f816d03cb01bc036806b1cb2397c0b583cf03ca17b413585b71aa6)) (q (ReplayFast.packedGroup 6 0x42a280090af2008400a85390a7a34dc0bd812a86fb01b403583f91cbd0a862a280bf017601b4035802500421acc13790b9152e134c2af888e85170574134c72f00e9057e203815e812b0a7404a415f88020024007800100e23f6c788815f00e23f6c3568f1102f6151428b84b90af1057e3568d5481bf134c4024009802a009400483db0b5a003c03583d9097609a4005c4b702d900260af800f001212ec06f400980020a2c236806d00d6100471d84d30012002c2b68e3e801701ac15085b11c8201b471d81d30876018400583538dbe1232150c07d0106389c2248e4c801701ac0378e4303f601b471d81d300c2189429585550da6190c05f80bd00d616dc310863f1ca50026145840102be01ac00786ad000201b471d84d303a601bc721846d004a00541ee82a10c8617b42db826b001239041f681fb00161b4a150c4b700d609a40088d4711290a2e0af800f000201c414582a10ada3bf2150c07100d6392c356806d1de6074c231806f1e060184012801506a60a8487d862516b614a41be83db0876123432185ed0b6e09ac0f681fb1dfd0df62d88eff0d9a3bf21a9c07100d6392c231806d1de6009400a8efd02ba0d4c1ed83a90b621fe43668efe86a701c40368ef300d6392c0ae81d30a8a018421d853506a63b3c2248f1307e62ce424d86ed01c6078c77f435380e201b4779806b1c9605740e9846300c201f401b80e103d20d4a1bdc1fb04790d4e1388f04854302fc038807d01063b3c6798f12851701c4035828f02be003c01280151071090e31085c083e71b9c354415f801e01c4035815f0976391c2008f0a82bf057c035818f0e1105b600886be82bf01ac0c78011001e00040388025002a1af425b83d90a7614d42228d4f02be10047f28f5b0a3e226c2b68f7882bf01ac0c786bd004a005425b83d9002214d46a784450a763aa4734851f113615b473a414182823a9c2048fda8283100c1fd8ea4801f057c000854500e20094010801503e6090c2bd8141001e102c7c384071a5a15b48018807097a0f642a1816c828315142bd83ff080205020afc0010a8a057c14582a10aea0502150c3ff051701c4035854500da3b1c7308569099615d4448415f83e6100420580710a8a01b47a5846304d6057c2ba8f870ada1fe4366424380e2090c200840b1e29090e038806b0e2a392a0f9c07103e610042058fe6828301b40358e7d1cca15b42698890801f01c4036806b1cf23b1c2b78e6109962242000c28b0802003c0a080010516102c03884070486400a145c0010282003c038806b05163b1c20282431d7504f609e80e0851701ac1ff83f91d7e090e121857c827b200409e882e85031f9c1c34243804a005425e82018a760f620f9c07100d63a9c1ff8eaa83cf13143a64139853a422a09bc1fb053a038404a83e90dfa2d6c0f640dd852a0a747414011804a005433f867d07b90006008800f00d6009400a80dd00020afc75683f902f61f2c7604001801e050400880dd00d615cc1fc800102f6142c0c78ccf1a723a92000c06b004a005409b8001031e1f2c752413780de01ac012801504fa1f2c7484001817e009400a8137000207cc25d83d9090242e40f38035203a04e20f9c1f300d60a2c35f400180021184056806d00d600541008e5f1cee1ab40e282431d360a046ac86150b5e027c74480411c690a060358352826f01b403581370402397c73b81c50d5a1184035806104863a6c040861f0df20a041508d5906a719246878ec319da3af2150c0bf015a01ac01280150c2a16bc04f84331d1238d475e8299087e0252140c60b0c1a3562121c0bd00d6008c144860b0c1a17f46ac80831d79080625d8d30826f02f4035802304861ac414486ad026e0a020f9c021002a1a040f941378402020423084e1017e02ec036806b004a0084121826f21720a8454b90fd074a04da121c7e1004200543b9812e83e719fc09741e7817e01bc03580252172034606882a0827301ac1418ccb0d7d037e356817b0a2d037606e801100d601c406f8ec8825317fc14440df817e02ec2b240dd802201ac0388ea70d5a3b2473c806d1cc207140378e9300c217cc094889711321a141c387d50fa6406436386c3060a11941a990fb001a037406f8b5b11c616e4121412989c201ac008807100da39840378e93001e3a9c0bd8e79038a1ab41c580bd017604fc094885d027221e41388ea1072a0e24759413980d601c41968ea6825301ac008807100da3984270806f1d26003c753817b1cf20714356838b0a2e12ec75d86890d461f6c3e9856b20320b345a984d9092e01ac038806d1cc204fc76485f3038a3a9c007856100c2008400a81390d8e2184241861f0e52079c4298129034e0d7c0f941e7824a0c9c41081e710f504e6035807100da398409f81391d9217cc0e2800f0ac201841c9848318f245ac1be837b06b2079c42981251041120e23284830b8223042f088b4872701ac0388ec90be61b0c23283928be701c4035808300fe3b142938e6c872701ac038806d1cc207140378e931d4e018430f90fb0e520e4c17a8e8b009207ec25f439380d601c40368e61038a008400a8129034e0e4c0f9438b80c21fcc40b880510321a241c387d320320b3436386c309b20c1423284991511004620380110282003c2b08071004a00543d38573071605ec2858d3507ba) (q (ReplayFast.packedGroup 6 0x2c0048201002201ac012801504f2113403584011c5a113c008820100d609e435f400b80121184200800302e6000418380bd00d6008c046803f0016068473d843f01ba40dc307828904e239cc135802081bb01ac0378e7100c2009400a83db100616c473780e107250086035806101ba04f2005c137004a02fc85c8173060e000c005802082770f940f64137817e009400a84471a2e0f6a070c1fb012a04dc37e813b064500860088d31004a02fc04680212172005421983d8804334c4012801507b240dc3ae4003835a05cc001850b060e00846988201070605b2001c009000209a4010846102aa034c03580e11cf6020c0cf800303a6134c3db419f84d2002403580bf0176224426985631cfd0386004800107161fe40aa80d300c207141f381f506c607c2010c1ad02e6009400a802107b20f6c285800901c2220443e84d30005038624284871122229c1f585d91145008624081ad089205cc134800900d6009400a802100fa38b41c587f90a160f743fb83eb0bba1fea010c1ad0892111421d8269060e002400080f7017601ac01084cd1ce638b423080e103a6072c73f8e670a4e06fc0cf40e1807e01ac03080e1053a132a266c1ad089210ec13481550002034c00480bb00d6018401081c5099a11841c583a907ce134c0f88e39034e3524293819e899b07140aa8001007e0e2c0f244cb84d639ba1d4c1c50f6d0e0e05e80bb222e00d20d6c00904d20c1c0bd81c502aa00040698061035a0e2c0fa83e7068a1fd20d6c06b04d2120400483a902f60e541c781c502aa000405d802107f20e2c75881ad03e2069c0d4819d1cd506b60e280d300d6018439683e721a2020403f81ad1d3639ac180838287cf1cb439490d10c3e0f9c0a14483910e0fac445446d90960fac427417380121004000846d0012056c26680f700da01ac0b9446d88da01ac00080f700da060473e800907f20e2c75f8807040215f2240c271060d11b6035800102ae39f2183c00101ee3474183444d90e60f6a219c4450d7d10c62858804860f09a4035800908c200040368e5d01a601bc74780f7017a02ec030817f1cea1fcc0e2838b060e43443c681ad1d460c0463c84c70e0a07d2183c06b00da39740e2806121f50b5610086be84d3100400440d7804a0054226843281230a740fd86d7001a0e3c37e862916b62c9411e82eb06020d32006c29d01210026038800d1ef200241388f72814f12941ec4009800201c400680090176008405381a701ae067469740d78002002400680a7034e0c1a053c07100da3c8c06980f710a201bc7b786d50dda42ec3c68f810dde131416a80390212129403780711ede009400a8023080e213407183dd1ed6167c0fd82290522116c7b8400d8002002401c807100de01b40b1843108da09a405381c5038e3cdc7958f33080e102c1c586d51e8e3d2c37686ef0de61bdc356909905aa1314263852903ee12042528109001a035c11e87df1152142c40b448180da01c40378f2b004a005407183d907ba3c9c21d859f03f6123415b822884d30024000816300720e2c134446d88620024000803900e201b41c5827105163cda1c5c567071510c601081a7017600040048407033a10c2219c4b707b110c60d481a702c601c4056806f00da018400a8d2f1eaa3c747b1809d038a11247b2808308be421c36a43e98716207a145c1c505150ef637a872c801301c40358001001239e41f4856700d601c40368e61038a034c0ab814321a21cb41de43e980d601c40368e610002002473c81c501a6055c0a190d10e5a0e2c1dec1f1034e06c41838e36871715b40014307815a005404d42058362024a0b9c18110090026000806b00e201b4730800902e63b1c26584051d923aec100807100d6336c14780f7017e02ec35f8d3110aa1592100c025002a14e4100417380d601c4000806d1cc205cc0ab8e7882e705cc035807100123a9c38c85390a1201ac0388cdb051e1afc1028803090e204c6a18d0f1d7610f47624205902e1a24038806b017a008c30a860f1012200440882890b023a7414b902482e7138403580710012000405f80bb015a009401080150a16143c10285730a6214ec29e8ec9033e0f64218809d1cda3aec7628e37008e05ca102c00100d601c40048e7919b60a3c05680150af21afc2a28d311d7608140d381b1013638da102c001008e01ac038806d1cc20714004856701a601bc749806103e21cb431190d1021206b424883bd06060c1c26c87890c06238c3ee82050d521ffc25f434b8a761d7a0f2c1b10e8d057e01f8734802719cc1a8400980d601c40008ea700120d2c035807100023a9c0368e6102be3b1c73c838b0ada1fe423184cf09aa0714069806f1d2603dc28888a903ca0eec02386a30fa6080c00988a7090e220429f83510ce60fa42f685b70da50fa630a826b07e1004e3fc80610c86004c2f388a080270f0c1df848d0a52004a1c5c07100d601b4730815f1d8e000407b80bf01763b2468580030aba1444454849b0a661a241a883bb03cb1a8c0f2840c82bf132c27584f11a1622a2004c06b00e201b47308d271d8e14646858e7902ae15b4403400182be0024038806b07160024000417b80e201ac73b800f87f239e2000cd37001e05ec00081a087530fe474f439384e239ca000c15f001201c4035800107171b2c7534001801e) (ReplayFast.packedGroup 6 0x20ee1b28a64907304940df483788ea1572417c36114f910c62ec843090530d8454a47e58fca0fd2411cbdb06c229fa410c4751a05207e30e878a9033139427e894e902f13ac281893a9027186c64648118c3a1a44361430985a60c22406c345030d20261a2839c900f0f0406e4805803600c41ec47af8f5e1a92401c5011861200630e87588fff14045e447fb8ff62c4427b8afc8ff7140427d8af28ff31fec27b85010ff100563fd84f70a02252400a8c248ff71ffc27d87fa8fff30742788c2e8ff7139462b47f989d630923fbc6850d161a1c5af47f5829a0c6a3f9c591045a0fc23f4c5850c3617da3f3ca1f06c22b7a3f2c4750ac51f663ec8b0f0a8e2c2a3ecc54b0a922c023e5c7cb11f613d458147d794560d8457447cb8a0a13b447c47c98a0e13c44a741bd810e02140de47b78d161a2459b475d8a821d741bc47a7877200ca19ac109066a07c23cdc67d18191e3630e87fc84531044114478b95420e1a3c4c36506be29723b9c68f0d8910de1d684368bb30d7c2ec47718196026a3afc54d0a92315a3aec351023214623a6c1b506a11cfe1b28a608e6b408c351473186ca25fa2cbc2470b2e0862397c05d00b20d42396caa519b11c662488715878a3374385cc650f511c262a190728ac31584572470586ca269237bc6270d1a1b0a373c3c710811b5636a86df86be0d9453446d5945e0d8457546cd947a2a1409f88f08d2b03fc48245d58baa1ea2325c54b0d8518ee1f584f10c761a9a296c52d0fa518ee3ed856b0b8118e62bf8687204918a61698695098118962c2862707c5184634e83208c070b2c32745fda19228ba2f9c4e7130517661b28a628bab180425745b58cde1afa2b8c79b0ae1169629f83d10f9115ce196831a8ad300bc00e812e8ac30d5c569455f959e0d5c57143e987d210761ac841c8aab0b4c17745358a9a2c0a001c5850d0e000a295c6010f51149623b82ab051200c46c244ef899e0e4e1c987ec89b3195c25444d588ee18f2269c7d50d51133e34686210d85132e2658c3e899b2acc72344cb8c4230da1a4c349073912de30e86271915120e30e862718711206082810311ad11b62a68c50889b0dac1404447a0e20f1442087d4888b01741ee4435957e3aaa219d075095d04de09b81848863414c573441d86be2db21f4cac906ae2b721f3c61b18790f963f386a687c70fac2e043df878a41421d3c61d0f150e4e3eb83868717188456d433187be168a183c331060d0e0e56b835d13410df61be836706b2271a1becacf06ba26621bbc35906ce2702198c35f06ce0d644de432b855618f2191c6850d162b0a183c30706c60d5c4c8430793260d7456242d58a7a279a15fc1df02a50abe30787e4854f039438542438d1a090a150c067166109a6347897281c71a2407140bd810a02f204ac041012908a630e85b4840b119c20e4203807e0812100c0ed19dd02fe15785d481770ce43f4406b817601ac038828f0d6602fc1508565057d079630687d881af076c06b41ad822e0caa0d0c2a70869067e02a823882f70aac063417386d60e7a09ec13d02db0d641b2882882d7040c5d5413d90460d6c423413b953610e209bc1510e92061a07dc059026103d64fe835d173d038e273849109b9038629c841a81bf1a4c344868f19450366325864681af03d429240bd80d6032439f40ad8b2e00ca010c685004101b62e68cf680c3183c2cc8425063d009631c80c50c75005627484ef09ea30ba008c05106650026343857f19ca1a92001c7710d490006004800300021004036806b07fe3992000c06d00d6000c004800108023952000c009080200440018009000203dc036806b004a00540308e29036202b405e83d907d212dc0df40ad8002000c036806b00c238a40d8801101ee0fa4037c543037d01860018011001202f41c58061004a00542d2406180d6000c0368cb5001202f406b826f1a7500360d8800c80231384036806b00060c1c004800100de01840128015017a09a472c84610d5a02b41388e5b002204dc2d68e6307b6020c227826b1c52395c01f829d03f620ec40080d9105d0046036800300d609bc00480bd00220b5206cc3eb07c61a2436981ed0d461ce43e987dd08fe0b3438f80d902d6072426d40ad8ace01b40358025002a142c72a83dd07b2038c2cf843b1cae02b41388e5a815b01ac036806f1cb207ec022815508c202b484c813b01bd02b6035806d00de39640fd8045015a005437c87290e621dd41028229091a38a415b809b034e07da06fc061213207b42db83eb09061fdc1bb833f01f611b205ec40106f9000e00484010005002e29f835080070004005800302ae05ea001c00302e6002406f80bd0a31037e0018173060e037c356881681bf000c005817309c2002400080f700e201bc3508805101a145c26984d70a720d4435186690ce61f4c2eb90190c321b0c40c40dd8926129a05ec0df1a15008619886c28017000c0048001004a0054005815700420f6c401880d090e176440940218002002c0ab838b038a10ec0108023807e0792010c173060e1ab40018021079e145a010c0010016055c0018173060e1ab440b838b100e1fcc004846108021384012801507ba10c41f584d709a21a8c3e9826b004208040e2801100de01ac6a9827d1a7638ba010c06f00d63a0410183a68017000c0b983070342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc3b74d8785920e82580c67f10830c7419081dd16020532051c8410f99014e02980a29b0b14fc1e783789b0729845f9827b16ed35365348a6107162992112c1fd00760a4415c81e704491b5e1ca86d68ffb19fc3598d4c8eff15243fe46c78d1e1dfc3634d7f89221a3c89f854b09c61dfa658c50b07dd0cd606981c50669012e0258cb09af3337427d87348f0f413c24887869ae718742fb4d6d9aba211a3a7c47d1ad906be6bc81af1ae5131639c8b5b098a1d3c7024d7d8a820d426bdc3290ed118c631887969af306c46b94bf797ee2ddc1b98b3c9aeb14fc1f746578cae13726b9ced703523b4a0d7c1af1e9d35b6158863c9a4334840b3815d1e7521ae33f886a877b00dc1de4d6b969e0a1a6b4c5390af1359e138839e9acb2d3c22d4d5b8032356a6b1ca2b1ac30d6452841df83be05426afc08100fe3b426aec1fd0522081a6adc02f07b5308613987b281db03b46104d59809a04ba6abc151029e02bc6aac0190665019e03280670615353e213879c82d7093c0b54d4b86ce286a6a4c3591481351e074812e9a87049483546af8d5e1b1a69fc62117cd34ee358860f0e2d32de3108cb69a732d0c433446388c607548464d3787020e623f7c56b0fdd34c61198d2a96870dac5a14d2f885e0fca65bc9ad116e1e8c1b587c1196d22de45b838a9a5b0c9c8354d2b864e1da23c5c463211917fe30e8c31073e0ad43c5421797f20a1c10b831e865717fc1954d299f620c147ea4d2781a6126426d4d159e7a34547564d23881e0c7a3ddc5410f7515c627c85709a3f0d140c24cb38dc632ca68ec6750cce0c82687c2d109812d0e15a839a85132d3c144400d807e0032544c157168521362a0884c8a4b17fc29247e38c2a1f8a05ec1e1017926f629b89bc866f1a6c19b8d0e83d307240f4446b810611aa22ac0651511114e22a86bd08a52d0e0e28b42800b1cf43798075000a07b243acae710e9346e595835b1471345e33f85171be1343e28783149a170b8c17c4cf38a160382615c4fb0a0230aa677cf0d1d56056479d4ced816202cc31e4ce58182030c31e4cc19f9a3e5c36b8eea8f3f021c3cf4459810a022c22c4147828e0c82658c0c9013d322e0db8c798f2205fa63ac591045a091410c490786de241a56ec3d515b92ffe24d849f15192cbe02d812e95c30b9c546475f8ebe2b8463a4993965e2ffa06fc0df13252b8e11b8ae2980f06fc0dd810f180d31961ab8a16917313ec45c4c599a3639d468f8e4698a30f3424e8350980f021c01942998116301a14ac2951f7a3b8c14c8f92852b0a54148829d1dc10a5676d82951f2131361b8836f1461312e141901d006930f61ab8a4c937b066c4de42a58ac60fda14fc29f054a10e261cc29f050d30c61b587589843075c0a64c0d86ae2952104c209228d2cfe0ec8a8c80d701ac0dd81bf010e2cfc073911900b600d4603c3ad00652f261b2835914912f061ad8359145d2d4e06282869687034c0a14b3f806200b43598a8d107e030c85c803496730c843c2831c8acb02bc2b24b3185621902575caeb155d2cbe5e0836d16d1220e4418e74964b066420a46e98d0a1ba48324b1186b60d845bf4ae3a05a2b9c5884a95952a2b8a588c10f05f12c3e1d58ae6857f0afc0bf47c98a021f22581cfcf1f3a0a447e34b0186422bf6078867895d732a413d8bc08c67104c319828695d3043c0194ae785c20b8c0194add879a2b72572c2e515c92a3e54784f714e92b96173803295bb049456e4ae396fa0dcc5a14ae18a96313256eccc105fa0b840194a9b824a0bfa1c9c5450725200e54d84fb10052ace08b82fe954b0dbc1b88b208fff13ec3ff4a9b988e13dc64a49579faa3f341ca8f7a924b0db4492484b9096255c2a6894e902f13dc40b495d92ba151c4aa4a9796da0dcc59a4a9586e20dbc5974a1f8d36287a075c53d0e2d03a607480eb0cf12a162a081be943f0b9c18e49e78a6e0fca4e3c0e7037526f6251841493332b842a68ade93271a1c631439387261ff24b9c6b1120314f435f48fb91f613f4272895491f7309c279894a91ef23dc27e84e5125123de5e384f3124d22d645a84e7116a13fc49448b5978e13d449348af916a13f445748e58a0e23da46bc4fb0a0e24ea460c8c109ce13fc47048c194da13d446f48bd89f613c461048b989e22f1a0c0c791030122d661284f3129122be2728952915b2cfc497813f17b522a62c085f482d30ff40b448a78f2206e2451c64506a522867c78f990be23e5244dc3ab061922663fb86a2912f0ce43e7483b827e3cea3ebc7d71075225643e82f691271874550906487c7186c1f1489192021232361c68f0efe1b0a447c33d073915960598564911b42c44d6488b8a82106a2cac50711c902b62ca80ac91130f241a8477f8efe136a443c3930f19220630e829287cb1a141f2487d845608c4019487b868a1f3a14bc23105f90a4e14987c10f461ed45d18297108d21e63519023174521463d1824f1746214425448738c2e1afa430c36111d51a46348869718b1204e2a68c068f130264037455f8f12157a25bc4b71026324a42ec1890371214e8868ba290a303dc10d82fc86630954190429b84360bda149c5810c8e0a4c14d8331108d1f5e1af87d6907720ec574484f8a92152c625418b8a92062a426c1190a1a106a425c5490a962532423c5810bed) (ReplayFast.packedGroup 6 0x2a8414885f68f5f1a1c3d749a386ba0d644d14dc59b8a3a8a60ec159183938d60d08a7b06391e4e0ec87928a6b14d45894a8f951e29be27d8a6e9c5f166421783249c5b1af42094e0598d62354082890299470d741b48a42919b0da44664a6f9c0a29ba64fcc9f194538ae33b849d093e21f43de45f58afe17d203cc07904ed38a670185d69c4f361433987e293df13ac24a85470e0d267604a90d522051206240899d13de03f457f46f180ba1bc25accfcb0c8a3f62594cb2916b10a2633586630ce219dc144438387060d641b389ce81df03bc57e419d833a0fd24cbce2715960d744cb4e2786ce0d644e14c898bba32225a8c68b0d0a2d42387c67f0e1d321e3af8c869817122c2438c0a9c3b043408e80329aa3119c6a84db78a7238722b8c65f0ae1357e0bc86ce911314fc44444778a6236da195c477065534de1978d3681bf1a8406f47bf8a661efa318c60b0c61349e03e8d5e83af075c84a46338c1618ca688c6890c752a1628588b2915f046454242a780320a9a06fc68501bd206640c88ae976f0b1422b417b863e104c23d817a82c3149c0b048b18a7615f20e8c06503a222c22ddc5bb07fe2eda2ddc5bb080a102c75d45718cce19d43368c94815b048c08880ac81470f1c27c80a286db1acc688425986da388a023c4910d1213e435385710faa1f4c12782cd1b96413c26d8d27008e07140ab81070c460962712c6130ff9388e16c8bb49c3b142420d4ca9829a0cdc0a943df99520f7a6e3c50b0f752a8655086a490bb124c5f0852301ee217256ac3f915a915ce1258572900f13ec4034cab8d32216a41dc4f5107532a629585a0994b14ec2bc4ad58afe1702514ca2906b62b52650c3d707ba015c81b4c9f993e32843138ca4993f18743108c9e9947328c655861b195131fe6e38ea282bb3dfc79f815d1d5d307603e806318fd13160fd829d0082131249fcc2709fe2552267c57f099e1fbc12148d788260c7c155863e903313c446b4817902e206449f84f31839386e29f83788ad312ec2b44dbf80b636fa70cc9db0ed90ab67b68f2902ba3a3a126c277055a093270bc33d1c270bdc33583149c1f012c0bf4a5386b2294a6eac60d1ba9383616c88e29c0b13dc2758a6c8dcb08441744389800238141c481e105620e341968d868d931b9436447a7824612ec3d34389856207841c44e09838a07c2702c1e10eb6021c0dd8b970a6e4482587c36906ba294a038c071161d06760ce81a303b60fca2b4c05b0ad20f72021c0370082010c7444e038eda410200dc01b005a04aa57bc121021e02b24a1c05b0e852346468894301fe041447f4943928603f457b4d138c3a211a677c33b05ed1fa613d87e885f70cfc29c811f083619dc24e849f05f532563b6830c990b175c30c802098e72a9459b493b8ebe325239ac5591275181e30786068b531cd42d447f180620a1c8a382ab00c1192e19f8ab284d31a3c32586c304d21fc40ab8d1290c71ac443143d187a2002a637c2df1a560c9c89c839a98d731ac07f8103134131ae4f680fd15f531262a38c6a906f31242a58c6e82cb31cc4278c8482c3076c41b415b99de056c77881651cb9056e0b0815b1c8d37fe13d83eb1f7d37f62c9858d0bd9348612d839a803f1ac43a7801e93d334844f44df980ae06fa374c37305b204fc27a86e89beb0d6c56748a7914e05fa6f7c1e10ac524962138762886f112421b46958d2a24941b88373123137b60d886d69bcf07640db4de3804a18fc23b84129bc3183c3cb4ddd88922d8a6edc5cd155937562c683f09ba70eac0364129855604a26e7c01d066533a606182c6989b14e41a84afd83ba054a30fc0ef15f9071e0e3861e97ef0a4415e4ba5810233a22e5c5cb17492f7e20d87bb02652ede1fc84011d7d2b1617b906b00b204aa533ca6706ae294a317c85906b60d8456241af835e18ba5afcbf7176e0db45af4b5996b22fc41b68bb096532ca459d837316e92ca61b8836f164d2c965fb837106de2ca254aca95146628fc1b98a68952b313451e836d14a9249634a892512651a5634a891693d33dec73a81611e3d264e54a8992934b0d5c521499d8902252a49dc537164921661af836506b228fa3b5c54308a11c9e0bb8cce8327015c33e867f10b104c602d81308287072c81f8727098e050c3b58192920f015c49d48d191a227a4081899c8d2b241c484448189021a544d24b95969a2e541b68bd2973f2e7c5a8836d17bd0bee43e82fa9b9b04942a081bc9b97124427384a8905718544154849865241aa36cc085010e1b62415c53f079e1162412c82b104a0d6c424482b86b20d9441542a591820d8445a40b5817202d404580870549372601590408ee740643b94dc79eea057479a4dc582b23c1a6e1c53107e92fd605c80b7011602245fa4dbf89760f726dec60508ad276e018802f05d1004e29f83cf00261f8a4ebc9db13ba0e2c4eb4db98e6a33626dbc41f0aae0fca6d9c08901161cda6d8c0cb013936ae2ab85789b4b07241284da3878e33626d0c67d0cbe196c33d85ed04b6175a6c9c4011b2536762eb85ec9b2f100470a42c1a2fe0b0256dc36b15b5365685885a0984330840c34d8d84e60e826c5c26b199d2596126827692bb19ec33f87f8927719f433f86e091f323e446681051275212e425895d12c9214e42988668f5f161430d87ae8edf)) (q (ReplayFast.packedGroup 6 0xa5e3408943052e1d0a09cc07d027122f675f85ff11793afe27884fb184d2d0e1d38b431125390668280329a7308c402d82fe9a3f19dc4448a58991712641854bb5889e1e525a7cdcd169d21f6363887d05fd296617086c707a22b9a4e4ca59148629b412c88de8f8318743e087eb1a72191a32bc13f0cae2ed2453c3390cee127c24e88948e7f0d6c1b28ad68ac3158450e835b159115861b28e40892f3b3c39f8560846f125c2a182368b0f27241ad9076898313044e7835b131513061ae836914a1125e1a288a686171d5c09f830b03f607b439c847f0b0e125c2604c65815e3afa11bcc8b1c8a027a117c1250f7a35f411b822e964b0784543483f8a7a0ce41d0839d15d20b24017801d0c2e027c3f0883f0375015602a899e95fb053c109849f01c106160c28b2515f9303619f8e67026e077468f4b2384622c8a5afc367136d2c960c380e5030927f61b389fc94c32c945af48379d8e29822a4c103122d11b641b854908d9272e48e835b11cd261e4e5898706ba29324e5c36906b6272a5e0c1e1073904ce3c981d902660be25a7c125169d2dce1ad8b7293b32f044ec4b7596ea0d6c1ac8a1495d32c6c118822b15d129be1b08a6e96370bdc17f812115cd2ba65748ae705f129a65888c0d14d128965258a24943328641b083571461286658d835b1465216642c862f18ca286277cca5906b62db277bc35b16d5006e170801a9db73b5c76d422f845e223277ac247111931462a0812518a2396420d849f1cf12c361a28b0c95032a041b489f88acb15942bc4ee181963b82779c2330c953bc61e682e10d8d2c362a081191619233646688e09ddf0d9451e4b7b83b6158a532ca6506ae0d845284a6594ca0d6c5bd4ee999ca0e32771c5450af50676298819c9dc30e341cf49779dc20d6c1ae835912ed3b864c88a1706ce25ea4c8c36906ca26425bacab106ca28c215fc33f0d0221b408b8671057d297e52f836116e92b961b08a3694970d641b28a4a82570ee4572405981d204aa02ac05500b206fa26cc49f09b13b7e6e3875c9db7289c1ad8ad29daf0d941ac8a4c8b2316446b0ca2b06b62b5a2c8c3651ac1136611a822d00650bbe35387d5049e1d5426c82ee8b1f163c2c886c68ab315642bc4ed5846635ea0a4c32f0702052418d4ed39d563c340b18f7a9da3151c6464ecf86be1582530ca6106b62dda766c35d16ed26161b18361130933fe1b18cfe96eb0d6c5ba4ecb835a25f25d8cbb106ae2fc22d3c91d06ba233a295c52b0b4d3b1e1ab836114993b1629886be9d87006404f4ebf8a6e06646624217842e0d3a75ec30f06413aee44686789d4b01341a84ea387e61aec33c4ea186c22922187c2df061e053407282f88d8f049c36348e589f6239249fc93f09ce13d44a54e9f86420a9c5624327864e350a023c54b008d3a7609a8d7e8d8f044c01944958a9a125418e832106d604d4363414785ce051a74dc55719a92b461c0814c944b2b441ad8a248ff70d943fd4e958c2e1f82618c61918610cd60ab8334857f0b8c15f4e9383be3cea748ce911cde138431b4e6f9cde0f92748c36b0f893a2e217831e857f14f43ca834b00960afc2bc4e899b9a38aa741c117067e060a740c61303dd2d3e715841a913b138443f4637913a0a020ebc53d0372075c0c146358c6a18dc063428b80760a2a580cb4f228d0bee28582fa908f09ec42345cf8cee21a22e3c5cf0b8e2c0273fc057133d359e6b3843f087a3b926b3cfdd08823ba2670cd67073901762a081251cb21f64070805d19c139f613688a69c5319cc33b8e289cf707ac3ca4e3d83b206e22bbc5411b8e0464285857701ae06e21e3c491078d006e00d82fc841f0b241074001800238f271dc0011c7538ae0008e2a9c3b000470e417b800205ea056c00101591e9e00087a685f7000417d4af780022bda3e3c0010f8d083e000820e90eb000443a429980020a62603c001180d2b8e0008ae295cf00045734add80022b72572c00115c921f6000887c8f4b00043d2475b80021d6a73cc0012059031e00080c680670004019488d8002404a3d6c7b50f591c2e1a28516878f15fc349888c81470f1c05186510ca61c2c2d04cb38fb632cc1cf4e738dce1f32738c4ff1ce134ee2a18d3a9ce31b9c2694e6f8a8a3352697c0011c7634bc019423f800208fa44ac001112939b61e48e1a95d300040908ae88c3f187c0a643e38b0a0f8a735c99f037d399e19d839c9cc7185429d87e09cb70ce41d0489d8a8a2272706c4911c191ef609287bd0cee35f272cc1250f7a19dc20d4e579cea15b4756485d8a92217272ace5505f90f7e1e2857f07bd395633b80e09ca704946be48358a6620d20dbc09f036d39463d18cd89c9f04943ec4aa18d0e186c5504d299a523cea726c1251afa19dc17c4d958afe124434983c51b29392e2bf83eb0b4225141214e498d7a383a722c3451b0d20ce08f833b210220ca721c2551b39383e18f8413055635aa144c2a905112e26242848b17112726525836913912c360dc81bf0f22383a3ecc54107dd14d63ec8535161939061ac8a429c7f001c01a4c1b8c3a306a5a8c68916a10206040807d01063b7a71ed01306a138ee25184a1006538e619d8398840b3d147a08f2f040a3d0a71bc46108ca117c80445f78c3a400200fc01f006903ee07d813107e10a4635287d50f6a) (ReplayFast.packedGroup 6 0x947f8416b92860d5c1b08a4082d30d646ae40039432000c41181690d121fdc00186a30fa60b3410e8a7302d621843fb86a30fa60b343ab813f01c60fac12c416b8d1222b45f983eb01c505a600186a90faa28a410e816a80072864001816910b21a2480a87db0ad60d5c1b0810114ca0f8c52641698bce05a43458d7914bd05a610e89a482030d841ab8a4481f30d8c1b0898080071edc10e86a30faa1e8c0018b3519ba2cec2ee8b370f6e1a8c3ed856b047a2cf2001c21d0d421edc35187d50a2e1e8c0018add069a177407c81b7178e33745eb40f9924e33744954003843a1a843db86a30faa145c3ed856b0f46000c5e38bd919ba16145eb84df05d608cc2f38bdd0c36079c2e08f97080209d47464003843a1edc35187d3059a1f6c2b580f9124e24b4248858500060fac2e2830301c503e610e87b70d461f4c3ea81fd0d021a8428b87dd0e3e0b343ab87db0ad6093c09f81b704be09ac13a82bb0446089c24880e300d20fac3d5816901ee03e408082fd16ee360c33b82d10cd60b8c711830b1602053c5f2416982d212aa113cbcd07c62f42111c5e7027e1a8c3e982cd0faa1e8c11180e307d633745f7422397962f342c0863b0c4e2f4a0fec6a10a2e0d340db8927125a23d42488222836f11fc6ab883a82a305443c88213015e06da0f3c5850f5e186c55081fd05220ae40f3822688ff20ec1098ed288631a0448043bf87760b767448e5284471614314421d8862160c3fb86a30fb615ac24b84dd0d8208741118b37047b0f8c2f38b40844710c426e86c10b061fdc35187db0ad6125c10e835f15720f8c2f38ac0843b1fdc351864b0b0a1f6c2b587d50f462ae44228843157628541f58ba3077e087411185c5156208f439c847f09320b7447146c18862125c54e44dd8862125c2c18abd06be2cf224bc97d0b061fdc35187d50f463a2409286571afa0eec68d8cd915ca2cea218c97d0b061fdc21884dd092e216226fca5b06ca2b7a24bc6a30faa1e8c74481250cae35f41dd8cd917de2f5c2c2863b0c4e2fc2218c8590862125c2c2897d0b061fdc35187d50f463a2409286571afa0eec66c882f1a22189c5d84497886225f42c187f70d46125c3ea87a31d12049432b8d7d07763364549443192fa160c3fb86a30fa61d5c2188e89024a35f41dd825909be195e119886c89bf002441444dd8fee1a8c3e982cd0eae24bc4568bdb17e60fac32b84dd09be195431d86c117f5096662f896d04b22eca2c7c7e31056163c00948bd8c362b52444c67714b115662988558857f06b415f40a389f2028a436c9c9045f373411748539b9a31423d3c35b13211ade2a08e5880d71adc03540ef862603ba259c49d1111024625987a6806f00dc048414385be2b1206dc0db028520fe5ff8bde904f420c6b243e38d260f8a3d4cae3163505ae1af8bcf125e05ac5ed464b86be0d94519458381ea21621dfc3bf0b06168207acadd06720124419864b0d3a0b7c1258d311af641ac0d6831d043603dc46385f90b0e0dac3e78ba309821ea43008dcb01ea1a14429464b8c962b7402488330d42209c41f87f8904f192c56e8049106621ec45e84c08c97012456e883306721a84413886d022e192c41f8511030e060c13280ef1c7120fe08b87b31cce14f44ff482780922b7441989a68093012416f869d15ba0ce4374c24b064241ac0728ad10639012656e804909c20ce4462882710fe1f22024c6e9147e0122374cadd06721ba435088c50a2e20fc46f8a630bba272c475835b173220ec59348eb94fa20ec51b48df91be0d6c58f891b10762e2a46fca6d146a20ec46f483f907e0d6c48f8b9d10762caa41fc8eb147220ec53f46e980922b7435081251b9a1504453841b0a32049405d8dcd06722e0444b883e80932b7419c86e90bba012434e82df04963a7c6bd49a78bba161c4638a630bf125ee02d8752918f328c4e0835b130123161098d0b029d209e413836906b6231c4d3883b1385209e413835d11b6291441d8a30904f25e44c1883b11891ba656e804906721a7416f824b20d60c74190811315a101262fc8b510d461f543d18049043608cc5d1858680932b7419c82f705a201242ee858680932d442fc8add067216dc43c804906d20d6c2f089d3168613022fccb2106d20d6c4e6404996a21a8c3ea87b50fa62c846dc85810bf2012447186e914620d744bc46e98dd20d7441388db19162912374c97b13062314374898e9643293c1ae898895bb1a2456e84e112fa21b433b87bb09f6269256ec68912fa24a477981ad0c96297c50c821b0d1621e2531cd790ca61c524d2cef906c22692344c97d125228fc34484e1054a246636c81251c56222a428c58110a12326464835d123128fe34e82df04960ca4835831d0642043c3c246898d12177452f49c99b9a2b72344c6890d461f4c3ab87d5143225f46dc88790b020eec10d87bd14c627241ad8b6d10a22dba4e4c9c914b6383451f4a6392fa1a246dc83bb10f2086c3de85810d461f4c3ab87d514320d841ab89c9148a21462488d0f10a124a64948a6306b62de2494c36106ae293a27ac4f50a0e24a227ac36106c6231427a89828d131a2434587b706ae2c82714c6691c512e567e88645200d24d61e283c312692e06715888915d12a5e1e283c3170124a6278892892873bdc52b4743972a2a5c1b88357163d))) (q (q (ReplayFast.packedGroup 6 0x8be4dc826516ad050e4fd826518b9047e1ab8fde81b3036408f4133919a124438a85a681b3178c2f480d902660b042f484910e2a161a099c22f1199036619e85e30286231409980d9066e04fc16c40d9804a03641f38f3e8583161c66e87a10a5e09944fa89830fd2270a132c0ff04c908be2488715045e239c4b382c112390cde5c5835d13c509ee5c7827b14e10b665a38b1f146a0f8c160c7ad0fd104ce48d835d1195047e0a1811f026627e44a880ff0bd2316c132c3c50baa3372099c143023e0cf4462813304ca26dc09f85e3142200946538a0c84cb050c08f8133193a1e0c2b585e30bd2124438a8c99192e1a3c3124133892217a438a8968823f308c6228947067a23145a4813f0bc6036601284831e7d023e16082d91cce0cec1d083bd04ca0cdc06c811f08c6139463689fb0c3a04cc6fb811b1cc636c46048eed011e2a0a231cc4708c618746fb8e62823f0cec7338265066e0ef47f8861d161e284a06cc36b056a12b408f84e518ba31b466e861d01b10cde1328336877b1d3c2bd42d985820b6427082651cce0cec1d083bd0bba047a231c4871809047e1b582b5095a047c4fd8a131416124430e868f0d8a118c3f5411f86d604cc07b811f0e2a12a462e8c9b0efa18743b9411f8ca6124462e8c6d078a047c3e044ad984a311c30e868f13890ef619d83a10ace327c0128df71efe17b473180bb02aa046c0bc81711b623abc1de8f3e882309ec53a42d984ca0b6219bcaab06b62ef2132c33b07420cdc2878e1304ca3032160c2c108221fe42568c2f18ae124438a8c88895b122c16c4411867614443fc81b685b3283c1ae8bbc85830cec16c8e17195600945d082c1096e3fc41f7ceaf0812100c7f1889b1fd50b0616c848b0676385c42d866b05f22e8408d833b02aa0fbc722826701360b021f7c4f709d6308a160ceab1f9a3bac160876085b30cec16c90811a550b66270833b07de0b642ed8411091626bc4f289f1140e2804348849108c61f0216cc3ef06761a0401282d9140627944f88a05096e281c2c2869309220fac6fb87c111c63fac35582d119290b661f784e1091627e416c854b14210fbe2f183ee82cb3154649854d02c912664278c4902c90fbe1f78348877b071477683bd03e90fbe24c8025067612dc23f82c71fd60cec1f7817908023aba24cc48b0981125e69a86ca88ff031487b444383c237bc062838c85b326dc4fc8a0d139e27b416c84910b0a1c1a208ca0913f21c644f643ef911e04cc1d043cd880e3dda0dbcc9f036d04ce17f81330c5a06ba1abceab07fa3f9a198d08105fd0c2e2d785ad0b9e0bda181c69b05be34ac19e8c6f0702095475e42fb8e760ee215cc97b05fd096619e83150cd60be43348e1720ce14e443481130fc216c4264822b10fa0f2430b4143867a34ac69682df0d36050c0728330847b14b4352422f92d20f8c4b3411d833600ca086c82b00261f8c086811d0f8d000e0018a18830314447d84003800624a208fc7a3049e168432a84ac82031a2c73940f9934a13e402ec30b06ae3a82001c00304b2216408084e100ba047c1178ef301f1047e001825910b2040402e811f01f2000c12c8859020201740c0853b09c2045c0dc87911d05047e0c084e10d16047c15c8d748303138435081810ff208be08f83cf1ae9060653784e10d16047c24b8d7480bb0964080800310b2138402e8181045d03e61b183610be603e2117c36306c213c44c1405d82020964537805d0202138442c885312f9017608084e110b21a2c12c86a50faa000c11e805d030203e43d18363045d060629e81170f2a06040dc423d94de138434586a50faa047c11e8cff0b020c0c812423d89c21a2c23f823d0d6d08be273822f13c1017608f8e5500ba08f610d8aa8845f368c4f9410192fa21640018ef304b22164117868b0d4a1f4c3ea89a514be2144080422f90b20964001822f023e08f429c850b07de0f3c34582b987761cb417d8984847b1a2c08f85390a160fbc1dd872d19e619bc02e853907de39542d9886a80bb2614285805c8303012c0c0422f8006096442c82b912fa047c34586a50faa18ac6e6823d045e214c43685410f620eec1e683cf1cf2179c0cd81bf06ae023424c844306c2104452342b9857225f226ecea91d5e17c474b449997122e1224bc3bb0e5a11fe2788501189d118e2c087a311c62e8c14dc2d10535096612c897c86070c0c10d82d105f90c0e2c087a311c633642478cae85f72e5c17d425980060c0c34586a50faa1e3c3d182590006118c23f88b914c6297a23fc00304b21a2c35287d50f461e3c4d284638a7a371c08c850b197a123c0dc87d903120eec66c8be31dc6148a12cc2590606000a185cb7314b90c0e779885884b31a2c12c87ff0d461f4c3ea885914be26944288b6f06b6296a12ccbd504b10aee44482f884b30aec12c830b0bce0c0a185c3cf045e157a181cbed090e2f0a12cc25917d50aee2a0867f00061a8415c85e705760f3c30a85b51dbd0aee242848b17890ae652f82598d1621e4396821b07761ef442c400384b20a940014259800613d415c82590006138448c836106be236215cc25911ba000c270836511ea246446442598a0e000a11ece4d1b9a0f343d44227824604443e3422391260e9c231878c843b30dc2fa8c0083fb2eb47398b8683cf38146358946836f) (ReplayFast.packedGroup 6 0x31c458d4127876200bc01887f109f1044e44b801b01de0ce4093887f028209642f681431a72132408986e10989096600d8127067221fc0778897043216c414480ef0036214c0938d2b209a053c4f4421981b22d3c1eb41338d02043c09082f11c06118c0628bf90431049e08b880c81df006c727805910320ce421a40d98a82150c1eb4059822e03ba00dc339003501261fc8eb28037006c41980491b0e0962024c897003620cc093833b009234ac17f88c5099212f4089857d13d20a22024c01b0092049c181833b1bfa34e435888330d0208cc11580d9099204cc45383ad00b20be420d866b1c9101660938d3900360124181883304660364264822b02660eb445385ed04ce37f4358868105e6172c02c439b8b520f944b5433b89760cc2181c1270036137c17f84bb1c2d0b0616c84c485130a244b08487126d049e024801b058237f484082f71baa19dc2f6812706f21af42dd82c50b9a1e5a093c2f705c20bfc0938d2b099204cc33586770d6212e43f0881d04ee30e421583b90bf6175a160c0490bc6137c69582f70cea0b842818c3906ae070616284e681370b1455681e48093006c0248539210234ac17b82ff099219c417081270fc204cc04d83c91de20cec30b409b8092006c29c908105ee19c43f0881d04ee1934161809b09aa01248408d2b0992006c17f812705ee0b840998d87103a09dc161809b03820b1429c86710fc2193433b88690a1219d433585d70bda163c41085788383156421480c68137207484082770092006c29c82f70ce21f8432682ff024e19dc43484e1058217742fc809b01be070435142b9896e3a3a06cc5ed04aa125a024c01b00920bdc17f86710572036425e87e10c9a0e8206cc0490572036400d82ff05ee19c4419851909721c5c32684988573006c02482f705c20bfc0938d2b099204cc33882b91de212f41e48e948573012415c80d99c2e006c41981410869012644b804901b2047a024c01b1066178c0a0804901350ae600d88330a32036600d80d90bf104ce573813285131214245893882831f24181413b82ca302c245881281370e3c04d85f88037006c19c8d8c823f08cc2f6411b8282047a02cc32508b60e6a00dce5b0672046c02c82cb0586099c695801b05720bdc17f8dd50cea30e43a9801d051213942f68e170a2604ec44744e58bc6145c2dd4289858a01b4192413b987211fc1c687110ab204ea08dc33909ca34ac67782e10676046c14445038bc6093208dc4e51a56046c606442b858a1734192411b80b22c8c2728cef05c60b8461c84f5023617b433a866b0cee34ac288842b1ccd13d66ea82990e6d10ae61c83390d621a042ee84f9150e07842bc86bd1c1e0b141ab411b89ca2c8c19c8cef05c230e469584c915ce0b8c33a867700b2178c2f4888f023613d427c83b908561c4227cc3d705321d8a27ac06107ae0d5a273caad0649139619c908089bf099c24c44dd981e305c2428c90898b3f9c2008eaa896f10047d644399bc610e2256c2c50b9a0792155c2ab050d12a621c834f011608fa24cc33d07410cee16585e104990c1602d83dc81df0cec077839c80b3225c02c411b88fe0b1a07acfd71e7a0c147d940bb955a0ee2047cc410782305202cc5f90d02046c047833904da411c17f86710cd619d40268058811f023c350811b0a2e126407a8339046602ec3a9801d00b60c342dd41c18fb61b8c0e0411b82360cec6c6428986760e820e0c2b5130e130430d86468237023c24c833b09520bfc08d82f70ce21da425683a11cce398c15182890f2636c469380f502aa0e341de847f038215641638d0309ba228471b803b22f512b619d87690d4214440c2839c895308cc04784998d4203d42f6408f871e023a24bc2df0d3a0c741c082df0d3a3af2231c76d041a380a1f7c92306b623ba1dec2b11dd103be17c80ef02fd0936126839a8617100476c409b811e036419c809a8583185c3b8845284b3013c199812705fd026e6c682c10a72063c3f0809b06163aac2f6840104b23f9a04dc2c10a72063c3f083bd06ae0b1404d84530c2e17745568c9f07c73abc2038fe2813714e404288a706a2049c6c3809a877b12ec2d6906b0c2e132419b4357892e21da19bc4bb05770f2415d42c190660b04181c3030a0613ac4a9430392c613cc62b41138a7e229c70d841b0792044c444889485b3102c1ff8ea685830ce44198519036e16dc41982591fce100475581eb04da09841398eeb1f2e3ec47e6829383f613140f642599be60b142e685d11fda3fc42f88fc101121a044538b00845f18543bd40d9867a036427090811c2d036606c833d0a1237cc12c40d9867a036470b83150d3209b475584350802226c7f340d981b2178c2f4822f0582186c149835d091627c2117c8330606223c2f1847f058e0cf42f183a104ce09cc17f84bb045e21da0b2c49902c90366540888f1066178c19e830314f620cc462847f058e036446a835d12410a4e5cc829314890b064fa835d1735099633a83b8845f0fac4c341338d8e0be206cc133027e3cb479b83eb01b104ce5968b5d1bfe28ea06cd0e7153d023e04780d909c2206470b833d062a1a6447d802504da0fbc30e84830c4e139463040d98672036428b81b70bba04cc0a1c2df0d3a1ba2099c8c51e7604cc0a18c25027e2d2a099c1331291050e117813f0285)) (q (ReplayFast.packedGroup 6 0x6c03b83cb228e000c1db85e70bd617841c2841107560f5c54d826d088f10ac41b89290c4e2c44557442b9ff6100475c441180060e1472683370b1e3fdc7e18aeb106e189c49443cb803a00bc018860b095230e432743b78036179c2f585e11326298459480030c16166418f83ad1c9a09ec2238742876315fc2e089450b450cee620841117250a561e584830995099600d8385098a3934077826d05fe2acc10985130b89017600d8a6509160172114ca651252186c41b416b952a2c441ad836114ca0174494816b04522dc2118c74307ce1a542748230825319dc132411396521d0c53083e70d2a15fc248869318a62eaa05fc8990faa297c4d286e702d501de00d8385098a01dc06c8035017e150c3cf8ae9075639342158e810036000c1da8385004a178c19d40bf898a01dc06c801b070a044c57480290112005c0138b83017e1e7c29b8295000604a42f188bb113e221441e886f1752217a14ac79f011202dc23d86bd0ea218c40d24113898a01dc06c803107560edc726811309ca17ac00d800313260ed41c28294822701dc089847b0bc60b1a089c4c500ee0eac72683b501b2006c1c2811300060cee4c98295852a0cea089c0770756044c0a8c2331ba9044e03b85cd0bd9036604583b315d101de00d8385098a01dc06c80351d02036403b84c502a2044c2f18024822717a42158d3902260f7401883b10b4d10ae307854308b22ba41dcc5990fe210aa0a8c01b070a036401a84c500ee150c340854703de000c672899302a2113c262807701b2150c3cf8ae9037600bc1d7829515190546262815110e2045c33b8675037a0ee45744151898a393428a858281b301dc06c85eb098a022c574807701b2006c2128003070a1a044c9846f10e23bcc559867102a111be262801b00ee022c574842500060eb4726899301b2184c1c2851b002a38040f740d9898a006c0458ae9084a000c211802f004a339423785e300360e144c980d903dd11be546844b174d0366338825d04da0bda03bc0770bd6036214ac53713ce0fd423e8b7a84632ca43a18a6107ce12442bf852b095504a6574820d016e190206cc0770bd204a426280d9046221c408b86770cea0b84171884d07ae0ee443a820d011202dc0de8e2d0c79036603b85e3052a17a4262846f07ae03645b1883888df01dc2f18295067213142d985ba852b02c4059863e829719dc33a814a82a319242e780d90d7d052e1dc8bf515d101de2628077156609b408b8ef30b6a0f5c63c846e80ef006c2628519070a04a401a807712321a042f3801507ae16ec0a8833905fe0bdc05880af021e19dc3358d6b02960a5203bc01b098a146448c8385025200d434080150baa09b419c82ff05ee02ac058807719da043c33b866b0cea0b8457482870b0e13e41dc45d580360e1434085bb0a460f5c8268d390b560f6440283af132608cc00182f70cd6161a094c129098a2acc0458ae9075a16d22e7c26d01dd16d6136835687cf0f9c5cf415184da16ea094c4c501162ba400e85b502a200c409483ad1c9a006c1c285c5902e0a5600d85bb03d609cc130826d12ae34a414a8a328b6b13140458ae9075a16ce726851287cf31cc1b98aa516dd0f2e62283e718850cf61e5833c8b5310bc1dc443393261d0c13d87f708650cee28887f90ab60cec7ff45519652264c3a1827b078a12bc3c186010aa21f7435186510b410f062c783c1186909ee4c984fb0e8508c61188af8811f3fd47e3808f0b1e0f0413d45a78c1e1d8c155831e87830f041e28c128b1f0f0c1e28c048b0f375430682991c1d161647488ed11ce22dc4784583802a3f52060c0c1015e0b3a281c9131222243c45b891682b70e140a7881902b6140a2accffd1f8e17c480045478d621c32297c6b31d8914b64c98c9f1fb1148e75b84011ff10bee2bc882105f5140e34a825984b23ada25bcae70fe212da27ec1a519ee18140628216854f0a9c0a744e78d621dea1e6c3cd1ce913963058633063d137e4ab8d291211135675b83fd1ff10b3e1678964898b006c4be44b9858e2d4c0e044b78cea10ac5734439850e10e20cec42f033911ce23983248933074c7af4497873a0e84236c53d150e07842bc446382b6245220dc55b083510ae21287628853166419244158fca105220dc33b1fdd0f2e2368c7d0a8e318a19ec46d19190cee3af893b190e151c6364339809e0ccc02682fe866f2a641ad8bae8663371479a42bb8ba609da141c6b1073e0a0c1de9110851325a41e2894684b3101c7fa417b8b1a18340bd40ef81de0126203804881df3ac42008ff280b333c446b4055918229d427e88ee8037006c19c833080370ce402a801b022e04846c3833280ab006c077825900aa016419e82890a26420415d430383c2335215dc33d073a0e845cb85431a562c6c17b86770ce219d4075915f0376113c22585e305f615e2144cdcd066e393202ac01b04b20cf414482bb074214f417f80550f290aee12c833d07420aec1338d2a8577006c090825905120cf4840833d073a0e8417b867101d6267c8af8ba68513006c12c805901de144c2a0833d024a393469c8e6b09310966077801b067209645cb853d0742016428b81251c9a06fc69c8337133d096628888330a3103be07784df1c2d050e53c8e648227373409282ba81df03bc00d833904b2150c08985b10796) (q (ReplayFast.packedGroup 6 0x9c1a0803b0bd901c62b881c080bb183c273403b804e09d401d40499836305201dc03b00ba131429e8027067e0d0400d868104e209ac12f8049037a0bf433880711232347c439853d09c20b8c17086750cd60b4433b81bd07761a0406c80eb0f2a015c6978545016e2d443548c850faa1f4c3d182cd00ee1a5459483e70b42195426d813f168a121c5b34077962228f436687de80e30e1429e83d700ee000c4c9853d037a1e2403880aa80ef0b8433a81bd0b4e109c06c40498d020bc40928121060a0f5c1d783ad1896049c2e585171032000c1c287f1132615645818aa68077131402e803b01820b74013833f068209ac34082fd0ce214f4024887280771314013801b0182000c1a082dd067e097c1c2807713262bdc28b825d05ea00ec2e881328183131416e8027067e0d0400d82710a2e16ec2e682c51bc20e140608993078209642058eb081830e14077827b018103be12c88b506c20152075c5930d621734162871b064a03146b540d99bf20862060c6a90faa0e1412c874316521b9c1e28029172a306205bc16b14cd00ee05b803b09a902de7f98eb108063fd203bc003016e02e403b40ab8a2e2064291403b88120fec759402980520dcc1b88b6a80532c741b78b32804f1314013868100520afc01d834b0ce217ac17c81250093145c458403b804e131429e86810052218c0248233057e0a9c104801b0bd60e1400189930076049473d833107dd023e0dc81a5037d012600d8385098a009c29e86810052218c00182bf05ee2a6c33b86710cd60d2c3cd85eb1602264c01dc3d70a2e20640474029898a009c29e803b15d200a400b8085180d00ee0558049004e131434081130bd20304250852f01b200ec17c861708462ed409440d981b21cec4f3403b8036012405581130bd2009c34080c10a5e03dc2628117024a03ac01784a10e6a054c28e83a3006200941c28567228e185c21d842308ee370c16381b5007609cc71b8fd3082e18243ba8b59206900ee16385e90c2e00ac0128567034e31fc01d82f704ce095415980cf018d00ee21d802505e600ec7cd84011d0d00ee215803b1d323ad471985f104fd00ee01d80750dda1bbc30486fb040a024c145830a81d7056c14d814a8183044c01384c50182045c28781d68183009c08985e9005e02ac00d83850092131429e814f01820bfc17c81bf043619dc33882d103d636dc07582550c2e052c225844f02520b1c39d80c3151a0cc42818f57032e03d428f894d12b2256c1e3893c8183006c1c28027098a14f4089833b009217a406080f7024a0bdc10d815b04ba1a04077873b0eda1aac2ba40ef898a009c08980c100360e1429e833b009217a407b812505ee086c0ad8255005e053c63f85850a0603bc694836111ed03be2f4853d0676097409286ab052e03ba060c027098a14f4089833b024a00bc2f48031009202ac012801b070a0b44179811f01822a3482c82cf018a0b1c0a582290855052e3a18b2914c236541f3411f804e044c26286750cee14f409285e9015601241eb82fa8227012405580250036000c1c2852c8157006c1c28049098a044c17b887105f2086c11980f7021e04940a7815b02962ba4055811f067231fa0a5c01b070a131408982f9024a009c0a582f704661ac407580490456166425c8871043603dc0ad860f07ae173a0adc74316520f14118414b82260bdc11982b6823f205440d880f116e202a089c027098a056c26280490cea2fd4574801d05c219dc013853d022608cc1798265096e10bc08f8db709720f5c0a542bb9a121caa08fc049023e044e26280490cea2fd4574801d05c20b44013853d00360bfc54d80f7057617a425b84b907ae052c2178113066e0cee2b28338866f0f5c1c280ee8577131417180490cea2fd4574801d05c219ac33b86b10d02161c15bc0490bd90996179821985c606fc25b81b9034b027c0578a8c82d70d6c1b08b7c8093131400d8385009221c417b87b9054e099c13682550bc60be409288190a2e05aa024c4c5004e17742f1815b00922ba400b80ab0172373419c90410a2e0f742dd40778c7a01da0adc53d022e39f455940498bc60b8c00d8385098a053c02480d90756174c2e68e4d1032145c6948219034a0bcc136815a84330e14001899316c22d942fb8b68834b0b842148287187202c419c82ba80930b8c0a7802b0bc6177433a866b00360e1401384c5034a0bfc13682551c8601240018ce5043209945c088190a2e34a423142658d02185c2974219898a0b8c013853d151a06e2024c61905fe086c171814f003a00ac33b83850a7a12dc0dc879518b2027c34a8357009202bc1d68219151a279c270854504ca23bc4b8893112ea0adc364426596a20e6a0d2c4c50bc6177400d812501ee0e1428b88190aa23f520b5c9e909bd01de0448385117620f443788c3117e264c3c04027898a0cdc574801b0db21e7c29b85430d7a022400b802700ee12a4001833b01720f642f585e302d60694132433b910a1214455433780ba01dc00d8385098a17ac2f083b70796000c20885430c260cdc1d683ab08ae025c223826d1566004219bc05d0822184c2628031003601dc1e5914700060edc2f385eb0bc20e147268337067611bc1e2876b07663fcc07788370b7a09847db446f988230ec3138c4686773fdc7e483c50675104601884c500ba) (ReplayFast.packedGroup 6 0x4a4242808906ca3522044c0a306b6286a00ac0150b3e028430b808f01121dbc3fe8cd5104200d40f086eb026502260478cd50a8a022416482c301f2040406b807701dd02263d9839f089a0222050c08f172e1a8405082c9058621fc07c8101150e031c077839d02961c2a080c1db19a903d624d807681df03e40898a8c8143023c5cb87b3073e0dac66a854503c20a041c6808901620aa415880f90266149c0b68e2f03360c94091859b006502260808232802b276404780150a8219fc43180a101122dd42f08be706b228a41ad85fc81130e1c3ea87a301460d9404488a91481028e5678485158d0286050887b16a203d435187d50bc20822050ce91011d005613d887b014602843508015070e2dd43ea80ef17ce178410e40ef8d0a167c0778a970e5908763d18ccd1db6189c10e40a390f6028c2f087f704fd028e04782cb073e0dac43d86a10a2e18da050c0a1014509ee43d82cb0bc21fdc13f839f186209ea13fc209127e1f3213dc60b0c9d09962808b5484bb0d9c4d4421f86ce26ea103c3870faa1e8c5d185810f6a294450b881f1ae6087c1034259870e1f543d18365145216045d18d610d0a187414841218efe048429042498936181c3e88619072503ae07583650f95028e5898aff01462bba11bce2315ad08ce4828aff1ce22bba080c365020108c6460836511c904a65e4812882f736cc0bd422b893a39b2114c345046d089e34e85c6812304440484223804e3582105c027041508663598ea283bb077469742098f4608641b2820884332bbc2fa8b1684132a8c2fa8a6a840b0ff47054077972e3a6c03b41fd86b22e320f7c68b169902861b281ee8113150433f8863149d014e65c8053014220d404441ef952229ac0518a76820323c451e8a6b14ee13fc08041178d42045a099c13301f10776043808b07ed052e2ab842d0f7d0086010816a8243186469140f589e2141c4aa404b8ce6089c6be402181ea138404785e710fe0084090814b00961f220a5c6a1185a30ac2ff880280970cbc08c88af0096061a09dc541024606fa099cb3f02273b0c16a410f829628a207ac08f0bce048401381dd065a03d207cc53d198903d61ce836b1cde276205fc1331451023e0138976811314e42b24059865e0e82010c08904e6016407a80210f92138405f81191019022609080f500b237541ea802109c21f2469b8089017e15043dd8119093e023a05fc0f5021e0082044c49b0a6620fc20a40218bba022402c86b101ea18342f3876f0982044c26080210c42261a010c02102ca121c09d408981f201666ea85dd100a179c02c80890c1a163414f843880b317742f38dd5100a163430680588113375482688050c1a02fc02884f50556022205fc1210c1a37542c685e70bba201419680bf04ed03d630680f50cfa14e442b40f58c1a1ac433e89010b1a37546d981210bce1774402832d0182016421c80f50586014413b4121824207960138b748243048401385e703bb16440eb835906ca2f242448a4083af122c094416b804e2162090c16b113a04820e0c487148106b61b28a4e82970d940a541a586b62b320cbc0270b2105b624d8c651afa065c3ca416b82d6000c1c7868b0d461f4c3ab90190bce009c2c8819d05a6019c1ac836502da27641118a4e833b28a42ff89d8832f2d8c0588ee082d71834090867d12e5056e33e860d12e505461ac8a4682970d64527414594360d6c563413395f617fc57f41299bea288a093c4fb094d04962438aee823f047c4ca41218bce009c1c18027090e047c3988994823f0da46a541178ff62a3a089c48b090e3042087c0270a020df207cc60d0ff903d6826880507b238ec0ce40dd89f60372077c1fd172103ae2ca850509da238201dce3b08461e740da8bfc80530f4c1f84027898a00ec01382df035a21246bd810f00521a6c12a8b3881b30fac1d840598872031402c40c1848a02fe1248438816f03040194029803602dc05f8ed50051030671d85a8805700ac1ee8458811312a4044823f1d1600ca03cc079018d02fe014803b0182036405f801b05490366014801b1d9503066a184c4817f00a416f803b098a06b405f869d0496184418e81dd061d02fe01482df00760bdc10d801b09a61e8c52f89ad106d02ae23e88d680770ca4014c03b0bce00a201dc029004e0d0400d803b0156264c00186b10c1610c44be40ab8076006c1c28029004e0d0405b897d0006182c0a284308077009c1a0801b0182009c1a0801b016e131400d80ab0076131401485e10036297c41b8009077e02fa055c4e1123203e201dc029098a182c35881ee8053006c01383410182006c532801b004e0d0405b801b14d200a400d803b0bba1fdc35287d320320d8454a838b187900a600d8027007617743fb86a50faa093c0a8860d07760cfc340802916fe24cc28380ab0cae2f4c06e836d17d100a600d803b0bba1fdc11986a50fa640640a8868101b20bf433b866b05c20b8c2c686b10b0e0f4c41b838b090e00a206cc01b004e0d0401d85dd0fee1a943e990190faa093c0a883bb067e03dc02d80d90cae043c45a80eb100a03bc41b838b0e862f84255848f055e0d6c5b840ef952a3532075c3bb0532079430c84330eb1036630686b10d02036425e86be81b303dc1dd843307163b344eb40c1800602da055c35d13b901de39a80c68077))))) (q (q (q (ReplayFast.packedGroup 6 0x2342012c32d0d36178c833867b0a2603441bf83810396043c4bb876f0a82361c06381cf00e202dc012403394520d645d68bb3177222dc5dd4025865a1a6c19082e705a217ac2f1802520ce144c2a08d87039e069c048867b071e00cc30b855b01e604740898569007a212c19e816502ba0ab42dc86210c36062c647403d9d5a3f847be8d15007901c61c090670a260cb434d80910bc634ec09d845b04ee01c405141cf8666004475241cb84b64272068c32d01a104ce23c8578822f38ec157410d8a960432056c53d02320f3c658405d873a17a402e8116813321fc05680990a2d045e08b8c9f19a208ba091c5e9017502660918098815b04cc02e80ac821b1a3c37b87ef0c4901862c683cf0a7e04343f98235111a00040308e1c807b00f4128419f8456389c26c8d84809716ac025413b8d36024411c819f02750696216821680571a74015418b990627bc63440338a820db401986168297164c31a80c708e6175a095c221196d026629e818b0131048e3588d3b029502de30f859d0299028e2a086b1012219fc095825b01da0c8457080a3016e048c6fc40d1818a34840684199806e1efa095c2c919921afa068ca1f0fe9026634d85e30cf60e841ce8d87018a096c139820f05aa03bc04c8cd508ea11e40688901021e113c0cc8d1d02560c820ccc67b1952167418c418b874203140b6cdab041d03d61c0836b04961a7401382b5041e15f42bc84e10a8a11e42eb867501ea1b2430e8c67092a320208ec4b307a2083207aca1306ce2c62056c7cf07420e746c380c5058603d416a820f022e33543a784790bda1a7412585d70ce6415c056844f189900ce24d80c50b4a00cc20a83c90239052e1d08d87018a0b0c12d80ef021e01da099c50920cd017602e8116818b0e041ce40a3802a319439d856308fa02dc06280a307b5045e1d0839d1b0e0b0c1c080f501dd036611080d8822325544a583df12dd043e34d867b007719cc33b8840806720d424d85330b4a0444019842300760fd40a58452816f20d40918111047e02da080c5311b5503ae4d18ad906ce274205dc0bb145a0d6c56c40bb86ca294a055c4f70d1a0fac2a58786814b183c3e88427006d028e1438e2e812f108410b402b8c22039459c4017802e00aa030c3c900c2109405d4091805a0b941228b38808301043a34089800e05aa01bc0ab063d001e0138006802b14dc4de81dc8017150c03781bb02162cfa004c2630739001e01b867f011e00542a1859f000e022400483bb079221fc2708dbf16a21e540dc86a3089e06243ea89011ca208ea004c037000e023c33f80150aee017400486d90a86045c04b8091096631340058001014619a43398ce50331025e4808097031e09c41414091822e00dc003808f002a002436c80908147410423c8cd4812319fc35a849700ba097c138826b073e29ec23f83bd060638a44348091207a276c8204091815a04442eb866b0b2e00cc048844b08460b5204bc709066500260918788800f0054003805d006d001e00387c5012e001c08789d904b2358c30e8cb2800f00240d2836b006e023c36c867f002a150c350847f0dd6110c05180ad000e218c08089d9050214d41b2835903162922003c6a1011e005401b81a501462d4407586a30faa1e8c003810f0c26336481583bb0eb9028e2a181b91c7a2ffc28c871c800f1a845a881a501d61a8c3ea87a3001200dc04786d9021e21e466c821b077605b4056812302220ef453d867f0146001c77a80a4800f096c00340a58dca19e2051c75d1a0a2232004c037011e19fc00a85430a8e11fc01b80151662002438782cb014900261b581a516a203ac351813300122d4407580a30d45002e2a1800b0371069604780150a8600dc08c81b90eca38f44578b51071a04545ff883f05620d4427083bb08920d3c6dc810e8333091c2eb416d8cd21d720a5c543089e1d32051c7f70fb615ac08788bd0fa61d5c3ea8d6306ca028c5608237161104ce3e987571dae23fc55e8b071c462b4a08bc6a10b3e17b208ac543023222bc0dc844f00172ffc00541138226126478d41138396073c79e40a38f6a0d9451488f312061fa447f4097870e1aa4352868b04c900de01b80a3021e164404b836b1002276204bc097022e00dc0518591021e1aa465980f98c3a2762051c5e1002a184c01b82cb073e11fc5988602814304543c440378992025c01b80150c1e023c2a18ce108fe1bac05086730cbe199c2c988270fee1c44352834f0faa109c07c40a1814611fc04780a10203183c2138607026618d446b40f9822e0402050c117011e150c35487d5049e1e3c05086a90faa1e3c127808f0a8603e41ad81128267150c213819907ed04060478133020228bc5158a15142e34fc51341338f1e093c050c3650141044e5118a2f143a217451041018f1e093c047835b01f327640948ac910ba2b3205fc1a5144100de00a8097006e023a050c359148e292452a885d148500de2a18863034e1a842cf82cb10f6178408b851b1be2377c135825f04ea36646da8ce3006e343404c860f077213f41ee82051c29025e04b838f014202fc1b28359149e081c52a40bf8142025c1918a291af202fa050c08f002a183c82b80a119c2028e0f0838d05520ac44df40a199aa023a04bc08f002a02266528613172e0b2c301839f0eb6025c1c44015802a) (ReplayFast.packedGroup 6 0x4e476e8799087611241a980831f5d030604c8fb1001a10142058fab1d1e12d425e816f039d02ce04c80af87fe3ec204cc4bb012f3eac042c00d1abe01ce2038e8e80573db40aa800d00563a3c0398f2902ae0212039c15501da01ca042c6cf1e0101ce0158e8f02aa00340398084812b0034042cd551e0200347a981a9009e07ac7c68edd04e63e9c36b87851f5101ce0158e8f02aa0034367402b82aa01cc0b182ad1e0203940428095029e05340158ce8812b01cc0b38fb102c63c041568155004e039403980190f85021603981671f62058c78082ad02aa021416f80e50032022e2038faa810b01cc0b18f0104a60ab2040c027025d01de7d78083038d00de6ed8fb4801b02cc0068fb1080a0ffc7d5871b1f5900360068ddb001a02cc7da80370e363eaa01bc0771f6611942038e8f019a03247d38edd1eda191422080370ada224203bc465001a02cc0578725058a3eac7d79041080e020c21e802f1d1e033406487211eda3e9c76e8f29006e01940e29106801b0ae47d680cd019201a423083f91f4e3b747b68fab00fa003437d907b00df070c0e280619ea60804794400d80a200dc21d843f1f5e0eb400683d909763c0201bc09504da3e32006c037001a16c47c6405d9f561c947d6403787b636fc21d82031e0100ce05286610a8d00c60cd84a31a9d009633e83f10d6a19e200cc4bb165d002e038889b061a00bc0a78142800b0d14002826704b609cc1e688831ed239d404c8f6c800b09cc1648809010a001423c8dc9006d00161a282cb05920b040c783571b4200145b188af018100161a282cb05860b2412d82b9012e3684404800506020d5c1dd826705820b640c781e106d601840aa80270a86151c2df86bf051a113c08a808100de06ec00580f702e2021c06b8077041e144422e85e3052a12bc3c18553003219744508032803310340458e5d038a1b42002c34505960b2412d82b9058200940c78357101207840aa81a7004e0e3c2648019041e1d6c0bf845d1b42042c08c80c10a8616fc35f8dbf089e00c402e807d05d21b74355869f0a2216dc2b381f70e26131c0e280051cb903061eb85e90b5a240428840979d5e10047f5408b9d5e16f412d8e8e810b1d6c0428388806f0d1423c80368033054c3a48019045101861a2808b08ea00de5e0820e805b36cc01386b1000217a4306858d1b660164196838f0bce177406080f1029208b41728c75050a01e422e860d05ca31d414287f3045a07e4016858d0182026c0aa8db3060200dc2ad8a8d012e186429280f300c21fe42888fb11ef63fb47ae841b1fde15b428f81cd0eb231da04bc60d012e03ce01084dc806f0a1401b81a480f3083c03c40378a3a0a14195863f006e066422e87f90a2220147f38f7b1fda3fbc21d856d074a072420b82bb03e903c62f385dd0c1a163421c837f053e0e7a02cc0270d62016400080271049016602c80ef972e023a02cc32d074225041c0820f00b20dfc01380ef042e11f407840ef92820e0416480270d7a183c0b680ef12ed016602c89410702009c107847501e333544bb40df80d2020c23390fa8027004c0df40d19d523ab428f8e68818f138c2a5849104d101ee33e807a816f1f543e9878f2032048204cc1fb004e35bc6b8889b0b6e17242e881ed21321bb40f1840b02aa3dec04c861f01861c6a04cc0731ade35c420381e31eee055462c85690976016c2d58d46812304cc701407b8c2a4082038c2c7061a02cc6e7405d9dce1004718402580c601a47534013938e3562000c0250bd2000400985170145004e0008025002601c429c805c80e30cb4840405d8cfa0172000c32d004a17a41c78519028200040f5827304da33040d3897680030cb401285e90002004c04881410a323aac03880210b622afa038c5e902820cb428c8eab0bce177433e838f0b7e037c35187d3203204b403d807111a2120401e8ada8123050428c819f004209b402fc5b10869014e6c381ce8003098400080250bd219f40298517103204b42f3805f04aa16fc010405f865a092c2f481b70b1a18340604053804a004c2f480530a7219f412a805d84ae0082029c519033e0242009c1230049000601285e9065a0e3c000851710323aac12d82551f9a3e5c0d08fc102d20892000c02500020954009802080030cb40128099049600043e7805c8003009404c824504b642cc18883170a7219f412a801300a600042d583d51d75000602f8000813317a419685190282067c42a841b01230954010407b84623c32038c31b01da3d742388f7a807719a401d402592820cb404c869d00e2092c1c08025213a083c0488d1d00f615ec6b4851680f711f403d409180e2427404880a390fe25da048c9410702053404c824b065a01c4078820f01da040439983130bc20dfc34e809108b60b240a582b506d6009427085170cfe14e41138c4d0d7e06e46ad844f0af206bc2a280a3016e0f9438240b7865a03d450740a39316263c4c6881f13110266012832d013101c6012832d0a3205040388381014617b42db869d049602441968f7b016e3ec41d08c39041e3f0422e8ba4816f07140e18f3b01da3d72051c32d0f9d01c61968071106217b204cc7cf0bd901c6196824b1f621a7404885b7071e0c047ea8573073209040768c390e7a3d741aa8fc0804b0cb4012809912ed00f60f384810c42)) (q (ReplayFast.packedGroup 6 0x17ac833808b012e026408289ab0bc600e404e83150cd603dc17c80a30bd2020a051c68301b225e204cc08b0132025c833825c811702642f5906710fe022c5a4848b006d022e43f85eb011a025c04990670206242c045890c813b026404b85e320ce2d1c081808d1221026618a866901ee419c6db888b012e17ac5e4848b16bd025e2f583150cd603dc17c866920ce2b0404b8db70e3a04a42448ab4812f419c18a866b01ee0be455b90670bc60c5433582f9157a2ae41ef80958bd22aea049c3150cd603dc17c90671586087c18a866b01ee0be48338ac30cd2222c04685491699023683383491b1a0612045c10301ee419c245891306920dac74e818281072aec08289b0810302040458a850105022e278808b09f6278c046801b06ee2bc2046c3631171022e44e8082810b18747f14083804e140409440818f92138403fc027014501f67908e7702b23bea03bcba3145101d6013834c80bb009c02e406d80da0e2a039c8fd07860f1449a89df01fa2bb2037c68b061101b62bf87eb0fda1e8c32c8d4507f2090a032c02713a901863f1802080b70d6402d405d807e0d9446d405b804e00fa02ac8d107d623e2026cbbf0c9d0126088896a802707ac0094045892602da018c49b006209242d2823e807f23641ad88f280771a1c11e85c2807326dc31089b2806f009c0fe8af280570d9402a400d801a3db2011c47d1661003601f8edd006e3eac006856d0a8a008c032806300d23ca47478fad03d605d42bd82731ba63e9c7da8645114a178444d4023801a15b40118faf08d20724041803b1e0200ac0d98712806f00fc76e800d0ada008c7d784690392020c21e84071d1e07ac20283f91f623eb40ba82731e523e9c03288a3006d00360068fb31f6210141ff805c801b3ecc0118faf010600ec780802b001a3eb40348467074a00fc15c83f91dba01bc7d581eb04e609b40ba8fa71f1a3ca402280d300723ea405e8fb50c8a11541d4901b0d2e0fac26882db03fe1abc235403980463ebc0418049091636440e3874a801b00ec392847920820ed40068c4d0071003639d85e3009a11e482083b5003a003401d87250a22146441a8d7d2086157404e817f03b63b740d78060809b1cec23c9041007612cc01c85e30a21008e0118fab07f201da011c03b1e0201340118edc809b00346ee402380463db201fc03b1e02008e0d8804d04da01347c6803b1e02008c06a8f53010e034c794805b007e00ac006827300223e9c0ba829d031a3ec47b687010ade1d146f686db03923ea415e8fb30eb601b2026ce8f00763c0401f802b00ea1bbc37d8a8b009a3eba011c0231f6201cc1ff8077858a3eb2039c0231f62016c01d8f01007e00ac7d7843f01261bf438186230a5204242058e8f07fe13dc7d6903504e6374c7d3806d8c8a3ed2011c03b1e0200fc01580231d1e01b47d789eb151501b6026802389c2016c1dd803b1e0200ac006805100223db40ba8f2900c23eb4230806d1f5e0eb403981c5007e008c19a843b014d01ce2b3856d1f6605847a9848500ca00ec780803f035501b62308065007e01f421f83a50126057c37e86f90c46434425f8609020e2a2416b841909a2135c2c484c280c3016c7b6800d002205d479481c500763c0401587251f660b142b68faf087e008a02dc03b1e0200fc0158fab080e31ec74786fd0c4610147d8805b04da041c1768f8c80b700ec78080d301aa0182026c2c50571012601d8f01005600346f683951dba07d46ee80770e5100e602683ab007201441ee85dd113500e602683ab058a3ebc02d8e8f00763c0401c85670056012481a86f50ef1012602686f107560b147d7805b00da3ed444d904108f2030c0068ca507ae05ec01085db0091016e21d843f07b2015c76e404d809a3eac7b6807300760b1402d8f29040205d404a405b9f563ebc21e845f0106159c01d8f01005601940e280231dba446c0d38712809b3eac2028fb08077023c03f853d0afa025c01d82b900763eb40068099015d00ee03f853d001a00ec74780990af900ee01d8edd1eda06d47a981c300fe159c01581a703e2131c2058fb10976032201dc07f00763eac0268cd50e4a0ae2026c07f00763eac00680991f62023429e81bb019a016c0598119066500ee01d80851f6100ee1dd807f0a7a369c6d484e101023ca42048e8f009a05bc57e803b06f102060d380810dfe31ea040c1a700fe159c01584c71c123db2026c0e5009a05bc040407f801a03046af8e8f00fe022a06bc5e30e7503067d8807f080a3eaa03fc0c11f6201fc066c3ff1f590306006809900fe0ae204cc179002101fe02d80991b4e36a4370807f0182226c2c580e90d321fe40c040c1804e04c203fc09900b60eac1ec86e10a8631c403f809900b61b842d583ab1b4e36a407485d1061901fe04c805b0dc20eac3d483d901823d4c03f843b005604bc0668fb101ae05bc1398f6d0bd21c8c7948fa7151e3ecc03281e881af3ec42058e8e819b02640d380c11ea600ac00687251abe05c47d98e8f1e523db406d80c98de21bcc01581e31f19030604c80b380b61b8404380e70f8e0eac1ec86150166150c0da85dd1b7902ce02d86e107560f6430a802701f5026604c8fb101663eb40608f2900ca0034202840b1f563a3c25a84bd04da09cc6e981cf1f1a3e9c7da81191eda1194322856f038a) (ReplayFast.packedGroup 6 0xffc2028cdb1ba6335a00bc017009a336c01183f919ad008e00b8ce3018e19f433f8195004632d43939156804719f433f83d7002e02fc04c86b900c6033402b81930c9e0f746c58cbf19be117c05f8ccb018e0264321865f0d721fc4663841317ee008c36d803919a5033600b8cad0cfa19fc1eb843b017e332c04c86430d761ae422b83ad088a267465f40638bc2026200bc017009b026405f86b91bb6193a00bc017080e19f433f83d70199005e00b84070199005e2008e150cfe19ec2888099017e1ae4327867f0cfa1aec00b80c71aee013470883ad03260c1422280cf1a0e34946c9875b0362034a026c0c71aee159c04c80bf0d7219f433f843b00c6190c207845f206a32843bb87750746342405184171bf614740f0804c81b314446f840c7818e026405f86b90c9e376c06c8d9701ab1aec33d867f01a9036606386bb0cf619fc67180d58af21442066ce070802335a063c6bb09c215d44ae409981aa031c05f867d0cb619ec33f80d91986026466b83d70876033413b8cbf0bda07ec2db81ed05261ce43a08b5b214a32b46848767120e064c66d80a719be11841ff83a501be354420c83ed19c6153c2f78ce70a2e1d3c0bb8cd3007232d2066c0d91b15026606c8d8b01b20fe466d867d0cf617b42e68ceb08ca16dc2028ce3018e330c05f8277197e033404c8cb5038a32ea06cc0d5018e19f433f8407080203646d68daf07ae241c3788dd3087633e46c08dbb0c8a267206cc401080e03641358de90cfe1bc46f540d98816101c06380bf0cfa19ec33f82770bda03646c98d8f1b320eac4838dd30e4a03341828cf51b3e366c6998d1908ca074c60e40d98b6e100420584070cf619fc67e90990dda078c0aa80d90a2e382a06cc1550cf619fc06485171c29032633f867d07ae1aec35c80c881ab02fc66580bf080e375c35d867d0cfe1ae420083d71bb203264838bb6818f03242e980d504be031a06ac25f199d034e05f8dd91bf635dc36b8d06819b19ec33f81770a2d032633e867b0bd902fe05f80c90d720b1435d80cd176e241c22840cd8cfa19fc1eb8271080e37a2064c271018f10046f540c18cf6345a05fc27104e6333a05bc027000102d60138560805308d401440b383ae3582002c0050f6502be00380ab804e289204bc02701562c1a01dc6210afe0c04023803b09de18e43ac87db06f615ac5ad824308c2025a014c029004102ae1ac8b9a814f197c33e8d9c807300e40e840a38072071a04ec0390f15026601c8d52812f00e4150409580721b4a049cc5902fe0152046cf5b1eb20ff4734408b8d5a0d5a041c5090015016e02d80be80db040c177405b86ca054202ac05b00b900662278ba7037e039c00c404781021aa201cc027027900c601389d9008e023c01c8007064e04a40188365090a0512018c0270f4e00e400383870fa640641b28047064e04a4018835b159a1dfc02a8a291102189c56b85e11db50156193853f0cfe218c245873e806300e40038365008e0c9c29f80b51c4a00c46b088811451011e01380550daa01541b4836502520d843f3804707d101561b4838f004e01241b2812906b615840238aca8093009c4ec4039804e18ba005c347001500de2c985cd205e0c7a005c5eb004e020c833800b012a022c041906700162b0c02a8ab9091604a41f58487099e2ad42a280388017020c0058049007d002e0418055006e178c833800b011a2c2a005d0670bc600dc02a808b0016023402a808300da0dcc565400b82aa020c02a80370bc6419c2f4800b160902360aa800a8117009c046808b0106015401b85e320ce2b0401f800b827e0fac279800b1e96084c78a408b8106009c5844083811a020c2f1889b0582361c00840839b1a0bac01b83150cd2178c833811b061a0b1c017801d099a030c09b8cfa80ab009c2f18eda806f0c5433585e301ee0be401b8eda80930d0c18a40378bd600dc02483150cd603dc17c866900aa222c4cb405595e2309c2f48c23183e04ac5364037809203dc2f585e9006e0c5433582f90cd2178c1f580551b6e21541cb81290ab614d444d84eb201501561f58aff15f62bd424584cf090e04a42a28aed007314ec2ba40378bd217ac024803901ee0c5433386690bc60b4c02a80830e3a00dc045848b1889022e245810d187e30cc052857f13de30a2041c0550bd6012418a80f70cd2178c046808310aa0e5c44d83eb0ab63f9c7f484f31095020e01b848b090a300a02ac5e90bd60c5433580f705f219a443f80e1116230840f388fd00e6392c2404049894a020c08180550bc617a404680488107015418a866b01ee0be458585e907be2c5202ac0550116020c43f83150cd603dc17c90670bd617a404b80ff007e061c0c187910125025e4d0899b078a392a02ac08b0922020c43f84a500720c5433580f705f21a0c2f182d3020a040c2f585e91842233c01e80550afe3502045c08310fe0c5433580f705f2265a041c3150cd603dc17c8083011604a42f5848b1611022e04181030bd602344a7848b12a1020e041808b0206023425285eb0bd2258414480aa811700e418a866b01ee0be4833812909c6152c045803f027e3a4c7f7408b81ee022c4328d7e8127446c0d7408389220c5433580f705f21884041812909c6031c2a5803f0d86022e09a81828107040c04685e907be122c4af40398126))) (q (q (ReplayFast.packedGroup 6 0x267c04f839f01620cb482f40318106000e0138002805b1474546402387ee008a015c41f004500a62508022804b14dc01140218d66008a00ac5eb001b009c00040079bce0e7a000c0010175000e075800182d6001c05580010bce009c01a4001801a000c013807f0a1600540778000802b000c29c832d0cde014c0c7400d807e000e01486a1004a2a3c0158021001a0c0400a8003083900ae0068301005500961b28014804313ec0068301002a0b4c345802706ca0d641af86a70fa61d5c033802113b200c401c80630b210086006868b002a0c04012821b00da0d64014802100ba000c1af8365004e157c52b806309121f5a010c00d0d161a9c00a830100520084015802d00061b7a016c02b0b1a18343e99019004a08d41168027005a008c022855f00070d14001402d9b66045a006c00d00420794016816a80530084006815b0c1a1ac402480b5002a0e1c3ea836706ca093c02f807b12fe201c011400d80921a1401085e7002a009c1c387d320320d941af80290fae1764416800c80530d641b285e714a217fc5274021802a001c5254015811e009c4ec80270ac2005403280590076056c0138d61145202041d3881f110e0e441b582b5073e266200ac06500b2009c01d8d61002a15144438a2902b6016200ac0271ac2005451484fb00d5005629e860d0b1a00a400a822d0bba00cc010406ba0ca1f4c80c8685004e207c43382b506d60e7c42c40658076009c0594059804e001c512403b800e179c0554031835a28a2006c78d10ce207c0ea809c800f00340b582cb213a001a006c031001a009c6b1400d801a0d6401d404787e6008a01dc03b02d600c402387d50f6a1e8c1c78a55149e2e8c6898d5d103d00ee006816b000e01641ac848b00c900360b58007065a009c0188a2f0076289c125800d142e01cc514802700b201aa039c007008e1f543da8301071e344c054881e806305ac003803106ca01cc03a802700b203e4514407586ca088a039c365044605ac0138007008e1f6c37186470faa0d9401887b50f460e3c02c8a2900ee211c6b6402f80161af435a8083136a0134009802e80df14f41a385170af900de33886b11c6a3702017c08b0d5a01bc2bc85310a761af466a850f0a12009c6ed812d005e17942ed84cd007a0f8a017cddb058a00bc18680370bbe01d2017c12d004600bc0d184cd00e602167f08fdd0a3e3d6203ac12d099a12044698073010a079a037c0d7011501a600e87230115005e00b8e1880c3005c048405f802e14ba028c0171201013e00b82108097005c35f4003804a000c136818e80070094136802500a2017c012821b007e000c04a87d50eaa1f4c3ab804b0056013c1b380610aaa269407b839d02fe0dac09a806e80c3005c01f89011351013e350803f0a21000e0288025009e000c2d88060809f00fc3508511002e0e3c1b3804b0056009410d80510ace24045a886a306b20bbc3e980f7059a05fc09a87910b620f3402880250b62086c5a882ef0056055403181f70e5641fc0c88f59011a39a41fe804f1bb6038c4fb8f6113fa18744fc404b804a16bc028402b807e009c350804b00562392025c03f004a086c013804b0ac201a4342868b1ddd01a61ac806d00b9012e03180271ac201a4092802700c635840258075011228a203ac01700a21834358802700c6358424380b31202047a034c0690d62014403d802700c602ca035c48b025101a60318027009606746b0404b80a2000c3508075007e009402580690a3616c4027811a80d3005c00180510c1a1ac40138901060d012e1368024807f023c02880250b62014401f802504d609b4030403f8006012c5868027000601a40358a29007e141c4ec808991260e9c15a817280d701a4025835906ca0702034c063032d01861ab804f895a026a025c01700a20f3c30a802500c6009c01a80ad12021c24027826b031d00960288021011e0094030882b009500960348051011e018c0138025006b04a42458590804b005c0108615120214bc33786650cda19c40118025077601ac044843719aa00d400f8725077a2c9414a8e3f0bad01a6034802300a237541dd858d00c2009c0448560812b0e1c0f786a4811313ec0f980dc80d301442c680611baa0eec0108063004e109c49285a7042a01a42478b510d4a1f542b0824f024d01a600b86070d62172c05240638bce0146044805080b7005c397820a80a302bc52f404d802e00644804039870e1f4c80c868510ce207c40883750139008e013805a802f00e400b83ff080a37ac0648de8802f005c0118275009a05d40604023809a01440318023002e02fc35d867d0cbe196c331867b0cfe1ae439282c5063e114428b817d074209841908003078237a2031c0d500c6008c05f86b90c9e196c35d865f0cc619847108ddf0aea387c70a864502ca0b1410c406387c2014601180bf0d72193c00b865b0cf60984053404d802e09d46f84023804600e613a80168047008c01c8ddb1bd500e633d867f07fe0362011c0bf1ba2008c00b867d0cf617b4130826d0b6e17340068d891bd60a4c0fd846107fe340404a8df103d605d46b781c51a79008e35d80231bd6173439d85788047005c32185670d7619f433f86b900d211841fc8de907ae01441ee843b0af235bc1d6848d08ae1dd405e80a31bc9005e00b840b002e026405f86b90c9e) (ReplayFast.packedGroup 4 0x4e20384012009000e00680110a82002c286866f06a2361c0014011801a1504005850d00261c5c3568d870022063a009c00d0bc6002c35586ad0d6a150425d81bd0962006c2868d87016e00440198013037e006473f4033801a002c35a85410b5a1aac258805a8027004c1264031861a0d5a017c085080e0342012c0d108023fa47ad851f1fc9005604b854d1da1004e0278276801f009402540038d9e063a000c0270002020c1a38027000614f45cb801307420e740c780b708d9000e04185e3068e009c001812d001e3c241fc84071e1601c4723400f8106009c09683470006178c44d8f0b080236347234003802a003c00183470bc6007c013848111a21a343e783a1073a00f40f382b506d62712001c0150005007e287800a802b14f42bc801501ee14f40dc8189001e076c002801f005e01bc1ce401f800a2e5c19683a1041e11d405b86650476007c86c8036805f03dc29e81b9226e03dc028800d000a009c3ca83470016361c01781eb013e2d8c034400f81ee020c00780030a721e542bb81eb037203b4049400f8a7215e41a2800f065a077a007c0f7068a015429c8031189a19a4337867700c209d4019807d080e003a019c16302ae397c1fc8e60806309d407b834500aa22cc01380310f2a00cc13c815704dd00ce02b8539009a)) (q (ReplayFast.packedGroup 3 0x6ec2f180c3058e007c0088005002e1124225801300960054668827d0b7a0a3a00bc00d0016150c1ce80091c7a05e40ec85e301860b1c0028024801300240068005073a0e841518d3b17f202842a1869b018a099c12d8273028e063c38b8017003200b45d3844f089600ba00cc0b90056011c0148e40802f0e8412d8267018a0e7415187a5010e01e2008c87b000f0034000c0030016000428940038006006c4bb4003801a002c35685410a1a361c00181eb039e09cc19986cf000e2ffc8744003801a006400580110d5a178c355800300360d5c00b830c8033003400586ad0006143436c80b68027004c76083f91d91) (q (ReplayFast.packedGroup 2 0x140aa80010bc60e8400481a700060e3c1eb83570c0a359c00584071dca3ddc7f080431b49002e7568e851cea395c71881c90081002600680cb013e2d8c00e85e3006100060068001000a0e7400481d90a8606ec00783a104b6002a007c5430042003c2258022801700340058543073a002471e817903b2) (ReplayFast.packedGroup 0 0x2710b200341a3802712ee0e8413383a104e600342f4800d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31014 : (runProg 6 (evenMask 217) (s31014,get4 s31014 0) p31014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h36 h40 h64 h80 h84 h86 h93 h100 h104 h107 h116 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s31014 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u86 86),Z7793,(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z5036,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5713,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2766,Z6588,Z2766,Z2766⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4526,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1047 u23 23),(R (R Z5282 u86 86) u107 107),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z5833,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6793,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z455,Z4795,Z455,Z455⟩,⟨Z1341,(R Z5382 u107 107),Z1341,Z1341⟩,⟨(R u36 Z2259 36),(R Z6062 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3378,(R Z7097 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z594 u80 80),(R Z4927 u86 86),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1585,(R Z5532 u93 93),Z1585,Z1585⟩,⟨(R u57 Z2512 57),Z6350,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,(R Z7454 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4118 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z5200 u86 86),Z882,Z882⟩,⟨Z1900,(R Z5757 u107 107),Z1900,Z1900⟩,⟨Z2830,Z6698,Z2830,Z2830⟩⟩,⟨⟨(R Z297 u86 86),Z4650,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u71 Z1161 71),(R Z5305 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z5866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6832,Z3071,Z3071⟩⟩,⟨⟨Z483,(R Z4823 u93 93),Z483,Z483⟩,⟨Z1391,(R (R Z5422 u93 93) u107 107),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),Z6128,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,(R Z7194 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z649 u93 93),Z4949,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5559 u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6400,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3775,Z7548,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4252 u86 86) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z5224 u86 86) u93 93),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u40 Z1937 40),Z5784,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2877 u127 127),Z6734,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4726 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5324,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2185,Z5976,Z2185,Z2185⟩,⟨Z3231,Z6860,Z3231,Z3231⟩⟩,⟨⟨Z514,Z4862,Z514,Z514⟩,⟨(R u84 Z1435 84),Z5440,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2393 126),Z6200,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,Z7258,Z3506,Z3506⟩⟩,⟨⟨Z705,(R Z4969 u93 93),Z705,Z705⟩,⟨(R u36 Z1723 36),(R (R Z5586 u93 93) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2634 u52 52),(R Z6456 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3827,(R Z7648 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z88,(R Z4366 u127 127),Z88,Z88⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5242 u86 86),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5808 u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2952 121),Z6757,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4775 u86 86) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),Z5344,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨Z3331,Z6978,Z3331,Z3331⟩⟩,⟨⟨Z555,Z4886,Z555,Z555⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5504,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2451 u127 127),Z6280,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3642,(R Z7361 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z751 71),(R Z5003 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z5625,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6524,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3866,(R Z7745 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4026,Z7822,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5044,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1833 36),(R Z5723 u107 107),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2771,Z6604,Z2771,Z2771⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4562,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u86 86),(R Z5290 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2044 40),Z5841,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z3021 57),Z6798,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z462,Z4800,Z462,Z462⟩,⟨(R Z1364 u28 28),(R Z5387 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2280,Z6076,Z2280,Z2280⟩,⟨Z3385,(R Z7129 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z4933 u86 86),Z599,Z599⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5539 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2525 57),(R Z6362 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3718,(R Z7471 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4199 u86 86) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R Z5204 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1908,Z5765,Z1908,Z1908⟩,⟨Z2837,Z6714,Z2837,Z2837⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z4666,(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R u71 Z1169 71),(R (R Z5309 u86 86) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5871 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6842 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z487,(R Z4829 u107 107),Z487,Z487⟩,⟨(R u84 Z1422 84),(R Z5426 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2342,Z6148,Z2342,Z2342⟩,⟨Z3469,(R Z7217 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z653,Z4956,Z653,Z653⟩,⟨(R u1 Z1675 1),(R (R Z5565 u93 93) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6412 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3782,(R Z7588 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4260 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R Z5228 u86 86) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1957,(R Z5791 u107 107),Z1957,Z1957⟩,⟨(R u116 Z2905 116),Z6740,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4738,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R Z5330 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2194,Z5984,Z2194,Z2194⟩,⟨(R (R Z3235 u61 61) u64 64),Z6866,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z525,Z4866,Z525,Z525⟩,⟨Z1439,Z5470,Z1439,Z1439⟩,⟨Z2404,Z6224,Z2404,Z2404⟩,⟨Z3524,Z7268,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R Z4973 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,Z5610,Z1743,Z1743⟩,⟨(R u116 Z2642 116),Z6472,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3833,Z7659,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4405 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5246 u86 86) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1992 7),(R (R Z5813 u107 107) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z6769 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4779 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u93 93),Z5349,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2246,Z6020,Z2246,Z2246⟩,⟨Z3339,(R Z6995 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z570 u28 28),Z4891,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5508 u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u40 Z2459 40),(R Z6300 u80 80),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3656,(R (R Z7401 u28 28) u80 80),Z3656,Z3656⟩⟩,⟨⟨Z771,Z5016,Z771,Z771⟩,⟨(R u36 Z1771 36),(R Z5631 u127 127),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6538 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3881,(R Z7751 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4034,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z5055 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R Z5737 u127 127),Z1879,Z1879⟩,⟨(R u126 Z2809 126),Z6630,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4594 u107 107),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1077,(R (R Z5297 u86 86) u127 127),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z5850,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),Z6810,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z473,Z4808,Z473,Z473⟩,⟨Z1378,Z5401,Z1378,Z1378⟩,⟨(R (R Z2289 u100 100) u107 107),Z6100,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3413,Z7145,Z3413,Z3413⟩⟩,⟨⟨Z620,(R Z4938 u93 93),Z620,Z620⟩,⟨(R u30 Z1608 30),(R Z5547 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2542 121),Z6372,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3738,Z7508,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4221 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),(R (R Z5208 u86 86) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1919,(R Z5773 u127 127),Z1919,Z1919⟩,⟨Z2852,(R Z6721 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z321 71),Z4693,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5313 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z5958,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6848,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z491,Z4836,Z491,Z491⟩,⟨Z1427,(R (R Z5430 u93 93) u127 127),Z1427,Z1427⟩,⟨(R u126 Z2377 126),(R Z6176 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3488,Z7232,Z3488,Z3488⟩⟩,⟨⟨Z663,Z4960,Z663,Z663⟩,⟨(R u65 Z1695 65),(R (R Z5576 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),Z6424,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3789,(R Z7593 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4302,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),(R (R Z5232 u86 86) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1971 u104 104),(R Z5797 u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2939 57),Z6745,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4746,Z387,Z387⟩,⟨Z1235,(R Z5334 u93 93),Z1235,Z1235⟩,⟨Z2204,(R Z5992 u28 28),Z2204,Z2204⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩,⟨⟨(R Z544 u107 107),(R Z4873 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u30 Z1450 30),(R (R Z5480 u107 107) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2423,Z6244,Z2423,Z2423⟩,⟨Z3548,(R Z7300 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z722 7),(R Z4977 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z5614,Z1756,Z1756⟩,⟨(R u116 Z2647 116),(R Z6494 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3854,Z7708,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4437,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5271 u86 86),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1997 7),Z5819,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),(R Z6780 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4783 u86 86) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,(R Z5373 u107 107),Z1317,Z1317⟩,⟨(R u36 Z2250 36),Z6040,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3353,(R Z7043 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z576,Z4901,Z576,Z576⟩,⟨Z1560,(R Z5513 u93 93),Z1560,Z1560⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6312 u28 28) u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3665,(R Z7427 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R Z780 u8 8),(R Z5022 u107 107),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R Z1814 u100 100),(R Z5642 u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2735,(R Z6554 u28 28),Z2735,Z2735⟩,⟨Z3885,(R Z7765 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4046 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z5195 u86 86),Z859,Z859⟩,⟨Z1894,(R Z5751 u127 127),Z1894,Z1894⟩,⟨Z2825,Z6652,Z2825,Z2825⟩⟩,⟨⟨Z291,(R (R Z4618 u107 107) u127 127),Z291,Z291⟩,⟨Z1082,(R Z5301 u86 86),Z1082,Z1082⟩,⟨(R u57 Z2099 57),(R Z5861 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),Z6820,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z479,(R Z4813 u93 93),Z479,Z479⟩,⟨Z1386,(R Z5417 u127 127),Z1386,Z1386⟩,⟨(R (R Z2293 u100 100) u107 107),Z6114,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3425,Z7157,Z3425,Z3425⟩⟩,⟨⟨Z629,Z4945,Z629,Z629⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5553 u93 93) u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2550 121),Z6386,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3757,(R Z7530 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4242 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u86 86),(R Z5218 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1923,Z5780,Z1923,Z1923⟩,⟨(R Z2872 u127 127),Z6728,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4710,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5318 u107 107),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2175,Z5968,Z2175,Z2175⟩,⟨(R u126 Z3204 126),Z6855,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z497,Z4856,Z497,Z497⟩,⟨(R u84 Z1431 84),Z5435,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2386 126),Z6188,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,(R Z7251 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4964,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1706,(R Z5581 u93 93),Z1706,Z1706⟩,⟨Z2626,Z6440,Z2626,Z2626⟩,⟨Z3806,Z7614,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4340,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1002 84),(R Z5237 u86 86),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1975,(R (R Z5801 u107 107) u127 127),Z1975,Z1975⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6751,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4768 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R Z5338 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z6000,Z2210,Z2210⟩,⟨Z3325,(R Z6939 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z548,Z4877,Z548,Z548⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5498 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2431,Z6260,Z2431,Z2431⟩,⟨Z3579,(R Z7354 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z745 71),Z4987,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1760 u100 100),(R Z5620 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2693 116),Z6506,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3861,(R Z7740 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4462,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1023,(R (R Z5277 u86 86) u107 107),Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z5828,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2964 121),(R Z6786 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z444,(R Z4790 u107 107),Z444,Z444⟩,⟨(R Z1337 u94 94),Z5378,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2254,Z6050,Z2254,Z2254⟩,⟨Z3372,(R (R Z7072 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z587,(R Z4922 u86 86),Z587,Z587⟩,⟨(R Z1577 u23 23),(R Z5517 u93 93),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6324 u80 80),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3691,(R (R Z7446 u28 28) u80 80),Z3691,Z3691⟩⟩,⟨⟨Z811,(R Z5026 u107 107),Z811,Z811⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5647,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6572,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3947,Z7778,Z3947,Z3947⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4006,Z7799,(R u1 Z5 1)⟩,⟨(R u1 Z825 1),Z5037,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1827 36),Z5714,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2767,Z6592,Z2767,Z2767⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4542,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u23 23),(R (R Z5283 u86 86) u107 107),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5834 u127 127),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z3018,Z6794,Z3018,Z3018⟩⟩,⟨⟨Z456,Z4796,Z456,Z456⟩,⟨Z1355,(R Z5383 u107 107),Z1355,Z1355⟩,⟨(R u36 Z2260 36),(R Z6064 u28 28),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3380,Z7100,Z3380,Z3380⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4928 u86 86) u107 107),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1600 u93 93),(R Z5534 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2515 57),Z6352,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3712,(R Z7461 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4191 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R Z5201 u86 86),Z883,Z883⟩,⟨Z1902,(R Z5758 u107 107),Z1902,Z1902⟩,⟨Z2831,Z6700,Z2831,Z2831⟩⟩,⟨⟨(R Z298 u86 86),Z4654,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u71 Z1163 71),(R (R Z5306 u86 86) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z5868 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6839 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z484,(R Z4824 u93 93),Z484,Z484⟩,⟨Z1392,(R Z5423 u93 93),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),Z6136,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,(R Z7195 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z650 u93 93),Z4950,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1659,(R Z5561 u93 93),Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6404,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3776,Z7549,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4253,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u23 23),(R (R Z5225 u86 86) u93 93),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5785 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,Z6735,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z331 71),(R Z4732 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),(R Z5326 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2186,Z5978,Z2186,Z2186⟩,⟨(R (R Z3232 u61 61) u64 64),Z6862,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z515,Z4863,Z515,Z515⟩,⟨Z1436,Z5441,Z1436,Z1436⟩,⟨(R u126 Z2394 126),Z6204,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,Z7259,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4970 u93 93) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1724 36),Z5601,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2635 u52 52),Z6460,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3828,Z7652,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4380 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5243 u86 86),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5810 u107 107) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2953 121),Z6758,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4776 u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),Z5345,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6014,Z2243,Z2243⟩,⟨Z3333,Z6988,Z3333,Z3333⟩⟩,⟨⟨Z557,Z4887,Z557,Z557⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5505 u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6284,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3645,Z7370,Z3645,Z3645⟩⟩,⟨⟨(R Z754 u80 80),(R Z5012 u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1767 36),Z5626,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6532,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3868,(R Z7747 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4028,Z7827,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z5045,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5725,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u126 Z2800 126),Z6614,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4570,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5291 u86 86) u127 127),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z5844,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u57 Z3022 57),Z6799,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z467,(R Z4804 u107 107),Z467,Z467⟩,⟨(R Z1365 u28 28),(R (R Z5389 u107 107) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2281,Z6080,Z2281,Z2281⟩,⟨Z3386,(R Z7130 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z609,(R Z4934 u86 86),Z609,Z609⟩,⟨(R Z1604 u127 127),(R (R Z5542 u93 93) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2535 121),(R Z6364 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3719,Z7489,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4200 u86 86) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),(R Z5205 u86 86),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1909,Z5770,Z1909,Z1909⟩,⟨Z2839,Z6715,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),Z4668,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5310 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2160 u58 58),(R Z5872 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u116 Z3105 116),(R Z6844 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z488,Z4832,Z488,Z488⟩,⟨Z1423,(R Z5427 u93 93),Z1423,Z1423⟩,⟨Z2344,Z6160,Z2344,Z2344⟩,⟨Z3470,Z7220,Z3470,Z3470⟩⟩,⟨⟨Z654,(R Z4957 u107 107),Z654,Z654⟩,⟨(R u65 Z1689 65),(R (R Z5571 u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2589 116),Z6416,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3784,(R Z7589 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4278 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R (R Z5229 u86 86) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1960,(R Z5793 u107 107),Z1960,Z1960⟩,⟨(R u116 Z2911 116),Z6741,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4741,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),(R (R Z5331 u93 93) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2196,Z5986,Z2196,Z2196⟩,⟨Z3317,Z6878,Z3317,Z3317⟩⟩,⟨⟨Z540,(R Z4867 u127 127),Z540,Z540⟩,⟨(R u84 Z1440 84),Z5471,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2407,Z6232,Z2407,Z2407⟩,⟨Z3545,Z7274,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z716 7),(R Z4974 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z5611,Z1744,Z1744⟩,⟨(R u116 Z2644 116),Z6480,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3835,(R Z7688 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4407 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5267 u86 86) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1993 7),(R (R Z5815 u107 107) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z6771,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4780 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z5351 u127 127),Z1288,Z1288⟩,⟨(R u36 Z2247 36),Z6026,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3341,(R Z6997 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z571 u28 28),(R Z4893 u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1553,(R Z5510 u93 93),Z1553,Z1553⟩,⟨Z2461,(R Z6304 u80 80),Z2461,Z2461⟩,⟨Z3658,(R Z7404 u80 80),Z3658,Z3658⟩⟩,⟨⟨Z774,Z5017,Z774,Z774⟩,⟨(R u36 Z1773 36),Z5632,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6542 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3882,(R Z7753 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4038,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z5056 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z5741,Z1885,Z1885⟩,⟨(R u126 Z2812 126),Z6632,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4595 u107 107),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u30 Z1078 30),(R Z5298 u86 86),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2089 57),(R Z5851 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z6811,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,Z4810,Z476,Z476⟩,⟨Z1379,(R Z5402 u127 127),Z1379,Z1379⟩,⟨(R (R Z2290 u100 100) u107 107),Z6104,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3415,Z7152,Z3415,Z3415⟩⟩,⟨⟨Z621,Z4939,Z621,Z621⟩,⟨(R u30 Z1609 30),(R Z5549 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2544 121),Z6374,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3739,Z7518,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4224 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z905 84),(R Z5209 u86 86),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1920,Z5776,Z1920,Z1920⟩,⟨Z2855,Z6722,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z322 71),Z4695,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,Z5314,Z1177,Z1177⟩,⟨Z2166,Z5960,Z2166,Z2166⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6849,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z492,(R Z4837 u127 127),Z492,Z492⟩,⟨(R u84 Z1428 84),Z5432,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2380 126),Z6178,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z7241,Z3489,Z3489⟩⟩,⟨⟨(R u30 Z664 30),Z4961,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1698 65),(R Z5577 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6428,Z2605,Z2605⟩,⟨Z3801,(R Z7594 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4310 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R (R Z5233 u86 86) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1972 u104 104),(R Z5798 u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2940 57),Z6747,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4747,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5335 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z5994,Z2207,Z2207⟩,⟨Z3321,(R Z6922 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z545 u107 107),(R Z4874 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u30 Z1455 30),(R Z5487 u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2425,Z6248,Z2425,Z2425⟩,⟨Z3550,(R Z7322 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4978 u93 93) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z5616 u127 127),Z1757,Z1757⟩,⟨(R u116 Z2649 116),(R Z6496 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3858,(R Z7735 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,Z4442,Z141,Z141⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5273 u86 86),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2016 71),Z5820,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R Z6782 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4785 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z5375,Z1322,Z1322⟩,⟨(R u36 Z2251 36),(R Z6044 u80 80),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3355,Z7046,Z3355,Z3355⟩⟩,⟨⟨Z580,(R Z4902 u127 127),Z580,Z580⟩,⟨Z1566,(R Z5514 u93 93),Z1566,Z1566⟩,⟨Z2481,(R Z6316 u80 80),Z2481,Z2481⟩,⟨Z3672,(R Z7437 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R Z782 u8 8),(R Z5023 u107 107),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5643,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2738,(R Z6556 u28 28),Z2738,Z2738⟩,⟨Z3895,Z7769,Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R Z5197 u86 86),Z864,Z864⟩,⟨Z1895,(R Z5752 u127 127),Z1895,Z1895⟩,⟨Z2826,Z6664,Z2826,Z2826⟩⟩,⟨⟨(R Z294 u86 86),Z4622,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u30 Z1087 30),(R (R Z5302 u86 86) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2115 121),(R Z5862 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z6821,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z480,(R Z4816 u93 93),Z480,Z480⟩,⟨Z1388,(R Z5418 u93 93),Z1388,Z1388⟩,⟨(R Z2294 u100 100),Z6116,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3427,(R Z7178 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z632,Z4946,Z632,Z632⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5554 u93 93) u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z6390,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3760,Z7532,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4246 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5219 u86 86),Z917,Z917⟩,⟨Z1924,Z5781,Z1924,Z1924⟩,⟨(R Z2873 u127 127),Z6731,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4716,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1204 u20 20) u23 23),Z5321,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2177,(R Z5970 u80 80),Z2177,Z2177⟩,⟨(R u126 Z3205 126),Z6856,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z499,(R Z4859 u107 107),Z499,Z499⟩,⟨Z1432,Z5437,Z1432,Z1432⟩,⟨(R u126 Z2388 126),Z6192,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,(R Z7253 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4965 u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1712,(R (R Z5583 u93 93) u127 127),Z1712,Z1712⟩,⟨Z2629,Z6446,Z2629,Z2629⟩,⟨Z3821,Z7615,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4356,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5238 u86 86) u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1976 u104 104),(R Z5804 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2949 121),Z6753,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4770 u86 86) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R Z5339 u93 93) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,Z6002,Z2212,Z2212⟩,⟨Z3326,Z6955,Z3326,Z3326⟩⟩,⟨⟨Z550,Z4878,Z550,Z550⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5499,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6264,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3609,(R Z7355 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),Z4988,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u100 100),(R Z5621 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2694 116),Z6508,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3862,(R Z7741 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4466 u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1032,(R (R Z5278 u86 86) u107 107),Z1032,Z1032⟩,⟨(R u71 Z2022 71),Z5829,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6787 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z450,Z4792,Z450,Z450⟩,⟨Z1338,Z5379,Z1338,Z1338⟩,⟨(R u36 Z2256 36),Z6052,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3373,(R Z7074 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z588,(R (R Z4923 u86 86) u93 93),Z588,Z588⟩,⟨(R Z1578 u23 23),(R Z5518 u93 93),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6328 u80 80),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3696,(R (R Z7449 u28 28) u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z814 1),(R Z5027 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1820 36),(R Z5649 u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2748,Z6574,Z2748,Z2748⟩,⟨Z3955,Z7781,Z3955,Z3955⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4014 u107 107),Z7800,(R u1 Z6 1)⟩,⟨(R u1 Z827 1),Z5039,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5715,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨Z2769,Z6600,Z2769,Z2769⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4548,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1062,(R (R (R Z5284 u86 86) u107 107) u127 127),Z1062,Z1062⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z5836 u127 127),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u57 Z3019 57),(R Z6796 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z459,(R Z4798 u127 127),Z459,Z459⟩,⟨Z1358,(R Z5384 u107 107),Z1358,Z1358⟩,⟨Z2261,Z6068,Z2261,Z2261⟩,⟨Z3382,Z7121,Z3382,Z3382⟩⟩,⟨⟨(R Z597 u80 80),(R Z4931 u86 86),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5535 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z6356,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,(R Z7465 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4192 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u20 20),(R Z5202 u86 86),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1903,(R Z5759 u107 107),Z1903,Z1903⟩,⟨Z2833,Z6708,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z313 7),Z4661,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1165 71),(R Z5307 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z5869,Z2136,Z2136⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6840 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z485,(R (R Z4825 u93 93) u127 127),Z485,Z485⟩,⟨Z1393,(R Z5424 u93 93),Z1393,Z1393⟩,⟨Z2334,Z6142,Z2334,Z2334⟩,⟨Z3445,Z7203,Z3445,Z3445⟩⟩,⟨⟨(R Z651 u93 93),(R Z4951 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1672 1),(R Z5562 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6408,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3778,Z7572,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4255,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5226 u86 86) u93 93) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1955,(R Z5787 u127 127),Z1955,Z1955⟩,⟨(R u40 Z2888 40),Z6737,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4734 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),(R Z5327 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2187,Z5980,Z2187,Z2187⟩,⟨(R (R Z3233 u61 61) u64 64),Z6863,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z519,Z4864,Z519,Z519⟩,⟨(R u84 Z1437 84),(R Z5463 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2401,Z6208,Z2401,Z2401⟩,⟨Z3519,Z7264,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R Z4971 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1726 36),Z5605,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2637 u52 52),Z6464,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3829,Z7654,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5244 u86 86),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5811 u107 107),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2954 121),Z6760,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4777 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5347,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2244 36),Z6016,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3335,(R Z6993 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z561,(R Z4888 u127 127),Z561,Z561⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5506,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6292,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3649,Z7377,Z3649,Z3649⟩⟩,⟨⟨Z765,Z5014,Z765,Z765⟩,⟨(R u36 Z1768 36),Z5628,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u116 Z2703 116),(R Z6534 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3875,(R Z7748 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4030,Z7829,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5048,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5731 u127 127),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u126 Z2803 126),Z6620,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z247,Z4578,Z247,Z247⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5292 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u40 (R Z2054 u8 8) 40),(R Z5846 u127 127),(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨(R u57 Z3029 57),Z6802,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z470,Z4806,Z470,Z470⟩,⟨Z1372,Z5390,Z1372,Z1372⟩,⟨Z2284,Z6086,Z2284,Z2284⟩,⟨Z3388,(R Z7133 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z615,(R Z4935 u86 86),Z615,Z615⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5544 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2538 121),Z6368,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3722,(R Z7491 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4201 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R Z5206 u86 86),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1911,Z5771,Z1911,Z1911⟩,⟨(R Z2848 u23 23),(R Z6716 u80 80),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u71 Z319 71),Z4682,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5311 u86 86) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5954,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),(R Z6845 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z489,Z4833,Z489,Z489⟩,⟨(R u84 Z1425 84),(R Z5428 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2345,Z6168,Z2345,Z2345⟩,⟨Z3471,(R Z7228 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u30 Z655 30),Z4958,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1692 65),(R Z5573 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2598 116),Z6418,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3786,(R Z7590 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4286,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R (R Z5230 u86 86) u93 93),Z969,Z969⟩,⟨Z1968,(R Z5794 u107 107),Z1968,Z1968⟩,⟨(R u116 Z2917 116),Z6742,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4742 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,(R Z5332 u93 93),Z1228,Z1228⟩,⟨Z2198,Z5988,Z2198,Z2198⟩,⟨Z3318,(R Z6891 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z541 u107 107),(R Z4868 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1443,(R Z5472 u127 127),Z1443,Z1443⟩,⟨Z2413,(R Z6236 u80 80),Z2413,Z2413⟩,⟨Z3546,Z7275,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z719 7),(R Z4975 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z5612,Z1746,Z1746⟩,⟨(R u116 Z2645 116),Z6484,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3837,(R Z7693 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4408 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5268 u86 86) u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1995 7),(R (R Z5816 u107 107) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z6772,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4781 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1305 30),Z5363,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2248,Z6028,Z2248,Z2248⟩,⟨Z3351,(R Z7000 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z572 u28 28),Z4894,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1554,(R Z5511 u93 93),Z1554,Z1554⟩,⟨(R u40 Z2463 40),(R Z6308 u80 80),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3661,(R (R Z7413 u28 28) u80 80),Z3661,Z3661⟩⟩,⟨⟨Z777,Z5018,Z777,Z777⟩,⟨Z1791,Z5635,Z1791,Z1791⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6544 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3883,(R Z7755 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z5193 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z5748,Z1888,Z1888⟩,⟨(R u126 Z2815 126),Z6638,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4610 u107 107),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1079,(R Z5299 u86 86),Z1079,Z1079⟩,⟨(R u57 Z2095 57),(R Z5852 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z6814,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z477,Z4811,Z477,Z477⟩,⟨Z1384,(R Z5407 u127 127),Z1384,Z1384⟩,⟨(R Z2291 u107 107),Z6108,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3417,Z7154,Z3417,Z3417⟩⟩,⟨⟨Z623,Z4941,Z623,Z623⟩,⟨Z1614,(R (R Z5550 u93 93) u127 127),Z1614,Z1614⟩,⟨(R u121 Z2547 121),Z6376,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,(R Z7525 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,(R Z4235 u86 86),Z35,Z35⟩,⟨(R u84 Z906 84),(R Z5212 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1921,Z5777,Z1921,Z1921⟩,⟨Z2863,Z6723,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z324 71),(R Z4706 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z5316,Z1182,Z1182⟩,⟨Z2171,Z5962,Z2171,Z2171⟩,⟨(R u126 Z3197 126),Z6850,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z493,Z4849,Z493,Z493⟩,⟨(R u84 Z1429 84),Z5433,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2382 126),Z6180,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,(R Z7248 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z683,Z4962,Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z5578 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6434,Z2611,Z2611⟩,⟨Z3803,(R Z7596 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4316 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5234 u86 86) u93 93) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1973 u104 104),(R Z5799 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2945 57),(R Z6749 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4748,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5336 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2208,Z5996,Z2208,Z2208⟩,⟨Z3322,Z6925,Z3322,Z3322⟩⟩,⟨⟨Z546,(R (R Z4875 u107 107) u127 127),Z546,Z546⟩,⟨Z1461,(R Z5493 u127 127),Z1461,Z1461⟩,⟨Z2426,Z6252,Z2426,Z2426⟩,⟨Z3564,Z7325,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),Z4983,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z5618 u107 107),Z1758,Z1758⟩,⟨Z2658,Z6500,Z2658,Z2658⟩,⟨Z3859,(R Z7737 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4453,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5275 u86 86),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4786,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,Z5376,Z1328,Z1328⟩,⟨Z2252,Z6046,Z2252,Z2252⟩,⟨Z3357,(R Z7058 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z581,(R Z4903 u127 127),Z581,Z581⟩,⟨Z1572,(R Z5515 u93 93),Z1572,Z1572⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6320 u80 80),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3689,(R (R Z7444 u28 28) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R Z783 u8 8),(R Z5024 u107 107),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5644,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6560 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3923,Z7772,Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z871,(R Z5198 u86 86),Z871,Z871⟩,⟨Z1897,(R Z5754 u107 107),Z1897,Z1897⟩,⟨Z2827,Z6672,Z2827,Z2827⟩⟩,⟨⟨Z295,Z4624,Z295,Z295⟩,⟨Z1088,(R Z5303 u86 86),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z5863,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z6822,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z481,(R Z4820 u93 93),Z481,Z481⟩,⟨Z1389,(R Z5420 u93 93),Z1389,Z1389⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨Z3428,Z7181,Z3428,Z3428⟩⟩,⟨⟨(R Z646 u93 93),Z4947,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5555 u93 93) u107 107),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2556,Z6392,Z2556,Z2556⟩,⟨Z3762,Z7535,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4248 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z5221 u86 86) u127 127),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u40 Z1925 40),(R Z5782 u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2875 u127 127),Z6732,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4722,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5322,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2180,(R Z5972 u80 80),Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z6857,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z500,Z4860,Z500,Z500⟩,⟨Z1433,Z5438,Z1433,Z1433⟩,⟨(R u126 Z2390 126),(R Z6194 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,(R Z7254 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z703 u94 94),(R Z4966 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1714 36),(R Z5584 u93 93),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2632,Z6448,Z2632,Z2632⟩,⟨Z3823,Z7639,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),(R Z5240 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,(R Z5805 u107 107),Z1977,Z1977⟩,⟨(R u121 Z2950 121),(R Z6754 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4771 u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1254 57),Z5342,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,Z6004,Z2213,Z2213⟩,⟨Z3327,(R Z6961 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z551,(R Z4882 u127 127),Z551,Z551⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5500,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2449 u107 107),Z6268,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3610,(R Z7358 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),(R Z4990 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u100 100),(R Z5622 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6512,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3863,(R Z7742 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4518 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u23 23),(R (R Z5279 u86 86) u107 107),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u71 Z2023 71),(R Z5831 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6789 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z452,Z4793,Z452,Z452⟩,⟨(R Z1339 u94 94),Z5380,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2257 36),Z6056,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3375,(R Z7075 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z592,(R Z4924 u86 86),Z592,Z592⟩,⟨(R Z1579 u23 23),(R Z5519 u93 93),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6340 u80 80),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3707,(R (R Z7450 u28 28) u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5028 u107 107) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1822 36),(R Z5651 u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2755,Z6576,Z2755,Z2755⟩,⟨Z3963,Z7783,Z3963,Z3963⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4022,Z7814,(R u1 Z10 1)⟩,⟨(R u65 Z840 65),(R Z5041 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5718 u107 107),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨Z2770,Z6602,Z2770,Z2770⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5286 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z5837 u127 127),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u57 Z3020 57),Z6797,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z461,(R Z4799 u93 93),Z461,Z461⟩,⟨Z1361,(R Z5385 u107 107),Z1361,Z1361⟩,⟨(R u36 Z2262 36),Z6074,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3384,(R Z7128 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z598 u80 80),(R Z4932 u86 86),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5538 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2524 57),Z6360,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3716,(R Z7470 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4197 u86 86) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z886 u20 20),(R Z5203 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1905,(R (R Z5760 u107 107) u127 127),Z1905,Z1905⟩,⟨Z2836,Z6713,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),Z4662,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5308 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5870 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6841 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z486,Z4828,Z486,Z486⟩,⟨Z1421,(R Z5425 u93 93),Z1421,Z1421⟩,⟨Z2336,Z6144,Z2336,Z2336⟩,⟨Z3446,Z7208,Z3446,Z3446⟩⟩,⟨⟨Z652,(R Z4952 u93 93),Z652,Z652⟩,⟨(R u1 Z1674 1),(R Z5563 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6410 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3780,(R Z7578 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4259 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),(R (R Z5227 u86 86) u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1956,(R Z5788 u127 127),Z1956,Z1956⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6738 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4737 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1217,(R Z5329 u93 93),Z1217,Z1217⟩,⟨Z2188,Z5982,Z2188,Z2188⟩,⟨(R (R Z3234 u61 61) u64 64),Z6865,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4865,Z522,Z522⟩,⟨(R u84 Z1438 84),Z5468,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2402,Z6212,Z2402,Z2402⟩,⟨Z3521,Z7265,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),(R Z4972 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R Z5608 u107 107),Z1729,Z1729⟩,⟨(R u116 Z2640 116),Z6468,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3830,Z7656,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5245 u86 86),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1990 7),(R Z5812 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z6764 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4778 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5348,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,Z6018,Z2245,Z2245⟩,⟨Z3337,(R Z6994 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z564,Z4889,Z564,Z564⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5507 u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2454,(R Z6296 u80 80),Z2454,Z2454⟩,⟨Z3651,Z7380,Z3651,Z3651⟩⟩,⟨⟨Z770,Z5015,Z770,Z770⟩,⟨(R u36 Z1770 36),Z5629,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6536 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3880,(R Z7750 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4032,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z5054,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R u126 Z2806 126),Z6628,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z267,(R Z4590 u107 107),Z267,Z267⟩,⟨(R Z1075 u93 93),(R Z5296 u86 86),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2083,(R Z5849 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3030 57),(R Z6808 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z472,Z4807,Z472,Z472⟩,⟨Z1373,(R Z5396 u127 127),Z1373,Z1373⟩,⟨Z2287,Z6092,Z2287,Z2287⟩,⟨Z3390,Z7138,Z3390,Z3390⟩⟩,⟨⟨Z618,(R (R Z4936 u86 86) u127 127),Z618,Z618⟩,⟨Z1606,(R Z5545 u93 93),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6370,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R Z7502 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4218 u86 86) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,(R (R Z5207 u86 86) u127 127),Z899,Z899⟩,⟨Z1914,Z5772,Z1914,Z1914⟩,⟨(R Z2850 u23 23),Z6718,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u71 Z320 71),Z4686,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R Z5312 u86 86) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5956,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z6847 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z490,Z4834,Z490,Z490⟩,⟨Z1426,(R Z5429 u93 93),Z1426,Z1426⟩,⟨Z2346,Z6172,Z2346,Z2346⟩,⟨Z3472,Z7229,Z3472,Z3472⟩⟩,⟨⟨Z657,Z4959,Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5575 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2599 116),Z6422,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3787,(R Z7591 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R (R Z5231 u86 86) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1969,(R Z5796 u107 107),Z1969,Z1969⟩,⟨(R (R Z2928 u104 104) u128 128),Z6744,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4745,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1232 u86 86),(R Z5333 u93 93),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2202,(R Z5990 u28 28),Z2202,Z2202⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩,⟨⟨(R Z543 u107 107),(R Z4869 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u30 Z1449 30),(R Z5473 u107 107),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2414,Z6240,Z2414,Z2414⟩,⟨Z3547,(R (R Z7297 u28 28) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z720 7),(R Z4976 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,Z5613,Z1755,Z1755⟩,⟨(R u116 Z2646 116),Z6492,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3840,Z7701,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5270 u86 86),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1996 7),Z5818,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),(R Z6779 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4782 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5372 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2249,Z6036,Z2249,Z2249⟩,⟨Z3352,Z7019,Z3352,Z3352⟩⟩,⟨⟨Z574,(R Z4897 u127 127),Z574,Z574⟩,⟨Z1557,(R (R Z5512 u93 93) u107 107),Z1557,Z1557⟩,⟨(R u40 Z2472 40),(R (R Z6310 u28 28) u80 80),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3663,(R Z7416 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R Z779 u8 8),(R Z5020 u127 127),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5638,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2719,(R Z6548 u28 28),Z2719,Z2719⟩,⟨Z3884,(R Z7763 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R Z5194 u86 86) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z5750,Z1893,Z1893⟩,⟨(R Z2821 u86 86),Z6644,(R Z2821 u86 86),(R Z2821 u86 86)⟩⟩,⟨⟨Z288,(R Z4614 u107 107),Z288,Z288⟩,⟨(R u30 Z1081 30),(R Z5300 u86 86),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2097 57),Z5854,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),(R Z6819 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z478,(R Z4812 u127 127),Z478,Z478⟩,⟨Z1385,(R Z5411 u127 127),Z1385,Z1385⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6112 u80 80),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3422,Z7155,Z3422,Z3422⟩⟩,⟨⟨Z625,(R Z4943 u107 107),Z625,Z625⟩,⟨Z1637,(R (R Z5551 u93 93) u107 107),Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6380,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R Z7527 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4240 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,(R Z5216 u86 86),Z910,Z910⟩,⟨Z1922,Z5779,Z1922,Z1922⟩,⟨Z2864,Z6724,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z325 71),Z4709,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,Z5317,Z1197,Z1197⟩,⟨Z2173,Z5964,Z2173,Z2173⟩,⟨(R u126 Z3198 126),Z6852,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z496,Z4852,Z496,Z496⟩,⟨Z1430,(R Z5434 u107 107),Z1430,Z1430⟩,⟨(R u126 Z2384 126),Z6184,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,(R Z7250 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4963,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),(R (R Z5580 u93 93) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6436,Z2613,Z2613⟩,⟨Z3805,Z7597,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4328,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),(R Z5236 u86 86),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1974 u104 104),(R Z5800 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2947 57),Z6750,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4750 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1244 57),(R Z5337 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2209,Z5998,Z2209,Z2209⟩,⟨Z3324,(R (R Z6936 u28 28) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z547,Z4876,Z547,Z547⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5497,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2429,(R Z6256 u28 28),Z2429,Z2429⟩,⟨Z3572,(R Z7353 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),Z4986,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u100 100),(R Z5619 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2665,Z6502,Z2665,Z2665⟩,⟨Z3860,(R Z7738 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4458,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1017 84),(R (R Z5276 u86 86) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2019 71),(R Z5822 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z6785 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,Z4789,Z440,Z440⟩,⟨(R Z1336 u94 94),Z5377,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u36 Z2253 36),Z6048,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3359,Z7061,Z3359,Z3359⟩⟩,⟨⟨Z582,(R Z4921 u86 86),Z582,Z582⟩,⟨(R Z1574 u23 23),(R Z5516 u93 93),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6322 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3690,(R (R Z7445 u28 28) u80 80),Z3690,Z3690⟩⟩,⟨⟨(R Z784 u8 8),(R Z5025 u107 107),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R Z1817 u107 107),(R Z5646 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6568 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z3939 u107 107),Z7775,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4094,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z873,(R (R Z5199 u86 86) u107 107),Z873,Z873⟩,⟨Z1899,(R Z5755 u107 107),Z1899,Z1899⟩,⟨Z2828,Z6690,Z2828,Z2828⟩⟩,⟨⟨(R Z296 u86 86),Z4644,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1158 71),(R Z5304 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z5864,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6831,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z482,(R Z4822 u93 93),Z482,Z482⟩,⟨Z1390,(R Z5421 u93 93),Z1390,Z1390⟩,⟨Z2310,Z6124,Z2310,Z2310⟩,⟨Z3437,(R (R Z7192 u28 28) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z647,Z4948,Z647,Z647⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5558 u93 93) u107 107) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2560,Z6398,Z2560,Z2560⟩,⟨Z3763,Z7539,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4249 u86 86) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z5222 u86 86) u93 93),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u40 Z1928 40),Z5783,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2876 u127 127),(R Z6733 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4724,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1206 u8 8) u23 23),Z5323,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨Z2183,Z5974,Z2183,Z2183⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6859,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z503,Z4861,Z503,Z503⟩,⟨(R u84 Z1434 84),Z5439,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2391 126),(R Z6196 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,(R Z7256 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4968 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u36 Z1715 36),(R (R Z5585 u93 93) u127 127),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2633,Z6452,Z2633,Z2633⟩,⟨Z3824,(R Z7645 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z87,Z4364,Z87,Z87⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5241 u86 86),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5807 u107 107),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2951 121),Z6756,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4774 u86 86),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1265 121),(R Z5343 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2214,Z6006,Z2214,Z2214⟩,⟨Z3328,Z6976,Z3328,Z3328⟩⟩,⟨⟨Z553,Z4883,Z553,Z553⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5502 u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6272,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3613,(R Z7359 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z749 71),Z5002,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u100 100),(R (R Z5624 u107 107) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2697 116),Z6518,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3864,(R Z7744 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4524,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u23 23),(R (R Z5281 u86 86) u107 107),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2024 u104 104),Z5832,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6790 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z453,Z4794,Z453,Z453⟩,⟨(R Z1340 u94 94),(R Z5381 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2258,Z6060,Z2258,Z2258⟩,⟨Z3376,Z7088,Z3376,Z3376⟩⟩,⟨⟨(R Z593 u80 80),(R Z4926 u86 86),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1584,(R (R Z5520 u93 93) u127 127),Z1584,Z1584⟩,⟨(R u57 Z2509 57),(R Z6348 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,(R (R Z7452 u28 28) u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z821 1),(R Z5035 u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5652 u127 127),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2761,Z6580,Z2761,Z2761⟩,⟨Z3967,Z7791,Z3967,Z3967⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31014 ok31014)
