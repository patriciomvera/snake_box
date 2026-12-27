import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s39579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473779) (lf 7305703368091958116372) (lf 57349)) (node (lf 12013887651) (lf 136355548954736) (lf 12013887651) (lf 12013887651)) (node (lf 6912794691) (lf 9150593961442522431532) (lf 6912794691) (lf 6912794691)) (node (lf 13208400242012121219142) (lf 1117010363385938006) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 352267) (lf 810733703893778460) (lf 7231871359099246788634) (lf 352267)) (node (lf 90068884478223274941366282) (lf 7896071240443822080028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 8265123228703135580212) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 6051198663690790535176) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 116558702215196) (lf 7674728331454972461094) (lf 11879456905)) (node (lf 97318390276241) (lf 810740298614734888) (lf 97318390276241) (lf 97318390276241)) (node (lf 972894631594852500) (lf 7527136375461634375738) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244303) (lf 7969786148149640167432) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 112162668904506) (lf 8191327260602071187536) (lf 18143888236565)) (node (lf 1414163272303001642) (lf 8043591158634331406380) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1794261) (lf 9150666030031676768320) (lf 1794261) (lf 1794261)) (node (lf 3293511) (lf 7969714092754625363980) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335429) (lf 3506557) (lf 8191291198819703324692) (lf 1335429)) (node (lf 810742502202319010) (lf 6862963500321660567580) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5436383241) (lf 8264961099116549947444) (lf 5436383241) (lf 5436383241)) (node (lf 131407411962059) (lf 1117012562409209946) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552835717) (lf 1053934681110429736) (lf 7231862355198526914592) (lf 112711552835717)) (node (lf 26941055131661) (lf 954848889621086236) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 1080962874132447284) (lf 6510223439) (lf 6510223439)) (node (lf 8121147495) (lf 8191029983444245594120) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 117659019165736) (lf 1044931881982099498) (lf 14161207443)) (node (lf 3959873587) (lf 8633913988392851816488) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 8855392020763685584954) (lf 135804250415303) (lf 135804250415303)) (node (lf 3440925) (lf 7969903241739952013320) (lf 3440925) (lf 3440925))) (node (node (lf 88521223348365) (lf 12885737536) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094009373) (lf 8855256905078282829868) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1008918473562914892) (lf 6510338079) (lf 6510338079)) (node (lf 3424597) (lf 7969786150348663422988) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 12080701492) (lf 7674593214670058078230) (lf 4630585349)) (node (lf 819747502366670982) (lf 7896017197248293535772) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 129206509461699) (lf 7822284277342989189172) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076833839) (lf 1080992560946430052) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81605370723245044590002182) (lf 100062269456395) (lf 6494001601647080685604) (lf 81605370723245044590002182)) (node (lf 96768634470540) (lf 1008892085283848220) (lf 96768634470540) (lf 96768634470540)) (node (lf 1008921229322190992) (lf 918834386253217846) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775456473) (lf 7969714090555602108424) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 954862087519248530) (lf 123156845821996) (lf 1044949474571059248) (lf 954862087519248530)) (node (lf 4094074901) (lf 8265096200508301541416) (lf 4094074901) (lf 4094074901)) (node (lf 53332287348821) (lf 8043699256020504772672) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195179) (lf 6124985642184786214924) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 14227898452) (lf 10671579287) (lf 10671579287)) (node (lf 4362575905) (lf 864785693300752428) (lf 4362575905) (lf 4362575905)) (node (lf 53332690018337) (lf 8855401042256591503444) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375457) (lf 1044953870201716748) (lf 3375457) (lf 3375457)))) (node (node (node (lf 319495) (lf 14362001419) (lf 1044949472826228758) (lf 319495)) (node (lf 92919941079177) (lf 819740900933943324) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495239061920055308) (lf 9150503893848021368884) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317723713584) (lf 5460866824533992112136) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187857) (lf 123154631278688) (lf 8781532974780047196196) (lf 1187857)) (node (lf 16040452267) (lf 7084324435803647606824) (lf 16040452267) (lf 16040452267)) (node (lf 8043744303020015894674) (lf 8634058111277509328950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3350935) (lf 7305658325498614562824) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551422750854) (lf 128654940913716) (lf 1044953873959813188) (lf 7896026205551422750854)) (node (lf 1107986125593821334) (lf 8855446054063609479208) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354006221012) (lf 981890278594658368) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227961) (lf 7969669056758351577100) (lf 3227961) (lf 3227961))) (node (node (lf 1008894837821505680) (lf 131956025983066) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161633475) (lf 8634031084182186917932) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 1117009263874326612) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359083) (lf 7231844334202947633172) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548869) (lf 3408249) (lf 7453367392674450538516) (lf 548869)) (node (lf 29140078370853) (lf 6862945485923151052828) (lf 29140078370853) (lf 29140078370853)) (node (lf 963883583311200390) (lf 1116987273641754668) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803241) (lf 8855491115348650704982) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1400971) (lf 1053928081825431563) (lf 7969786158045244817434) (lf 1400971)) (node (lf 102815948431523) (lf 864776897207730204) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 8855419039062914973748) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 7674512142180183867400) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 10469802012) (lf 7969885243834116915238) (lf 14027202705)) (node (lf 132503030833297) (lf 7527091329569755938856) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 864793389882146874) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 7674728314962298044424) (lf 3195157) (lf 3195157))) (node (node (lf 33537051025421) (lf 123157785346106) (lf 1071984268622544976) (lf 33537051025421)) (node (lf 12550824091) (lf 8633886968994110799916) (lf 12550824091) (lf 12550824091)) (node (lf 1843405) (lf 8634031101774372962380) (lf 1843405) (lf 1843405)) (node (lf 3457353) (lf 8191093036038052151308) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597575) (lf 3408255) (lf 1044953870738587668) (lf 1597575)) (node (lf 810742502202318980) (lf 8043555121041219354652) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1477229060987322376) (lf 9150404814656219037748) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 130857656139978) (lf 1053965465221365856) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7527046280383705464964) (lf 1080958477897957420) (lf 1044926383752790048) (lf 7527046280383705464964)) (node (lf 33538393350181) (lf 9150539909450900865052) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192781) (lf 9150666023434607001652) (lf 62128917192781) (lf 62128917192781)) (node (lf 974935) (lf 6125012661583527231496) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 11275124776) (lf 7674737340853250474026) (lf 1220629)) (node (lf 12148170899) (lf 864783494143279144) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 9150566947541339553850) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244321) (lf 1044949471886704648) (lf 3244321) (lf 3244321))) (node (node (lf 720662262378037388) (lf 116561923440716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953510063) (lf 7822257251347178405932) (lf 12953510063) (lf 12953510063)) (node (lf 123710025162959) (lf 1053954470105088076) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359063) (lf 7674728317161321299980) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 12214255627) (lf 7305793441184017317910) (lf 10000343173)) (node (lf 26940786663461) (lf 810733701679185948) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 864790091213045812) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110620845065368920025317422) (lf 1117024657037197414) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433745) (lf 1080966174479351866) (lf 1044926384021225508) (lf 1433745)) (node (lf 3288719403) (lf 85768752889884) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 7896161326730020814902) (lf 1728595) (lf 1728595)) (node (lf 16712007896) (lf 6493992579054663139336) (lf 16712007896) (lf 16712007896))) (node (node (lf 1237015) (lf 131952938975276) (lf 8781650074967428808752) (lf 1237015)) (node (lf 99517816152213) (lf 9150539916047970631720) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 9150503900445091135552) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522861) (lf 7305577262904345001996) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (node (lf 12953452704) (lf 7822338316140471222316) (lf 12953452704) (lf 12953452704)) (node (lf 1585320401457315872) (lf 9150566961834990714964) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490145) (lf 7969669061156398088212) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 15033491552) (lf 8781623039076013375510) (lf 1368199)) (node (lf 97318121808009) (lf 7084387479601361141788) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980293) (lf 954862083760619572) (lf 13758980293) (lf 13758980293)) (node (lf 132507191877809) (lf 6051162634893771505672) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957261) (lf 128652189450342) (lf 8191264186018032074788) (lf 5435957261)) (node (lf 1450033) (lf 8264916056523206393896) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 1008906378935009334) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3383707) (lf 8191102041038283653128) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 105565330604086) (lf 1044946177512521798) (lf 85231410240267290920763402)) (node (lf 4362526761) (lf 1080956277062664232) (lf 4362526761) (lf 4362526761)) (node (lf 52232909840411) (lf 1008911876493148224) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391803) (lf 7231817308207136849932) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453062800) (lf 128657893703776) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5704884293) (lf 963864885103083564) (lf 5704884293) (lf 5704884293)) (node (lf 6778806339) (lf 981902373356781654) (lf 6778806339) (lf 6778806339)) (node (lf 3506539) (lf 8191075026037589147668) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548875) (lf 3506553) (lf 1044942875622146068) (lf 548875)) (node (lf 55528894275589) (lf 8043537106642709839900) (lf 55528894275589) (lf 55528894275589)) (node (lf 963883583311200390) (lf 8855491092258906521644) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549880488) (lf 8634085152666482901082) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 80999653353768227677749252) (lf 810740301231980584) (lf 7969930273233320935450) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 7822338307344378200092) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 8634085131775761973300) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 5903633718300100444168) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 136349911810076) (lf 8191291208715307974694) (lf 1812111379)) (node (lf 132504104607889) (lf 819747497869492264) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151126) (lf 7822338323837052616762) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 8781532959386884407304) (lf 3227927) (lf 3227927))) (node (node (lf 33537050976269) (lf 131953878499386) (lf 1071984269562069086) (lf 33537050976269)) (node (lf 4094124085) (lf 7084369473998944649260) (lf 4094124085) (lf 4094124085)) (node (lf 1679517) (lf 8634040108973627719756) (lf 1679517) (lf 1679517)) (node (lf 3244363) (lf 7674593209172499939340) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335443) (lf 1105931) (lf 6272586621870053474326) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 8633850931400998748188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 8043618184630142189620) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071985919098699946) (lf 1080987063388258400) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385041) (lf 864790088797028363) (lf 1044942876427452448) (lf 385041)) (node (lf 11068316684945203691532) (lf 8634040082585348653084) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 123709085573325) (lf 7527136373262611120182) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 7674539163777948139528) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645083369476) (lf 98967589650476) (lf 1071984266072408106) (lf 10182981059645083369476)) (node (lf 12550824099) (lf 7896125290236420390952) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 9150593969139103825978) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162407) (lf 8781623031379431981064) (lf 3162407) (lf 3162407))) (node (node (lf 6375612447) (lf 13691027532) (lf 6375612447) (lf 6375612447)) (node (lf 864793395251757214) (lf 8633913990591875072044) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1008928926708973774) (lf 8855491109851092566092) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3359067) (lf 7674737324360576057356) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 12885426187) (lf 1044942875756363798) (lf 11074117765)) (node (lf 26940786663433) (lf 6863008536317934354460) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 9150449850652492824628) (lf 1679437) (lf 1679437)) (node (lf 131957436268718) (lf 720652914045222924) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1695883) (lf 963886877550231636) (lf 1044928583044513828) (lf 1695883)) (node (lf 7449468971) (lf 1053928081826037788) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 8634031089679745056822) (lf 14430150867) (lf 14430150867)) (node (lf 25636552814) (lf 7674584199774221926408) (lf 25636552814) (lf 25636552814))) (node (node (lf 10256777044239291965446) (lf 105565196386356) (lf 1044943978355015748) (lf 10256777044239291965446)) (node (lf 12148048020) (lf 963862686079828008) (lf 12148048020) (lf 12148048020)) (node (lf 8120901717) (lf 954868680830386240) (lf 8120901717) (lf 8120901717)) (node (lf 3309873) (lf 8191020978444014092300) (lf 3309873) (lf 3309873))) (node (node (lf 10625612834976808796176) (lf 14362132566) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 918828888829296684) (lf 5033746499) (lf 5033746499)) (node (lf 15101321377) (lf 8855446078252865290324) (lf 15101321377) (lf 15101321377)) (node (lf 3424613) (lf 6272586620770541846548) (lf 3424613) (lf 3424613)))) (node (node (node (lf 756683911430455428) (lf 1138788) (lf 6272613645666841002010) (lf 756683911430455428)) (node (lf 792726454291169416) (lf 8264979100320919928860) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027432077) (lf 9150539922645040398388) (lf 14027432077) (lf 14027432077)) (node (lf 132507124760752) (lf 7231754255613330292744) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288604689) (lf 1117024658043895920) (lf 8781650068370359042084) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 6715425583125804515368) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308436063486509076) (lf 100062404050998) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293449) (lf 7231889363602151653384) (lf 3293449) (lf 3293449))) (node (node (lf 120409073885339) (lf 119858981978166) (lf 8191327255104513048646) (lf 120409073885339)) (node (lf 8120705077) (lf 9150638995239772962856) (lf 8120705077) (lf 8120705077)) (node (lf 1558295504352788506) (lf 105559962189888) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 7969687071156861091852) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 15704342628) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 981879283612598316) (lf 117111747289283) (lf 117111747289283)) (node (lf 128658095751330) (lf 1008923970986836054) (lf 128658095751330) (lf 128658095751330)) (node (lf 3408241) (lf 7305649324896429572116) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 8191246162823429537812) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 8855193845887406506012) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352519) (lf 7527091336166825705524) (lf 5973352519) (lf 5973352519)) (node (lf 1630363545429098570) (lf 1053962166686482522) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95117487743109) (lf 963862688294420520) (lf 8781623041275036631066) (lf 95117487743109)) (node (lf 8633913991695749628042) (lf 8633995046589074866204) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 1053941275965554740) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 7305586267904576503816) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 102265856147496) (lf 8781623047872106397734) (lf 12013707411)) (node (lf 8855301943827497287824) (lf 8043618178033072422952) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 119311441748167) (lf 9150503897146556252218) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244315) (lf 8191246156226359771144) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 117660629778496) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362575917) (lf 8264961094718503436332) (lf 4362575917) (lf 4362575917)) (node (lf 6510338139) (lf 981896875798642764) (lf 6510338139) (lf 6510338139)) (node (lf 3490125) (lf 7674611223571009454092) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 11275395112) (lf 8191093041535610290198) (lf 1089541)) (node (lf 100616656707747) (lf 6862999529118679597084) (lf 100616656707747) (lf 100616656707747)) (node (lf 99740291233317385788735498) (lf 8633913994989921583156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 9150666047623862812768) (lf 7584211047) (lf 7584211047))) (node (node (lf 385031) (lf 1080962875944468532) (lf 8191327234213792120864) (lf 385031)) (node (lf 95119232770189) (lf 8634058096983858167836) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 8633941017687197483062) (lf 123709085556881) (lf 123709085556881)) (node (lf 136356019486902) (lf 6125039683181291503624) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 117110136348821) (lf 112161729380396) (lf 7674737344151785357360) (lf 117110136348821)) (node (lf 3557187621) (lf 8633995053186144632872) (lf 3557187621) (lf 3557187621)) (node (lf 9076770979996205891734) (lf 1116994970223149114) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3309863) (lf 5534689831825006821388) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 136353133035596) (lf 10805829787) (lf 10805829787)) (node (lf 105565331505310) (lf 7822284272944942678060) (lf 105565331505310) (lf 105565331505310)) (node (lf 1008928926440472734) (lf 8265105231896812109908) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490139) (lf 8781559983183671934988) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 14228185172) (lf 8191246163922941165590) (lf 13221798021)) (node (lf 2751766537) (lf 7896026204447548293148) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 918833286741590068) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344681134) (lf 127554087198752) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1433759) (lf 1117009264881107028) (lf 7305793448880598712356) (lf 1433759)) (node (lf 1450159) (lf 9150666010240467468316) (lf 1450159) (lf 1450159)) (node (lf 14430134467) (lf 963870382661222454) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 8781388844198808289288) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 119858847760436) (lf 8191291225207982391364) (lf 819742003734659206)) (node (lf 12282388631) (lf 8634058103580927934504) (lf 12282388631) (lf 12282388631)) (node (lf 136904298930391) (lf 8265105220901695832128) (lf 136904298930391) (lf 136904298930391)) (node (lf 3506485) (lf 7231799293808627335180) (lf 3506485) (lf 3506485))) (node (node (lf 106113677893777) (lf 123159932829786) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 8043735273822407524396) (lf 15235326147) (lf 15235326147)) (node (lf 15101272273) (lf 1080980466318475348) (lf 15101272273) (lf 15101272273)) (node (lf 3359079) (lf 8191048004439824875540) (lf 3359079) (lf 3359079)))) (node (node (node (lf 92368641532038) (lf 16107233392) (lf 8191075029336124031002) (lf 92368641532038)) (node (lf 1044931881915941000) (lf 8855274910680699322396) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436465223) (lf 963869283149594676) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 7969624018563054534664) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 100066027552796) (lf 8191147093527231856678) (lf 10805715085)) (node (lf 132503030849709) (lf 7822230227550390878248) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564368581) (lf 1053942375477198902) (lf 14564368581) (lf 14564368581)) (node (lf 3260685) (lf 8781415865796572561416) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539944263818) (lf 128655075131446) (lf 8781650087062056714310) (lf 8043618172539944263818)) (node (lf 11511308769138041061416) (lf 7084360466799689891884) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 122610245066955) (lf 1080969471202213952) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162439) (lf 6272613637970259607564) (lf 3162439) (lf 3162439))) (node (node (lf 15235063971) (lf 16107044966) (lf 15235063971) (lf 15235063971)) (node (lf 116561454579844) (lf 1008900881242652716) (lf 116561454579844) (lf 116561454579844)) (node (lf 13134604253569890156580) (lf 9150593984532266614870) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506545) (lf 7231871355800711905300) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 90117) (lf 3506547) (lf 7674638249566820237332) (lf 90117)) (node (lf 15235113123) (lf 6346436651858344083484) (lf 15235113123) (lf 15235113123)) (node (lf 6912925767) (lf 94564845912108) (lf 6912925767) (lf 6912925767)) (node (lf 13208400242012121219110) (lf 1053959967663243350) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 614411) (lf 810733704162213916) (lf 7453232287984164061210) (lf 614411)) (node (lf 90068884532267570048622602) (lf 8043645193033766928412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 981883681524891700) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 6493920521460625080328) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 117658213859356) (lf 7969876236634862157862) (lf 14026940553)) (node (lf 132503030833321) (lf 810740298748952616) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 7822284280641524072506) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 1044931879700398088) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 116560715481146) (lf 1044953874765119568) (lf 18143888236557)) (node (lf 1414163272303001626) (lf 8264952087519248678956) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1794253) (lf 8265096220299510841420) (lf 1794253) (lf 1794253)) (node (lf 3342663) (lf 7231862344203410636812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597573) (lf 3539325) (lf 1044949472692011028) (lf 1597573)) (node (lf 774711505958748292) (lf 7084324429206577840156) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973254153) (lf 819754094939258932) (lf 5973254153) (lf 5973254153)) (node (lf 131407411962027) (lf 8855491117547673960538) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552966797) (lf 810742500255236140) (lf 8191093047033168429088) (lf 112711552966797)) (node (lf 33538124898341) (lf 954848889755303964) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192783) (lf 1116991671688282164) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 1044917586049024008) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 119858042454056) (lf 7674728333653995716650) (lf 12013756563)) (node (lf 12282405043) (lf 7527136365566029725736) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 9150539925943575281722) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522845) (lf 1044946173351772168) (lf 3522845) (lf 3522845))) (node (node (lf 10805813397) (lf 128655746220096) (lf 10805813397) (lf 10805813397)) (node (lf 12953542839) (lf 9150404810258172526636) (lf 12953542839) (lf 12953542839)) (node (lf 6376087639) (lf 8634085144969901506636) (lf 6376087639) (lf 6376087639)) (node (lf 3473749) (lf 1044931879968833548) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409392645) (lf 12080021515) (lf 8781397859094644441110) (lf 1409392645)) (node (lf 819750800968704134) (lf 8043591149838238384156) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 129207314800843) (lf 7896071253637961613364) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960495) (lf 1117021358502264932) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187979) (lf 100064618659894) (lf 7231871364596804927524) (lf 1187979)) (node (lf 95119165653132) (lf 8634085118581622439964) (lf 95119165653132) (lf 95119165653132)) (node (lf 1080978823360118928) (lf 918834386387435574) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712122600) (lf 1044923083607244808) (lf 16712122600) (lf 16712122600))) (node (node (lf 954862087049461892) (lf 11543543852) (lf 8191327243009885143088) (lf 954862087049461892)) (node (lf 3557072917) (lf 954855486690852904) (lf 3557072917) (lf 3557072917)) (node (lf 5973401685) (lf 8265060184905422045248) (lf 5973401685) (lf 5973401685)) (node (lf 3244331) (lf 6272559594774731063308) (lf 3244331) (lf 3244331))) (node (node (lf 1302683) (lf 14227914836) (lf 1302683) (lf 1302683)) (node (lf 4362477601) (lf 8633941012189639344172) (lf 4362477601) (lf 4362477601)) (node (lf 53332689952801) (lf 9150548947436481200212) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408225) (lf 8781623033578455236620) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 14630838362) (lf 8781587010278994346006) (lf 581639)) (node (lf 128104447402149) (lf 8633895967397272535068) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 7896161325630509187124) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317723467824) (lf 5534653800828964536328) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1140957193) (lf 9060532324) (lf 7674737337554715590692) (lf 1140957193)) (node (lf 1433767) (lf 7822194198753371848744) (lf 1433767) (lf 1433767)) (node (lf 1744981) (lf 8855419040162426601526) (lf 1744981) (lf 1744981)) (node (lf 3416479) (lf 7453232278088559411208) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 131953475846196) (lf 8781623064364780814404) (lf 1269787)) (node (lf 4362526773) (lf 9150593959243499175976) (lf 4362526773) (lf 4362526773)) (node (lf 136354476007638) (lf 8634058116775067467840) (lf 136354476007638) (lf 136354476007638)) (node (lf 3277113) (lf 6051225687487578062860) (lf 3277113) (lf 3277113))) (node (node (lf 1008911880453079196) (lf 136354072559706) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235375299) (lf 8855392013067104190508) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 8855491114249139077204) (lf 1859683) (lf 1859683)) (node (lf 3391851) (lf 7305631310497920057364) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548871) (lf 3424633) (lf 7674728321559367811092) (lf 548871)) (node (lf 55528357437477) (lf 7084306414808068325404) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263053914246) (lf 1053936877919060012) (lf 113263053914246) (lf 113263053914246)) (node (lf 16644964585) (lf 9150639020528540401750) (lf 16644964585) (lf 16644964585))) (node (node (lf 1663115) (lf 1080949681804935196) (lf 1044942876024799258) (lf 1663115)) (node (lf 129204227498147) (lf 8633941003393546321948) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 9150566944242804670516) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 8191020976244990836744) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252833928) (lf 10469818396) (lf 8191246172719034187814) (lf 7674638256168252833928)) (node (lf 106114751733905) (lf 7896026211044618059816) (lf 106114751733905) (lf 106114751733905)) (node (lf 47834326425623) (lf 8633941019886220738618) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227925) (lf 7969876220142187741192) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 12483067962) (lf 1044957173836922968) (lf 18143888187405)) (node (lf 12550758555) (lf 8855247897879028072492) (lf 12550758555) (lf 12550758555)) (node (lf 1843357) (lf 8855392030659290234956) (lf 1843357) (lf 1843357)) (node (lf 3490121) (lf 1044925282898968588) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1204363) (lf 3441023) (lf 8781623037976501747732) (lf 1204363)) (node (lf 1368103) (lf 8264916049926136627228) (lf 1368103) (lf 1368103)) (node (lf 1477229061658427400) (lf 7084387492795500675124) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 130857656139946) (lf 1080987063388242016) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7527046286980976582794) (lf 819754091852234763) (lf 7674728328156437577760) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 8043744272225569259548) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096337) (lf 7084387493895012302902) (lf 7584096337) (lf 7584096337)) (node (lf 974903) (lf 6272586614173472079880) (lf 974903) (lf 974903))) (node (node (lf 46732801187861) (lf 128654135607336) (lf 1044943976610185258) (lf 46732801187861)) (node (lf 12550856883) (lf 864783494277496872) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068487) (lf 1008908577824047162) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277089) (lf 8781587002582412951560) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 117661435084876) (lf 1302559) (lf 1302559)) (node (lf 12953510047) (lf 8264979109117012951084) (lf 12953510047) (lf 12953510047)) (node (lf 123710025162911) (lf 1080976068271964236) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408215) (lf 7969876222341210996748) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074084997) (lf 12482723847) (lf 7453367393773962166294) (lf 11074084997)) (node (lf 2751782949) (lf 8633886960198017777692) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478226456714) (lf 864790091347263540) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090831) (lf 9150666053121420951658) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695889) (lf 954875280248963148) (lf 7231889378995314442276) (lf 1695889)) (node (lf 3288719399) (lf 1053928081826021404) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 8265096208204882935862) (lf 5839167571) (lf 5839167571)) (node (lf 25502318652) (lf 7231862342004387381256) (lf 25502318652) (lf 25502318652))) (node (node (lf 10256632915856606773254) (lf 136350985551916) (lf 7674737355146901635140) (lf 10256632915856606773254)) (node (lf 12148162724) (lf 8043744278822639026216) (lf 12148162724) (lf 12148162724)) (node (lf 8120901719) (lf 7896161332227578953792) (lf 8120901719) (lf 8120901719)) (node (lf 3178801) (lf 7453151215494289850380) (lf 3178801) (lf 3178801))) (node (node (lf 1826975) (lf 119861129461846) (lf 1826975) (lf 1826975)) (node (lf 1597507) (lf 7896125292435443646508) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 1008922871475208276) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3514795) (lf 8191029990041315360788) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 15033171979) (lf 8781650060673777647638) (lf 1630343)) (node (lf 128104984289445) (lf 7527109337371195686940) (lf 128104984289445) (lf 128104984289445)) (node (lf 13758980237) (lf 954862083894837300) (lf 13758980237) (lf 13758980237)) (node (lf 132506789224625) (lf 6124949611188743929864) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731785) (lf 131950724382822) (lf 7969930278730879074340) (lf 2214731785)) (node (lf 35737416605737) (lf 774711501595705384) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308436063486623764) (lf 8634085132875273601078) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 1044926382142177288) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 112162400469046) (lf 7969930297422576746566) (lf 85232590831888008332066826)) (node (lf 8120705079) (lf 1116985074618499112) (lf 8120705079) (lf 8120705079)) (node (lf 1558297154224275530) (lf 8634085138372831739968) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473723) (lf 7305604284502109274124) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 131956428636256) (lf 1335331) (lf 1335331)) (node (lf 6778626117) (lf 8634040091381441675308) (lf 6778626117) (lf 6778626117)) (node (lf 7181492323) (lf 8634058128869695373398) (lf 7181492323) (lf 7181492323)) (node (lf 3285391) (lf 8781370836397368541204) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 8781532965983954173972) (lf 286739)) (node (lf 95119098552483) (lf 8264898035527627112476) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436399685) (lf 9150638997438796218412) (lf 5436399685) (lf 5436399685)) (node (lf 136355549880488) (lf 8855446081551400173658) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 81000833945388945089052676) (lf 819747500218302504) (lf 1044949473094664218) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 8043699236229295472668) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 8855446060660679245876) (lf 13893198023) (lf 13893198023)) (node (lf 135255098540210) (lf 6124994647185017716744) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1812127763) (lf 94569274638376) (lf 1044949473899970598) (lf 1812127763)) (node (lf 7084346957107568115856) (lf 8633895973994342301736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 103367511405016791359471638) (lf 8265060181606887161914) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277079) (lf 7453376393276635529224) (lf 3277079) (lf 3277079))) (node (node (lf 10478020867438799962132) (lf 136351925076026) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094124077) (lf 7822239236948668891180) (lf 4094124077) (lf 4094124077)) (node (lf 1008926177527169180) (lf 9150548943038434689100) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3342667) (lf 1044926382410612748) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 10470088732) (lf 6125039690877872898070) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 8855211860285916020764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 8264979113515059462196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1117015860944093280) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 98962757812235) (lf 8781532972581023940640) (lf 647185)) (node (lf 11068316686594672459788) (lf 8265123215508996046876) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 132505178595533) (lf 8043645207327418089526) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130775) (lf 7969687068957837836296) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626131) (lf 100067101294636) (lf 7305793455477668479024) (lf 99516339626131)) (node (lf 12550824083) (lf 8043699242826365239336) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 102261427306554) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211559) (lf 1044957168468213768) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 13691043916) (lf 2080595991) (lf 2080595991)) (node (lf 105565600006318) (lf 8855274919476792344620) (lf 105565600006318) (lf 105565600006318)) (node (lf 8265145767599913156766) (lf 9150639015030982262860) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391835) (lf 1044943974596919308) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 12886040640) (lf 8781532967083465801750) (lf 13221601413)) (node (lf 2751782921) (lf 7084369465202851627036) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921925) (lf 7822338320538517733428) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913600174) (lf 792710508083281932) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1302663) (lf 116557293060180) (lf 7231916400593078714404) (lf 1302663)) (node (lf 7449468967) (lf 1116978477548748828) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 8855392018564662329398) (lf 14295916739) (lf 14295916739)) (node (lf 25636552798) (lf 7969732104954111623176) (lf 25636552798) (lf 25636552798))) (node (node (lf 84023517546408279781031942) (lf 112162266251316) (lf 8781541999571487998020) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 9150548923247225389096) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 954868680964603968) (lf 8120967257) (lf 8120967257)) (node (lf 3375413) (lf 1044916486805815308) (lf 3375413) (lf 3375413))) (node (node (lf 10625756967207516225552) (lf 128657222615126) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13356277955) (lf 8633995055385167888428) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 9150593983432754987092) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457381) (lf 7231817312605183361044) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79174032212100) (lf 1106022) (lf 7231844337501482516506) (lf 79174032212100)) (node (lf 1044931881915957412) (lf 837755299309240348) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 936861435992506508) (lf 8043744285419708792884) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1085498367650955440) (lf 7305541231908302716936) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436088337) (lf 92369446043676) (lf 1044928583178731558) (lf 5436088337)) (node (lf 91882494649641645491159056) (lf 6862999535715749363752) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14564368595) (lf 1053942375477182518) (lf 14564368595) (lf 14564368595)) (node (lf 3178765) (lf 7305676339897124077576) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 123157516910646) (lf 1044953874094030918) (lf 120409073868947)) (node (lf 8120606761) (lf 9150666016837537234984) (lf 8120606761) (lf 8120606761)) (node (lf 14967070875) (lf 1053947873035321408) (lf 14967070875) (lf 14967070875)) (node (lf 3408193) (lf 8191048000041778364428) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 16107044964) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366530) (lf 8634058105779951190060) (lf 116561924366530) (lf 116561924366530)) (node (lf 55531981545509) (lf 1008923971121053782) (lf 55531981545509) (lf 55531981545509)) (node (lf 3441009) (lf 7674584206371291693076) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1044943975133790228) (lf 1106053)) (node (lf 95119098552453) (lf 9150341751067296202780) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436399625) (lf 7822239241346715402292) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545429098538) (lf 1080983764853358682) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293082253) (lf 92368305684520) (lf 1044957169676173338) (lf 95118293082253)) (node (lf 1417261) (lf 9150503880653881835548) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1080962874132430900) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 7453160220494521352200) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 105564391079976) (lf 1044957170481479718) (lf 14161191059)) (node (lf 1466419) (lf 8264979106917989695528) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 8265096210403906191418) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277083) (lf 1044943974328483848) (lf 3277083) (lf 3277083))) (node (node (lf 10805813403) (lf 119859653066816) (lf 10805813403) (lf 10805813403)) (node (lf 4362575901) (lf 819749696892747820) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034719) (lf 8634058123372137234508) (lf 53332690034719) (lf 53332690034719)) (node (lf 3342673) (lf 7969759128750899150860) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 11275427880) (lf 1044925283570057238) (lf 872488965)) (node (lf 100617059377319) (lf 7084360458003596869660) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813212455107) (lf 8855274923874838855732) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584211023) (lf 128649974825060) (lf 7584211023) (lf 7584211023))) (node (node (lf 385055) (lf 1116991671687872523) (lf 1044953871543894048) (lf 385055)) (node (lf 97318390243469) (lf 8855419025868775440412) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 8855301946572114755638) (lf 132505178579089) (lf 132505178579089)) (node (lf 2039929) (lf 7231844327605877866504) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283269) (lf 116559775957036) (lf 7969885249331675054128) (lf 117110136283269)) (node (lf 3557187605) (lf 8855355982071061905448) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061472918) (lf 1053944574500454458) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326247) (lf 5682263784414951669772) (lf 3326247) (lf 3326247))) (node (node (lf 10805829783) (lf 117661971955796) (lf 10805829783) (lf 10805829783)) (node (lf 102266796621982) (lf 8043645201829859950636) (lf 102266796621982) (lf 102266796621982)) (node (lf 1004422578034032798) (lf 963886875201421396) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3539291) (lf 1044949472155140108) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7231862348606289805445) (lf 14227767307) (lf 7674755344256643710998) (lf 7231862348606289805445)) (node (lf 3288670217) (lf 8043600157037493141532) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920104516) (lf 918833286875807796) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974385) (lf 792723702222815268) (lf 1974385) (lf 1974385))) (node (node (lf 1695903) (lf 1117009263874179083) (lf 7674728330355460833316) (lf 1695903)) (node (lf 16040468655) (lf 6641602578033813061672) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 8855401025763917086774) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 6272640657369000624136) (lf 3227907) (lf 3227907))) (node (node (lf 963857191810515078) (lf 123157382692916) (lf 1044949475913236548) (lf 963857191810515078)) (node (lf 12282290327) (lf 1008898682219397160) (lf 12282290327) (lf 12282290327)) (node (lf 136904298930389) (lf 963875880219361344) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522869) (lf 7305586270103599759372) (lf 3522869) (lf 3522869))) (node (node (lf 123708011454621) (lf 14630551642) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624729795) (lf 8265096202707324796972) (lf 13624729795) (lf 13624729795)) (node (lf 15101272225) (lf 1117009263874310228) (lf 15101272225) (lf 15101272225)) (node (lf 3408231) (lf 6051252713483388846100) (lf 3408231) (lf 3408231)))) (node (node (node (lf 92368641532036) (lf 16644104312) (lf 1044923084815204378) (lf 92368641532036)) (node (lf 1400875) (lf 9150422815860589019164) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 8634040095779488186420) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 1044912088490803208) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 102265050841116) (lf 1044931881713664038) (lf 11879456909)) (node (lf 106114751783081) (lf 7896017203845363302440) (lf 106114751783081) (lf 106114751783081)) (node (lf 14564368533) (lf 1080963973644075062) (lf 14564368533) (lf 14564368533)) (node (lf 3293453) (lf 7231916385199915925512) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 131953610063926) (lf 1071984267951456326) (lf 8043618171440365453450)) (node (lf 1405189058732671016) (lf 7527082324569524437036) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 122610245001371) (lf 1116998268758048832) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211591) (lf 7231844329804901122060) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 16643981414) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 1008900881376870444) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603345245796859940) (lf 117654590095446) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3359091) (lf 7305658332095684329492) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 7969786154746709934100) (lf 155653)) (node (lf 8338730055520019054755) (lf 6641584557038233780252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 1053936877919043628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400238163494748198) (lf 1080981565830119510) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1155211) (lf 837755296490422283) (lf 7674593216869081333786) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 8265006121918684200988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 981883681659109428) (lf 6375989319) (lf 6375989319)) (node (lf 13651122103079349665842) (lf 7231790284410349322248) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879587985) (lf 119857237147676) (lf 1044942876830105638) (lf 11879587985)) (node (lf 106114751766673) (lf 8633886966795087544360) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 8265006138411358617658) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293455) (lf 7305793433487435923464) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 117660227125306) (lf 1044957173300052048) (lf 15944730714125)) (node (lf 11584825526706189451290) (lf 810742497637990444) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1794205) (lf 954875277900152908) (lf 1794205) (lf 1794205)) (node (lf 3408201) (lf 7305649320498383061004) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1204359) (lf 3359103) (lf 8781587009179482718228) (lf 1204359)) (node (lf 810740302977712260) (lf 7527046286976412385308) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973352457) (lf 819754095073476660) (lf 5973352457) (lf 5973352457)) (node (lf 131407411765419) (lf 9150639022727563657306) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6346382602072256233604) (lf 837764098019508268) (lf 7231871362397781671968) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 8634031075386093895708) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 8855491096656953032756) (lf 6510223437) (lf 6510223437)) (node (lf 8121147447) (lf 8781325793804024987656) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 123156577386536) (lf 7969876238833885413418) (lf 14161240211)) (node (lf 12550840499) (lf 7822284270745919422504) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 963872581684478010) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178785) (lf 7969930263337716285448) (lf 3178785) (lf 3178785))) (node (node (lf 10805813389) (lf 131954281152576) (lf 10805813389) (lf 10805813389)) (node (lf 12953542831) (lf 7084387488397454164012) (lf 12953542831) (lf 12953542831)) (node (lf 6376054815) (lf 9150593979034708475980) (lf 6376054815) (lf 6376054815)) (node (lf 3490133) (lf 7305793435686459179020) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 12080734260) (lf 7969786155846221561878) (lf 4630618117)) (node (lf 819750800901554310) (lf 8264952078723155656732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768067) (lf 8043645206227906461748) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449927759) (lf 1117024657037197412) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187975) (lf 100064887095350) (lf 7674593222366639472676) (lf 1187975)) (node (lf 96768634421388) (lf 8855446047466539712540) (lf 96768634421388) (lf 96768634421388)) (node (lf 1080987069898670224) (lf 8633995060882726027318) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712122584) (lf 6125057697579801018376) (lf 16712122584) (lf 16712122584))) (node (node (lf 7822230220957683957892) (lf 11543560236) (lf 1044953872617635888) (lf 7822230220957683957892)) (node (lf 33538661720085) (lf 954855486825070632) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882133) (lf 918839883811356736) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309867) (lf 6493920523659648335884) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 128657088397396) (lf 14966579355) (lf 14966579355)) (node (lf 1441187618913386528) (lf 8855301941074556616748) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332287299617) (lf 8634058127770183745620) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440993) (lf 1044957168736649228) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122439) (lf 14630469643) (lf 8191327228716233981974) (lf 1122439)) (node (lf 128104984289447) (lf 8855256896282189807644) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027432139) (lf 8043735278220454035508) (lf 14027432139) (lf 14027432139)) (node (lf 132507192074449) (lf 5682227753418909384712) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214731789) (lf 131948912345099) (lf 7969885242734605287460) (lf 2214731789)) (node (lf 16040452263) (lf 7895981175048344272936) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 9150566945342316298294) (lf 46734814781461) (lf 46734814781461)) (node (lf 3482023) (lf 7674593206973476683784) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 136351522422836) (lf 8781650085962545086532) (lf 50031738724379)) (node (lf 3691421737) (lf 92365822656552) (lf 3691421737) (lf 3691421737)) (node (lf 136354476007636) (lf 9150566950839874437184) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309881) (lf 6125012663782550487052) (lf 3309881) (lf 3309881))) (node (node (lf 8265006124671624773776) (lf 15033204832) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8338874188302428700867) (lf 9150539918246993887276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 9150639019429028773972) (lf 6913040483) (lf 6913040483)) (node (lf 3441003) (lf 7674566191972782178324) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 7969876226739257507860) (lf 155659)) (node (lf 55528894308389) (lf 7527028272577902870556) (lf 55528894308389) (lf 55528894308389)) (node (lf 117661100425350) (lf 1080958476085936172) (lf 117661100425350) (lf 117661100425350)) (node (lf 16108036264) (lf 1008926170010091610) (lf 16108036264) (lf 16108036264))) (node (node (lf 1155085) (lf 1116978477548142603) (lf 7969885237237047148570) (lf 1155085)) (node (lf 129205167038635) (lf 8855301932278463594524) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 1008905279289163828) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 1044916486537379848) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 128653330300956) (lf 1044946175365038118) (lf 1204243)) (node (lf 132504104607913) (lf 8043600163634562908200) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232641372183) (lf 8855301948771138011194) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 8191237149027105013768) (lf 3162391) (lf 3162391))) (node (node (lf 33537319477269) (lf 12483084346) (lf 8781650096957661364312) (lf 33537319477269)) (node (lf 102816283967642) (lf 9150395803058917769260) (lf 102816283967642) (lf 102816283967642)) (node (lf 1745101) (lf 9150539935839179931724) (lf 1745101) (lf 1745101)) (node (lf 3162443) (lf 7231871351402665394188) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335435) (lf 3473791) (lf 8781650059574266019860) (lf 1335435)) (node (lf 56628540153895) (lf 774704904525938716) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477229061658411016) (lf 7527109350565335220276) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 130857655943338) (lf 1117015860944076896) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7527046286980775231620) (lf 837768496066019380) (lf 7969876233336327274528) (lf 7527046286980775231620)) (node (lf 33538124849165) (lf 8265105201110486532124) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510223377) (lf 837769593094619190) (lf 6510223377) (lf 6510223377)) (node (lf 7986798679) (lf 7305604282303086018568) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122309) (lf 131952670539816) (lf 8781541985277836836906) (lf 46732801122309)) (node (lf 12282388643) (lf 9150449844055423057960) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 8634085135074296856634) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293473) (lf 8191327221019652587528) (lf 3293473) (lf 3293473))) (node (node (lf 2214846491) (lf 119860458373196) (lf 2214846491) (lf 2214846491)) (node (lf 12550856879) (lf 837764095402262572) (lf 12550856879) (lf 12550856879)) (node (lf 122610245099727) (lf 1117004865827799116) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424599) (lf 1044942875085275148) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 12482723851) (lf 7674728322658879438870) (lf 13221568645)) (node (lf 22542605918217) (lf 8855247889082935050268) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 8633941016587685855284) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090799) (lf 127552476585992) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302667) (lf 112159246549068) (lf 7969759141945038684196) (lf 1302667)) (node (lf 7449485359) (lf 1080949679992897564) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 954863183272247350) (lf 6107603027) (lf 6107603027)) (node (lf 7986864223) (lf 7305649318299359805448) (lf 7986864223) (lf 7986864223))) (node (node (lf 10256777031044682629126) (lf 100067638165556) (lf 7969885260326791331908) (lf 10256777031044682629126)) (node (lf 12148162708) (lf 8265105207707556298792) (lf 12148162708) (lf 12148162708)) (node (lf 6510288981) (lf 8043735284817523802176) (lf 6510288981) (lf 6510288981)) (node (lf 3211569) (lf 7674512144379207122956) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 8043699245025388494892) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 1008922871609426004) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375461) (lf 6051225691885624573972) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 15033524320) (lf 6051252716781923729434) (lf 1122313)) (node (lf 128104447385737) (lf 7822257242551085383708) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432133) (lf 8634031088580233429044) (lf 14027432133) (lf 14027432133)) (node (lf 132507124957392) (lf 6272523563778688778248) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3288473609) (lf 136348502524006) (lf 8191291207615796346916) (lf 3288473609)) (node (lf 62126769446957) (lf 774711501729923112) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974708232082422267924) (lf 8855446061760190873654) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3227913) (lf 8781397851398063046664) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 116560447045686) (lf 8191291226307494019142) (lf 85232590957989897410068490)) (node (lf 8120623145) (lf 1053934678895804456) (lf 8120623145) (lf 8120623145)) (node (lf 1558297154224275482) (lf 8855446067257749012544) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506491) (lf 7453178237092054122508) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 136354475212896) (lf 2617548835) (lf 2617548835)) (node (lf 6778691653) (lf 8855401020266358947884) (lf 6778691653) (lf 6778691653)) (node (lf 15772442819) (lf 8855419057754612645974) (lf 15772442819) (lf 15772442819)) (node (lf 3309935) (lf 6493992585651732906004) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 7674737328758622568468) (lf 548883)) (node (lf 99517145063587) (lf 756690506016423964) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973270597) (lf 9150666019036560490540) (lf 5973270597) (lf 5973270597)) (node (lf 1925227) (lf 9150593986731289870426) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 819747494782369803) (lf 8191327230915257237530) (lf 81000834017446539126980612)) (node (lf 8633913991695816810634) (lf 918820092602056732) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 9150593965840568942644) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 6272568599774962565128) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 98967321215016) (lf 8191327237512327004198) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 7084387486198430908456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038389123694614) (lf 918836585276473402) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293463) (lf 7674737322161552801800) (lf 3293463) (lf 3293463))) (node (node (lf 10478020865789331144716) (lf 112163071557696) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094124061) (lf 7896026213243641315372) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 8265123241897275113548) (lf 1826911) (lf 1826911)) (node (lf 3391821) (lf 7231889365801174908940) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597603) (lf 10469212171) (lf 8191075027137100775446) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 9150359765465805717532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 837768493448773684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 8855491120846208843872) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253963) (lf 98965375451188) (lf 1044943975939096608) (lf 253963)) (node (lf 97318390292645) (lf 981870487385358364) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 864791190724673590) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130743) (lf 1044919785072312328) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136283283) (lf 102266124582956) (lf 7674728336952530599984) (lf 117110136283283)) (node (lf 1482805) (lf 8265060171711282511912) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1053944574500438074) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227943) (lf 8781650052977196253192) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 128656551526476) (lf 6375596059) (lf 6375596059)) (node (lf 105565600006302) (lf 9150422824656682041388) (lf 105565600006302) (lf 105565600006302)) (node (lf 1008928926708973726) (lf 9150666036628746534988) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3440987) (lf 7674755338759085572108) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 13691314252) (lf 7674737329858134196246) (lf 11074183301)) (node (lf 3288670245) (lf 7527091322972686172188) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 8043699249423435006004) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913600174) (lf 127552745021452) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1433735) (lf 116557293076564) (lf 7969786163542802956324) (lf 1433735)) (node (lf 11879702699) (lf 8855491083462813499420) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 9150539923744552026166) (lf 14295916691) (lf 14295916691)) (node (lf 25636487262) (lf 8191093033839028895752) (lf 25636487262) (lf 25636487262))) (node (node (lf 118209782145171) (lf 116560312827956) (lf 1044946177378304068) (lf 118209782145171)) (node (lf 3691307031) (lf 8265123222106065813544) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509781) (lf 8634031095177303195712) (lf 123709622509781) (lf 123709622509781)) (node (lf 3424565) (lf 8781316788803793485836) (lf 3424565) (lf 3424565))) (node (node (lf 106113677910173) (lf 131955757547606) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713411) (lf 9150503889449974857772) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 116555078467668) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506533) (lf 7305604288900155785236) (lf 3506533) (lf 3506533)))) (node (node (node (lf 756683911430455428) (lf 835595) (lf 7305631313796454940698) (lf 756683911430455428)) (node (lf 1044928033423917192) (lf 837755299443458076) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 8265105214304626065460) (lf 1695823) (lf 1695823)) (node (lf 132506722107568) (lf 7453115184498247565320) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 5436219409) (lf 94568469331996) (lf 7231916401692590342182) (lf 5436219409)) (node (lf 97318524526761) (lf 7084360464600666636328) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530389) (lf 1080963973644058678) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 7674611221371986198536) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 12214632502) (lf 8781623065464292442182) (lf 6862900449933387776138)) (node (lf 8120705065) (lf 6715425585324827770924) (lf 8120705065) (lf 8120705065)) (node (lf 14698569931) (lf 1116998268758032448) (lf 14698569931) (lf 14698569931)) (node (lf 3522881) (lf 6051252709085342334988) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 16643981412) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 8855419034664868462636) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603345245797105732) (lf 8634085150467459645526) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3457393) (lf 7969732111551181389844) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 7674755343157132083220) (lf 1138821)) (node (lf 99517145063557) (lf 6641602571436743295004) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973270537) (lf 7896026217641687826484) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545428901930) (lf 1117012562409193562) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552868493) (lf 92368037265448) (lf 8781650062872800903194) (lf 112711552868493)) (node (lf 26941055131685) (lf 8043735265026314502172) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1116991671688265780) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 7674521149379438624776) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 112161460944936) (lf 1071984265803972646) (lf 10403111059)) (node (lf 3691421747) (lf 837761896379007016) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 954865382295502906) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326235) (lf 8781541966586139164680) (lf 3326235) (lf 3326235))) (node (node (lf 86322065875085) (lf 123158187999296) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074925) (lf 819749697026965548) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 9150566957436944203852) (lf 6510338135) (lf 6510338135)) (node (lf 3375445) (lf 1044928581433901068) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409359877) (lf 11543830572) (lf 6272640665065582018582) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 7527082315773431414812) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206509478091) (lf 9150422829054728552500) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584210991) (lf 131948912361572) (lf 7584210991) (lf 7584210991))) (node (node (lf 647199) (lf 864791188308672523) (lf 1044957170078826528) (lf 647199)) (node (lf 792728653582860428) (lf 9150566931048665137180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353681) (lf 7822338321638029361206) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147481) (lf 7305631303900850290696) (lf 8121147481) (lf 8121147481))) (node (node (lf 810733704834072708) (lf 117659287601196) (lf 7969930285327948841008) (lf 810733704834072708)) (node (lf 33538661834789) (lf 7896161319033439420456) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798001593970114710) (lf 9150639005135377612858) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522857) (lf 5903624713299868942348) (lf 3522857) (lf 3522857))) (node (node (lf 1319071) (lf 119860995244116) (lf 1319071) (lf 1319071)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 963886875335639124) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 8781587004781436207116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 14228217940) (lf 7969930271034297679894) (lf 73735)) (node (lf 10920688686960707141640) (lf 8264961085922410414108) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1495239061920104460) (lf 8633995059783214399540) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856716849) (lf 1071950177655177258) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695919) (lf 981902375571374166) (lf 7969876235535350530084) (lf 1695919)) (node (lf 11745452199) (lf 6715389554328785485864) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 981884781036519478) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 6494001586253917896712) (lf 3252619) (lf 3252619))) (node (node (lf 963870385950048390) (lf 12080414772) (lf 8781587035567761784900) (lf 963870385950048390)) (node (lf 16577388711) (lf 1008898682353614888) (lf 16577388711) (lf 16577388711)) (node (lf 123159866687700) (lf 8634040102376557953088) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178809) (lf 7453160222693544607756) (lf 3178809) (lf 3178809))) (node (node (lf 123708011454609) (lf 14630568026) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161600707) (lf 954857685714108460) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 1053958868151615572) (lf 15101206689) (lf 15101206689)) (node (lf 3424615) (lf 6125039689778361270292) (lf 3424615) (lf 3424615)))) (node (node (node (lf 106507) (lf 16643981323) (lf 7231862351899992031258) (lf 106507)) (node (lf 58827831877675) (lf 7527136358968959959068) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 8855401024664405458996) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 5682263782215928414216) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 105563585773596) (lf 7305793449980110340134) (lf 14026940557)) (node (lf 132504104607919) (lf 8043591156435308150824) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307415701) (lf 8855491097756464660534) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 7305703361494888349704) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539877081226) (lf 136351656640566) (lf 8191291228506517274698) (lf 8043618172539877081226)) (node (lf 1405189058732654632) (lf 7822230229749414133804) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 999919527894007962) (lf 8855491103254022799424) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227975) (lf 7305631306099873546252) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 131957099724906) (lf 12013854883) (lf 12013854883)) (node (lf 116561924366468) (lf 8634085127377715462188) (lf 116561924366468) (lf 116561924366468)) (node (lf 61029808365607) (lf 1053959967663226966) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391859) (lf 7231889370199221420052) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 7305793440084505690132) (lf 286725)) (node (lf 1351717) (lf 6715371533333206204444) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 1080958476085919788) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012120989734) (lf 1117010363385954390) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1269899) (lf 864776899422322716) (lf 1044926383350136858) (lf 1269899)) (node (lf 102816082665643) (lf 864776897073512476) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 8634058110177997701172) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 7305577260705321746440) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 123155772080156) (lf 7674737338654227218470) (lf 14027071633)) (node (lf 132504104607917) (lf 8855247895680004816936) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 864793389747929146) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326223) (lf 7453367386077380771848) (lf 3326223) (lf 3326223))) (node (node (lf 33537051025429) (lf 119859250413626) (lf 8781650092559614853200) (lf 33537051025429)) (node (lf 12550824107) (lf 810742497772208172) (lf 12550824107) (lf 12550824107)) (node (lf 1843413) (lf 954875278034370636) (lf 1843413) (lf 1843413)) (node (lf 3424585) (lf 7969732107153134878732) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1335431) (lf 3383707) (lf 8191327227616722354196) (lf 1335431)) (node (lf 810742502000967812) (lf 7822194192156302082076) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477229061658427460) (lf 8855256909476329340980) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 129207851638955) (lf 123152148234336) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7526974222789667537028) (lf 1053936880133685292) (lf 7674593220167616217120) (lf 7526974222789667537028)) (node (lf 33538124898317) (lf 8855392004271011168284) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965261) (lf 9150639001836842729524) (lf 7583965261) (lf 7583965261)) (node (lf 974951) (lf 5903651732698609958920) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 11275108392) (lf 1044942877098541098) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 8043645199630836695080) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 8634058113476532584506) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211553) (lf 8191291192222633558024) (lf 3211553) (lf 3211553))) (node (node (lf 10537312397) (lf 136352327729216) (lf 10537312397) (lf 10537312397)) (node (lf 12953542815) (lf 7527109346167288709164) (lf 12953542815) (lf 12953542815)) (node (lf 105784551419033653416149022) (lf 112157031956556) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3539285) (lf 7453367388276404027404) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 12214919222) (lf 1044931880639922198) (lf 9463472261)) (node (lf 1384489) (lf 810733701544968220) (lf 1384489) (lf 1384489)) (node (lf 8043708269824413548682) (lf 8265006135112823734324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 1117021358502264934) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302673) (lf 1053944574500093963) (lf 8191102056431446442020) (lf 1302673)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653840) (lf 8855355989767643299894) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 136905708339416) (lf 6272631650169745866760) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 954862087519248516) (lf 128654404042796) (lf 1044957171152568368) (lf 954862087519248516)) (node (lf 93091568025196665124454420) (lf 8634031081983163662376) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288983) (lf 8633995066380284166208) (lf 6510288983) (lf 6510288983)) (node (lf 3457325) (lf 7231790286609372577804) (lf 3457325) (lf 3457325))) (node (node (lf 1302679) (lf 131955623329876) (lf 1302679) (lf 1302679)) (node (lf 12953460897) (lf 9150449846254446313516) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401457315920) (lf 8855419056655101018196) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473761) (lf 7305586274501646270484) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1237127) (lf 15033171975) (lf 1044953870872805398) (lf 1237127)) (node (lf 128104447402121) (lf 9150404801462079504412) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082829) (lf 8265096207105371308084) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074417) (lf 5903588682303826657288) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288473613) (lf 136348502524004) (lf 8191246171619522560036) (lf 3288473613)) (node (lf 1958063) (lf 8043555127638289121320) (lf 1958063) (lf 1958063)) (node (lf 48933972254741) (lf 1008906378800791606) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 7969741112153366380552) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 102266795671606) (lf 1071984267817238596) (lf 50031738740763)) (node (lf 8120623157) (lf 1053934678895788072) (lf 8120623157) (lf 8120623157)) (node (lf 1794139) (lf 1008911876358930496) (lf 1794139) (lf 1794139)) (node (lf 3359035) (lf 6272586616372495335436) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453079184) (lf 15033221216) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 8043744281021662281772) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 981902373222563926) (lf 7181475939) (lf 7181475939)) (node (lf 3457387) (lf 7969714097152671875092) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3473785) (lf 8191237155624174780436) (lf 286731)) (node (lf 55528894341157) (lf 7822176177757792567324) (lf 55528894341157) (lf 55528894341157)) (node (lf 117661570228358) (lf 1116987273641771052) (lf 117661570228358) (lf 117661570228358)) (node (lf 16644907176) (lf 1008926170144309338) (lf 16644907176) (lf 16644907176))) (node (node (lf 42334217805837) (lf 810740295393411083) (lf 1044943975536443418) (lf 42334217805837)) (node (lf 129205167022243) (lf 9150449837458353291292) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 1008905279423381556) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 5682272789415183171592) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 131951865233436) (lf 7969930279830390702118) (lf 1543675923)) (node (lf 132503030800529) (lf 8264961092519480180776) (lf 132503030800529) (lf 132503030800529)) (node (lf 103367511432038939215151174) (lf 9150449853951027707962) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211543) (lf 1044942874816839688) (lf 3211543) (lf 3211543))) (node (node (lf 33537319477261) (lf 128655343566906) (lf 1071984269159415896) (lf 33537319477261)) (node (lf 4362575931) (lf 6863008545114027376684) (lf 4362575931) (lf 4362575931)) (node (lf 1745053) (lf 963882477154910284) (lf 1745053) (lf 1745053)) (node (lf 3195211) (lf 7305658327697637818380) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 3506559) (lf 6125012669280108625942) (lf 1597579)) (node (lf 56628540203047) (lf 774704904660156444) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 7822257255745224917044) (lf 1663051) (lf 1663051)) (node (lf 129207784521898) (lf 1053965465221382240) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 253969) (lf 864790093561856052) (lf 8191237162221244547104) (lf 253969)) (node (lf 11068316686594672508964) (lf 963856088875843612) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 101553901350691461298487312) (lf 8855274924974350483510) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798647) (lf 7453178234893030866952) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836931262867980292) (lf 136350717116456) (lf 1044953872214982698) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 7822338313941447966760) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 8855446063959214129210) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326241) (lf 1044953869933281288) (lf 3326241) (lf 3326241))) (node (node (lf 2214846487) (lf 123158993305676) (lf 2214846487) (lf 2214846487)) (node (lf 12550856863) (lf 837764095536480300) (lf 12550856863) (lf 12550856863)) (node (lf 122610245099679) (lf 1117004865827815500) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490135) (lf 8781532961585907662860) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 12886007872) (lf 7969876227838769135638) (lf 10000375941)) (node (lf 3288670247) (lf 9150395794262824747036) (lf 3288670247) (lf 3288670247)) (node (lf 8634058124478159274122) (lf 8855301945472603127860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957436268750) (lf 666609718516678668) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1433739) (lf 1117004867103031372) (lf 8191120070829955956772) (lf 1433739)) (node (lf 3154468903) (lf 1116978477548732444) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 954863183406465078) (lf 6107619411) (lf 6107619411)) (node (lf 210014640652382) (lf 7453223270889304653832) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10256777044238822162438) (lf 102266661453876) (lf 8191246189211708604484) (lf 10256777044238822162438)) (node (lf 99517749035156) (lf 963862685945610280) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526963769429) (lf 8265096213702441074752) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244337) (lf 7969660049559096819724) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293661) (lf 14362116182) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 918828888695078956) (lf 5033730115) (lf 5033730115)) (node (lf 15101321433) (lf 8634085149367948017748) (lf 15101321433) (lf 15101321433)) (node (lf 3391845) (lf 6125012668180596998164) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740061023700435124228) (lf 1106020) (lf 6125039693076896153626) (lf 9740061023700435124228)) (node (lf 128104984289417) (lf 8043618171436002656284) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724033677) (lf 8855392017465150701620) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124957360) (lf 6493884492663606050824) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5435957257) (lf 1080992562758418538) (lf 1044953871812329508) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 8633850937998068514856) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308434414017740820) (lf 9150593966940080570422) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260681) (lf 6494019600652427411464) (lf 3260681) (lf 3260681))) (node (node (lf 102814874558611) (lf 117659958689846) (lf 1044949476047454278) (lf 102814874558611)) (node (lf 4362510377) (lf 1116985074618515496) (lf 4362510377) (lf 4362510377)) (node (lf 1558297154224209946) (lf 9150593972437638709312) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522875) (lf 7674539165976971395084) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 835684) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 981879283478380588) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 9150566962934502342742) (lf 15772442787) (lf 15772442787)) (node (lf 3375473) (lf 7231862348601457147924) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 7969885233938512265236) (lf 548899)) (node (lf 99517413499043) (lf 8633832917002489233436) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294601) (lf 6863008549512073887796) (lf 4765294601) (lf 4765294601)) (node (lf 61030076604459) (lf 119853613351002) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136398098442) (lf 864783491727163403) (lf 1044953871141240858) (lf 81000834017453136398098442)) (node (lf 8633913990596238000266) (lf 918820092736274460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 98962892423220) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 7231799291609604079624) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 100066832859176) (lf 1044953871946547238) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 7822257249148155150376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610110882003) (lf 8855355991966666555450) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195163) (lf 7969885227341442498568) (lf 3195163) (lf 3195163))) (node (node (lf 10478020867438799912972) (lf 116561118134336) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362575925) (lf 8043600165833586163756) (lf 4362575925) (lf 4362575925)) (node (lf 53332690034775) (lf 981896875664425036) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457357) (lf 7453250294686092181516) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 10470121500) (lf 7231862349700968775702) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 6715425576528734748700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 837768493582991412) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584211051) (lf 9150639026026098540640) (lf 7584211051) (lf 7584211051))) (node (node (lf 385035) (lf 1053941275965161483) (lf 8191291205416773091360) (lf 385035)) (node (lf 97318390292621) (lf 981870487519576092) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353741) (lf 864791190858891318) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577650871) (lf 6051252706886319079432) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 105564659515436) (lf 7969876242132420296752) (lf 99516339626117)) (node (lf 4094074931) (lf 918826689671823400) (lf 4094074931) (lf 4094074931)) (node (lf 9076798002144061571222) (lf 1080966172667314234) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260711) (lf 1071984263790706696) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 131955086458956) (lf 6375596055) (lf 6375596055)) (node (lf 105565599940766) (lf 7527136367765052981292) (lf 105565599940766) (lf 105565599940766)) (node (lf 1008928926708908190) (lf 8043744303011894837332) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473755) (lf 7969903243938975268876) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 13690830859) (lf 7969885235038023893014) (lf 13221666949)) (node (lf 26940786647049) (lf 7822239228152575868956) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 8265060178308352278580) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436039342) (lf 936836691275677728) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695879) (lf 1053958868151468043) (lf 1044931881579446308) (lf 1695879)) (node (lf 11879702695) (lf 9150638988642703196188) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 963870382527004726) (lf 14698602707) (lf 14698602707)) (node (lf 210014640652382) (lf 1044925282630533128) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118209782210711) (lf 117659824472116) (lf 7969930296323065118788) (lf 118209782210711)) (node (lf 12282388647) (lf 981877084455125032) (lf 12282388647) (lf 12282388647)) (node (lf 136903762043093) (lf 9150539929242110165056) (lf 136903762043093) (lf 136903762043093)) (node (lf 3473717) (lf 5903633720499123699724) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454623) (lf 136353804124246) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161584323) (lf 7896161321232462676012) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 1053958868151599188) (lf 123710025113761) (lf 123710025113761)) (node (lf 3539301) (lf 7969687075554907602964) (lf 3539301) (lf 3539301)))) (node (node (node (lf 92368171745412) (lf 15704612970) (lf 7969714100451206758426) (lf 92368171745412)) (node (lf 1044931881915957384) (lf 8633913981795782049820) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465227) (lf 963869283015376948) (lf 5436465227) (lf 5436465227)) (node (lf 974965) (lf 7674476113383164837896) (lf 974965) (lf 974965))) (node (node (lf 9731940489) (lf 98966515908636) (lf 7969786164642314584102) (lf 9731940489)) (node (lf 106114751783085) (lf 7527082322370501181480) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916741) (lf 1116992771199893558) (lf 14295916741) (lf 14295916741)) (node (lf 3244301) (lf 1044928581165465608) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 12214648886) (lf 1044957172628963398) (lf 8043492070650799079562)) (node (lf 1405158271735988264) (lf 6862999537914772619308) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 14698504347) (lf 1053947873035337792) (lf 14698504347) (lf 14698504347)) (node (lf 3547567) (lf 6125039685380314759180) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 15704342630) (lf 12013838499) (lf 12013838499)) (node (lf 112163408068740) (lf 9150566939844758159404) (lf 112163408068740) (lf 112163408068740)) (node (lf 1603345245797105700) (lf 8855446079352376918102) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3482023) (lf 8191093040436098662420) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 7969930269934786052116) (lf 1204357)) (node (lf 99517413499013) (lf 6715389547731715719196) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973352517) (lf 8043600170231632674868) (lf 5973352517) (lf 5973352517)) (node (lf 1630361895557480490) (lf 1053962166686498906) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293049477) (lf 92368305700904) (lf 6125057710773940551712) (lf 95118293049477)) (node (lf 33538393350187) (lf 8265096193911231774748) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 1053941275965571124) (lf 1712209) (lf 1712209)) (node (lf 991351) (lf 7969669054559328321544) (lf 991351) (lf 991351))) (node (node (lf 12013723795) (lf 116559507521576) (lf 7969786166841337839658) (lf 12013723795)) (node (lf 3959857203) (lf 837761896513224744) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 8634031091878768312378) (lf 122610110881943) (lf 122610110881943)) (node (lf 3375389) (lf 7674755336560062316552) (lf 3375389) (lf 3375389))) (node (node (lf 10537361557) (lf 12885721152) (lf 10537361557) (lf 10537361557)) (node (lf 4094074909) (lf 8633895976193365557292) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 1008918473428697164) (lf 6510338127) (lf 6510338127)) (node (lf 3391829) (lf 7674638245168773726220) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 12080021511) (lf 7453232285785140805654) (lf 2483101701)) (node (lf 783718705347707014) (lf 7822230220953321111580) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 129206375243971) (lf 7527136372163099492404) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 136347495743588) (lf 7449960551) (lf 7449960551))) (node (node (lf 647215) (lf 963870384875814966) (lf 8781650066171335786528) (lf 647215)) (node (lf 96768634470564) (lf 1008892085149630492) (lf 96768634470564) (lf 96768634470564)) (node (lf 1080987069898670284) (lf 7896125297933001785398) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1693419988264583256) (lf 7674566185375712411656) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 954848892909928580) (lf 119858310889516) (lf 8191291214212866113584) (lf 954848892909928580)) (node (lf 4094074917) (lf 8043735271623384268840) (lf 4094074917) (lf 4094074917)) (node (lf 1777753) (lf 7822338327135587500096) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 6051198665889813790732) (lf 3162411) (lf 3162411))) (node (node (lf 14966595743) (lf 123159530176596) (lf 14966595743) (lf 14966595743)) (node (lf 4362575921) (lf 864785693166534700) (lf 4362575921) (lf 4362575921)) (node (lf 53332690018385) (lf 8634040113371674230868) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342687) (lf 8191327223218675843084) (lf 3342687) (lf 3342687)))) (node (node (node (lf 188423) (lf 14362402902) (lf 8191291199919214952470) (lf 188423)) (node (lf 97318121824421) (lf 819740900799725596) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495237412451287052) (lf 8855355988668131672116) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317723713616) (lf 130857453920366) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7600842271574581133446) (lf 119856096395354) (lf 8191237164420267802660) (lf 7600842271574581133446)) (node (lf 1433771) (lf 6862963506918730334248) (lf 1433771) (lf 1433771)) (node (lf 14698569875) (lf 981884781170737206) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 7231871349203642138632) (lf 3318163) (lf 3318163))) (node (node (lf 963870386419851398) (lf 12080431156) (lf 8191327254005001420868) (lf 963870386419851398)) (node (lf 16577388695) (lf 8634085125178692206632) (lf 16577388695) (lf 16577388695)) (node (lf 1117015867454570708) (lf 8265123235300205346880) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211577) (lf 7674521151578461880332) (lf 3211577) (lf 3211577))) (node (node (lf 864779649745649808) (lf 128657491050586) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235342531) (lf 954857685848326188) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 1080980466318491732) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457383) (lf 6272613642368306118676) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 16644137080) (lf 8191093043734633545754) (lf 221195)) (node (lf 90067113590792198824411146) (lf 7822284264148849655836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 9150548929844295155764) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 5903624711100845686792) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 112160655638556) (lf 7453367402570055188518) (lf 10805715081)) (node (lf 106114751766697) (lf 8264952085320225423400) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295802005) (lf 9150639002936354357302) (lf 14295802005) (lf 14295802005)) (node (lf 3211535) (lf 7674638242969750470664) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 105565599039546) (lf 8781587038866296668234) (lf 1286173)) (node (lf 1531963) (lf 7896017206044386557996) (lf 1531963) (lf 1531963)) (node (lf 1843419) (lf 9150639008433912496192) (lf 1843419) (lf 1843419)) (node (lf 3260743) (lf 7674566187574735667212) (lf 3260743) (lf 3260743))) (node (node (lf 15235080355) (lf 136355146301546) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 1080981565830103126) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424627) (lf 7231916391796985692180) (lf 3424627) (lf 3424627)))))))
set_option maxRecDepth 524288 in
private def p39579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c4e18480dea533030494c814c889f022c22747438dda1d0a383c70701814c4602e814ca61f185c21c530d8dfa0302985d26904651ff640d87fd0d094c260768738a60f19ac18c530580ba093401f806ea54f1bb43a7527981d60944165873980ba4a9c3de87390462004c0039278a54f01743788715254d4a5e94b8234a60719ac18a527f818249fc0e9530185360c4a97fd29b0e311d163de8744a5fb019c0e4851f02b54bee0fa82c08f071dc43c152b7a56e030237fc6ff01814be616d866ca5b34b640e852f7899e165c2b6525780d2495a97ace170862369a13fc08104fd1da640d87688297017407581af03a2052c979d29b0e511bee3a287bd0df54afe04280fb05764afa370c6e10f354bc64b092ef938a04ac48652ed85ae08f2038c0c701a601c2373c6e70f49495e16b9256a5d720a43d9c81b0f65202e406880a8e0b1c1406052e98f5e1f2c417479f90361e7a973c6a90b3a1b4a972c1c307754b8e94a83c8a5c3011c07b91c8a52b03e494a524387061d9e9218766904b209c4129248a5bf012c03b52dd8922037a96dc04900ed4ad607b92b4a4bb031c066925ca50b030494287408e7f204c39f51f9809647e239ac8050e694b6639486ed900a1bb2945c06104a24a2a96bc05f01824a640a952d5904e1d9a969c0db07754b463a092a305e11bd640a86f4a59f498c17851af8d0a1b2c8d787faa59b4b1c36952cb8d2a4b2692492c78d9646bc41246e98dd2209436952c5a3461f32961c5f724eb1a1493a87cca583476c2fb481d903a1b2a95fc05101494af640a8740a52f4a5c39a52bb83b60f22956c06125594ae61f591dca56f1bf440986f2a56b021402380a4a56718dc60646e181821b8438352b18e0203023bec8050ef94abe39c87bd0f014ab60f88232a5570f442868404a553017c01d80e324c11d4602491ca8dbb017c3a846d980be03b412d80c10dfa1c0436c86dd0dd61c44953c06f000a052a8e2c04b23894a9604882ef0dea4a8e40a874ca543044c3a84071809201c294fc08b0916037a94ed29901811d463a880c0a537201438852998e224a5e40287008ea31c0c8f2814a8dbf1b7c3a85295810a068492e52938eba1c36409870ca4c301bc06092610dd51c6e3f5871aa5230d0c48a528f848e08f41a9814aa51b06cc0a5528b807a01ba944c3c305dd1cc64098730a50f01940384717902a1c5a3bcc8130ef14a1640a86fea50703c40e89281818249fe930872482f3021c0bc527d87760b641e4527b822a0562389c7130fd61cda93cc14b00de49de38688130dd51c2640a8708a4eb209c3fd4229811208a2939c05f029549c636f8738a4df0b8c1b0526d8c3249ae41487e390361f8a934c73901821b7c382422985be0a52110c221004208a2933c1f104614996177926381821d2c930c8130df9497e13583c8a4bb013c052525b81920eea92cc06905c6495e0f9823c80ef019403b525580d20b8c0f9823ea4a720b43fac6610dcb1b943fa52518d3e1b448d2d1a50d7d46f602691bc82fb021c0be43b5893216ea1d9c3b501b20eca903c5530956481a927c5570d8949360fe81ff0d251b9e3738810a4971a8435f419382ca064a924c69f0da5491e35f8695248b1b8c40452438dd2205e40b86caa4831824189523f895648f691a85c6a4771ab4201850ea3b30c8c1a648198d96172c8ec8818a4731ad436252378b9248d63e186e38dc620643655233a3ae00da918c051044548be35586d2a45b171c915c79f23b3206c3e147558d9647643aa52298a8e100c8ba47ff8ffe1a12913c4bb0ce11e8640687a0a44b1ee43e5876ca4471e743d8c8270f6148863d88827100d487e0828312a43b1a143da880d0ffd486e287879d0f53209c3d45219a4261a4a90bc80d0ea9485618882fd01bd484e01880330be1484610182e10525483e16f8290a41b0b74149520b8d9e197c904c825104e1fba903c6bf098f171c405880d0f8912fe25f80cb098d481634c8543099613a2901c01f00660fd2900cfab055644da0fbc1f703ea0e328ffc38d23fb02240fa82df052547ee2c391f4a3f301941368076a3ef16248fac1bd03c147ce1a48119027947061ed91c0a3e3022c24983db089d47be09e8031044947b639888130e9547ae06580db03c147a620c8f1a881701ac20551e78efe47963f58712a3c70c941a551e1837e16da8efc0d101ae00da8eec6970bf6476e36587d123b3203440e51d783ee07e434945358a6a01ac249840a881301ac2498408a3ab1acc2d851d3893a037a8e8c6870d1a14da7e5d0271f96142480c51cf837e16ca8e6c477095d472e07f91c980ca01ca0f4c115027d078e0f480c703c5471e2eb848f098901d6032810104d201d28e2c06504da01d28e1c2db0cad47060458493088d14ee29d86890a6946de04583d5236d46fe24685b580d60f4c20545b18b6a036c2d851bd80ca040c03a51bb837e175c24785b6a37301940818072a36f118c2458446a36b123420451b3886215ac8d8c6cb0f6246be4138816a35b07ec14851ab90121f3e40d87cea3530abc8d3c6cb0e8e1fdc40f51a5900e468e4138824a3430e6c1d08bc4a33f2a341cc8a32a33b134c26a8036a33707ec16e8244a333165c267856aa327151c25291929ab3152c2a98d58a32f0bb415746bf8d2a1afa8cac4a7095636928c9c403084d) (ReplayFast.packedGroup 6 0x15ba9ebc07f01064f562b893d3899a4f463da93cf8f4213aa9e6c30d07914f2e16f83b6a7931c8c36553c784324e0a9e2c7d9102d4c4e17c9312a78704ac0ca53c1860e0f2238fd2d50e3d4efe146862aa77b205c18f92d507094eee1838670a7730c7c1c253b783ea0a4a9dac08300fa4eba9d9c13906a14ec640587e4a75f12a422e53ad891e12f406f53ab8bce187a2b8c4cd0ae14b9616f838b25c94ea603087810efa49c4958800f04654e9e04184830f194e9604280f901bd4e8e3ef87fa8e4f07443938090a7431624225477b8dea1dea7cfc0ef01c603b47cf539f837e041c38851e780be143441091e702a54e769ce913b084644ca9cec417083a44da9cdc047014d4e660e0811d02e94c0e135930280f7040403d474381da094416781f10e8506e608b81b9033205d29cbc22104460c9c1a65395853a07bc96853378bde4cda9c9c03308214e4616c831687bb0f7c1ee8692a71f04048cb538d84a6499a9c5c48d08154e262c78142a70f0f1c0de83b6a70b126c205538386460d2a983c109260d490e1909242a7030dfc1dd4fb988fa3ee29bfc755068d4df603381c701bd4dee0e48158a68b0d549394745859e07c4040806125621c1439a874526894de633584c4a6ef0edc9bac3b906560e329b9c3a701bd4dc616c81cb251d1bde0e586f6a6df04fc0a3811906954db608091c8a6d7192c06f53698a06056a9b3c03d00dd4b760e3806725b91c9e37a8726a6cb0f5c1fc52a3a5464d8e00f91c8a6c300ec0c192d88ecf1d9c1c0535f893a4d2a8e9c3d308211c2e1af83590d251bde17391d2825f0244097870b0ded4c6e98d9266a6bb0d54946535b8a5a10429acc03504494d5e24684c0a6ab0f4c28e8410a6a70f4c1fa5351806a0fda9a7d1d704454d362868152a6970b9c32b53498266085401b5347829a4bfc0b546fb8df602429a2c231050a0d4c1bf83b08e870a8401d8742a687475c1135341838e49ea3bac7750d954c6e39b876306ed4b4616492d105014c463d78684a61f1c34946530d87a60fe23a1c2810e8601ba985c04b250d4aae8f7874e87b3041c0f043d787b20f5c349527780de49dc94652a9a58e1b3a952c7c90b8d4a5e93886f100dd49e608384c0a3f7012c8e451f7848e01da8f7c6ed00dd1bf603486fca3d301f4952409580fa02528d0c0612615467e0309296a32f01248e4482780fa4aa2411c083261d208624092aa903f16448fb481b8b1e47ea409c05523dd2036035931a900b06bc98847ff835e49e23fbc42523d101be02e806e8bf31a5c2fc416980fe05a2118c06104610a06040828082d701fc0b5416d80fe05b2048c07d012110d60418434880b018c202423780c208da119c061046508d6030823482a7017c0a9414d80be05320a7c05f029d054602f81508867020c2194437810610da049c07d0125025e03e80968fdb12a422d43478d360d1a276c69909d913c634c84f089df1a6427744eb8d3213aa142c081050910e6041843889d31a6427447eba342467a3f3c399232d17ee34b85fa8beb1a5c2fa45f78d2e17da3eec80d0ffd1f4640687dc8f5b20343d64787901a1e1a3e5c80d0fa11e5640d87948033201400c4761900a1d82385c8050e151e36409930c8eef204c3c647758eee1dd23b7c7770edd1d6e3bb875a8e931ddc3a4473d8eee1cf2391c7770e451f263e587c88f731f2c3dc47af8f961eba3d2c7cb0f491e663e587988f171f2c3c547e18fee1f9a3efc7f70fbd1e5e3fb87968f131fdc3c447d38fee1f4a36dc8270db51f6641387e08f7f209c3ec47718ee21efa3cdc7710f351ef63de87ec8ecb1ef43b247638fd61d8a395c7eb0e551b2e41186ca900720843654801903e1b2a342c8030d091fee40086848db71fec34240198db6006296cc0eb00ba4b62933c06124cd4a36089805f25194cfe07b8047250d4bb603492eca49f1acc927521181124842906c0892419483e044920ea3e701548f951b580d646d28e3c107238d111e0458446815b021405640a9810a02a211ec069047911260458448889b022c226424580d20912120c069048108fe034823e848701a4121429981120a62148c08905210a4e0448292852b022414a51ad811246b214bc089052d0566033815882bf019c0af416180ce058203cc06500f1029e04280a6814b021405240ab810a02aa0aec06702b9056e033815a82ef021c0bb4175810e05d20bdc08702f51036035840c881f01ac207440987b6102299ec10323894cee02691caa33701a48cd52dd85ce4b7296cd2d900dd4ce60dd927b80ce49ea99bc5ed006d1d1e3fb8746a51703b494552a380ce06ec0ac4741a5461d0299ac04b23954cce0df85d503c110460358410a61309449845331820e130a997c1b3265b0d5439c532b8b3a2f9a3c9c7710f254ca604381c5251d4c9e080928680eb012c03a532597022fdc1b88bbaa50b07cc1114283a50a0a0a991c04d23714c8617086588e07012c8dc40c18e06030298fc36d1a1d4c760c18a98a637042424680dea56f133c8d9528f82121c4624780de812b4adc04a47018cd6183203dc04d04de01ea039c0df003a01ca37ec05d0182017437e8701102620143758711251e01ba98cc5d50a714bce97981d2a52f4a5c0605267859e499a98bc109262920563bd878f902a1e3a98ac08905aa037a225c08b0895)) (q (ReplayFast.packedGroup 6 0x230e434854710bd2276035806709a214e244cc0d701a61acc2dc4893907254e442347c180d6019c0328f2d1d42142478c47138f8201ac034806700ca1c4c29d88931e5a3a847748f1906aa142491c88be91271f0436287c10e26019c035853b01ae031435a86c921f2224c30484c52a7e54b446148939132224c44e840320b143e606b80c500d2094c12d911126f243e2aa1c4d70a711c4e06b80d327f616e20a9c2370e26054aaa0c0d7018a160c2605191a2ee17fc8c847c190e614fc43486a725491ba637487c0aa7f035c06a80c500d601a42628657222245b42ff9186aa5b01a4033952caa7b50a43e0505980d601a4033905906aa442a952c6d3254a20baa9dc6b50d8554e6116887286270ad4189553790e6100c42f5535827e0d42a99c84710720d94420553180d2019c1918360aa5f53749ed53118d5a4c4491d552da2220d5482f552b8aee111aa94c26f00f1549e0fd947506060a4aa92c2cb2341548e291815aaa4307b4a8fc2d3046554760268076aa37008c014802f006a46742805519a3be102aa8bc91111fa0dc447b55158196032432c551387aa111aa88d24d0479543e2b4816caa1b06cc0898152aa17017c0db8704aa131364a83c3e30d25541608c8021064e04f2a81c2cf046d4d1e0d9811303024d1aa80c4970c420f8c22454ff90021f8430c54fd8fc21edaa7dc95d121253e609589c0a9ef20cc42c812b108153d6033815b0056037aa79c069047e00b406f54f19266023c47c54ef8bce17ac6d354ed89a253ae35b8692a9d30fb4a73c5e70be95396a04853ca9c70fac2fa54e1837a5112a16c599285a19fc33d861924d61b3aa16c599285a5322a6fc69f0d7d53762a694db87da4fd2272c67f09ca17e2a69c3a129a553662f294d78bea116ca6ac7990fa9534e04794d190021e5c23054cf8d6e14caa66c637280b179ca028618a9970ca409a834ea99316642b554c781460b02a62c2e90cc1530e31f8602a983183436154bf8f961fcaa5ed1db284152ee10c82bca973022c04486870c5d526634c9498a96f44041aa904ca96b40dc1aa90c2a967082c2fd54b187261a64a3654af894e197a7afd4af1ebe114c7ac54af88aa115c8265361835a4d82a56c4a9247952ae18a83c8a95312942e354a7a7fa507aa52c4a507d24562a51c55927f5490e0b29242a943468c368549f87de17d2a4ec20723b9526e3d284e8a9330c84a3447578fa61d5a7efc08501120c1c16048b59fb6060c79f489b8d2a51a20cac6cb0e460652448c8910412083c44d48919122082c45a4fd18bce17da7bcc0891fa23de40c181851fbd3de67e8808501123d0c0c08f78a92f033c06683baa92b1334275485d906e2114095885ca9271d6c3d35389810a00ac00e8087271206a2a48c03b00dd523e40086e50cbd52363f0876a8feb1fd4400548b90021f4c2fa5071841650827e8c0850112021c7b3907103163f42a44c7e10c35521e96386d0a8d30e4ca345483a9060ddaa42c4cd0b3246caa41c7650de1520603a83c8a8ff16642b646e78dce13aaa3ec7dd105551ee2669479a79e2072a3bd3fd09d13e060c28f80a8eb0b740fd823ea8e70b5c0f9825f047d51c65a183eb165d51be33c867f0a1d51b631f946b8dc620a4a2a546984fa1d9a100c20104061a4aa33c7c30b9151960f98263047d205623f83d1080a205421c54638baa16e2a30c48307a217fc202545f82264a62a2ec4490b06113aa2dc08309021e32840d08308ae4202a2cc0e701e2399a856d0ad0b7e171485750ada2be170c856545783860e2c0ba54558d4e1b42a29c10528a306f406f544f8936103aa26c2d5056a512e0fa8290a1f7512c781825321f54c2e07f930aa897093c12d8eea904b2094403544987da47727dcc0671f71511e2f385f8919b0fa41f688cca5d711542298f469f7b4bac2b64fb980d614ea7dac10701f23d3237cc6f91f7a120c7da4169822605a23bbc56908651cfe2128421209d1be623b8fb881271c6c37c80928de7120c30b82d101d2115404986f30e7e1ddc21a84370016005c9d381670509511604482df01bd510e31591f0a883043c0898f3a9d4b3a9430b8e9aa533017c94c543f821e06140b4c1b302d24bfc0a6543d80b200da13fc1ef054a09faa1dc305013a0b023a0c2c905de1d0413f5439859207bc14e8280a86f03740659435847e008494354338cba0bcaa18c51d0932103aa04c49328114a760d7929d02a10ec60e1838b05be0ec2a17c38b241d50b63dc882f0f6e1f8431b86190cf21b3aa15c2d9077550a68d186cea84f17842c484c2a84b12a4905542394da0e6c68154218bca17daa0fc4cb0a8213aaa0ec5e50c7217dc301941b8f7e1f32a08c4cb282150663e785f6a58717949615417a5ce50562e494138f9220baa08c54125ce13ac3d0882a828f045c0ba4141828e007c0a0540f8c6e1b42a06c7e127bd502e16f83b8a8130f6c20554078d121b12a02c5f528071f2c3f243fd840e0d2a1f9c3f300460ff2a00c80127ff1b9433153fd8f4a200a9fdc6b30d894fe62cc85c8a7ef0c941c653f58f3e1f3c2fa867f09d14fce192834ea7e30c941a6461d902e1f6430e53ef8d6e14f29f6c30d0cdd4fae2688500a7d3469c15853e790024f963f0861ea7c70c8c1a753e1851a0e329efc6370c394f763cf859d27b71f0c2e353d98b32) (q (ReplayFast.packedGroup 6 0xdac6115635ac6a35529dec69b277a347ab29c7dd0fc9594634a869918e1593eb26940dabda2004a068e2aac835904b26c39f072e2a12b25ce372c930dc46b55647991a29146488c470d2e59162f3839b27cd5906b208e2d2c870dc46b356418d3657b2538c391073e29c2b1fc36719cd58f61b38ceaac77150c4e65639958638a46fa812b07da150c806529d80be4a72b1bc12b120d58d61b88de4ac670e441cf8a76ac631b8cb17c80929bd58b652683951875578636588010ede1f84af0562b98d231b42f3861f2c53500c2fb5627951e0dcc505562596520dcc6ba5623872e57b2a66c39f072e2a3454383ed299958861cf83971515587e1f69446ac3b0db44a6561b90121afab0cd5dd18560e5451d561786ce0dcc48b561598920e6c5234a7fac2a0e7c1cb8a7eac2b28fc1cd8c40ac2731a463696118d2e57b2b07c39f2bd958362558662ac17292c1cd8c4c915f12aca004887841a4772440c887115e0e6c4404887873e0e5c4435609ac0e57b42a38dbaac0f151c6df56059aea580e1b38cb4ac0307ec16e8298abff04ac0e78fe6abfb0d9c66855fb86ce298a6c0c1cf1b0157e64e48549137557ce6198c8d148a57cc64852298c7e48a2afbc391073e29b2afacc69147e30bc63695f38d2e179c1ca93e6a03f3f9c80f85c3204d57c64b295ef92a20dac4a655ed8bce4f9aaf5c391073e0e5c53455e986e22b3aaf3c37115ad579634c839f02560652af1cd7f19730d9c65c50ad85c219527f2c53f1fca16fc2e290ad09ce3fa27f2cfe522b2170485555e18c3e1a042f383851869577e61a8395148d31fe2a7854118fd57761cd838f14712c161ba8b04abb730e41ca8a4aa78b4f149ef55d998a2313462493b1a9be179c9d8861e9fcb139c81085c11fc9575e2a78964a69308749a4532f84a64cba8f4c0e723d1558e3539562a65b094c99654d987d65362a19c0f528654a260789288a3cf06dc8f3539389364e4a984c2cb261157560819196a25b127c8964193872a064aa93c2dd2a4d5566aab9558a85b18dca16550f836a543aa29c2d928a5518e0df9462a607042498148238906208a410c0631041565602c9594ab1f11dcac75587838a561aab5c1c52ad551660769458aba70b9412255c98722572244ec557113948463119210a35b0b748d6512980b20fda891d1292246105c77a55d1ab8e02a4ae7c0210046573614980dd0891572e2f5861eab9301fc04093b8ab8f03240658293006a1122ae2c5eb27cd570e16f8292a6ab12649aa55c18952171aadfc39110010ac610782b0ab7b08342fb55bb8cc6073417483c8ab731e641f5845eab6f0b5c12155b58062007c11255b386aa56b294bc35504a6043c01e95b324e602ec0579297046956ce01e82530e2a479493886ef046a02c403755b18d220d8292bc25f24ad56be07e80aaab5b07b41258230ab571274ad4c1cb0b6d540e0f89502ab4f0e441c78950a847508c1c7839514fd56961c783951501568e1b8894eab430fbca235077873e0e845c64f81920215444884f719ee23e0483b559f93e656764db83ef138d566e3da87b90f9620bc2fb86790da544b620d912caaab0e3415a91fe8fef553c79487f71e5d553eaaa954eab3337841f78dae876b149c1da5597a97e19829cdc0f7273528965128a2d07de289aacac26b056a564e0fa8222812b03a423e8094a34b1a7c8d286ceab23153c923558f879e114c219558d871a0eea906c1fb2419562e07f8078ab1303ac0375587892a15ec2db55858bda10fc3145583ab06561450e820d14595616104820b148d560e5018a15041e2812ac0c10503be162c0f3557f838e0ee2328c1f30489193e32780dd0ca155f614682beaaf71a1c3468265249a55e616b823ea5ff4bfc0b65577809a4722abac1012a5155ce18e91aeaa3f17fca8f557188263c9aab7c4cd09d155b63e185cc91a707b44695235a46a1732ab5c57b02ed55a60d780f125310ec61a983b08e4f039439353478ad24d1a7b8c18b03023dc2ab3c1b72acb14340a6512da2a210848b74ebd85a60b3c8964ebb9d763afc2098ebc8dc3104c74e44af8dc212baab1c6390c01558631c9454aabf1a44aaec68b0a79556e076825105961e3494c86eb000a01baaacd151084645caaabc417083a4582aaac41d0836460aaa9c1f123414ab616792acaaa33c6c20a8f0eaa4b005420248d384925492466cf1f08ae39da465c8cd11960fac469554fa2de10948b9477f8efe1df48f292b1001a0532aa6c68d0d0e14e2aa5cf3d035e3ce2a2fc1af20dd41d6a2f9075030a3df2a2fc18b03023daa73fc1b328bd39f6aa58e7f1cc2060c73e554baa96399c0c28ea6aa97062c0c08e64aa7f083c2fd552d8f9e1eaa44cc5e526211c4e389889910d212942c6885491331c4ca9686c3113254faaa4c5e50be954b6aa487132a5a20e4129954aaa5b1824a96554b8e2601ac03480290036106c21083f921f95526389806b00d20194014801b10b254b4304883910e60fe443783ed1e0a3b7c12785ff1df6199c788554580d65514aa3c41b0842401aaa2c06b00ca3a1e74384131d09550e014801b07f154fe035806522ee106c79955398d661b0aa96c869095621e29bcc4cb09d143e635a9530918743e435988c2913b1acc44e50f990d2230c44e854d10b1416606b80d300d6019c2dc95430b6d) (ReplayFast.packedGroup 6 0x2c165828de31b8a37742cc84ab23224442582c1410d3637fc8099025073e20743d0953916094096095901395722b2c2cc84ab07da45627e4c5890c1a0bfc7b0c1e1079136de2cc9236994b3d846f14aa7993232446528c6d190e1334a6487b50f6e1f2c372960d05d20b1410383ed0bf51bd6b2396910d325964b2d86f5285a10ee1cd8c44812f160c15b84510b1211ac23280970875138613b82b504e910ee2278033004605141ea90ad04f610bc553843b2c4213841748db71c5e38a46e78ac31c6a0fb431c812b202536de34d88af1bfd1386217827b215a113c1ea80330046051455382c5040e1382553caa70d3638246db940c9c13533453f4db78d3657b4b3293c51c3638f456685990c7e04ac8164aa7ac8e5a4434c96730dea0e6cb2c44e1889e00cc011814507aa0f8c1f090ad050e47c421d96212d2a36dc1b184e1018e40047e48aa706563342270d6211b6e113c1ea84e12d2936de71494491b9d138634d844f07aa0f8401490ad23e209ec2178dff09c22a9c55296091b6e5812553ce090a9a1674553869b2c092a9ea248aca89c31a6c35994e10a6614fc97784e1154e0f0c32e92349bff39046f18e231bfe5a4a7f5c3871f912a361cf839715193f2634986b507713f0e20191789ec318e46ee4dff95aa04ac6f14097889e00a404b8305074e4c52553cfeb205a170c81246f5948650b45264097858a025c0b4c6c30d921acc2ae4097840e113c019838b077a008c0a283d507c60f8401490ad06fe47c413d842f053640ac123826d04c60f241c383a3074e51140e6869302b2038480086c1012e05a437a869b281a0e7c54f8a9dad3e2afa37acc8d2d3e58aa0b4d68d0875025e7e490890d36025cb32839f025b2a74a168aa6812f37fc2a6839f1f8605a416682ef025a1d3436f84890dea542c04b8f60a11358ac2a68ca11f853f2621d92ef0d363f245528db72c0e0e7c91b4fc98a9a382481390170a1a3f22815c44f00460a2411250058c6e18fc7184ddf8c6e18fc6ef4db78b3216746db412da04e3cb488a8fbf025a04acb3c4169a28644ec8449005208a04ac2868168a0073194a168c6e9f873f0c815906922ea42648c6850d287d40061f080330d6614f4a84832b02b1328631b863f19412c16a0f8e0889c33ffc8018413200110ee6528c9f190e324431c85990956461a15bc58304f610bcb4582b7096610ec24b858908d611a4338866d0606138458296452c4a1a6c1cb95ed06e25aa61b78b6aac4b5894b13c69b2bda0e7cb13564596e235ac6bf8d552a4e358a582c303160a5aa4b2896912c8a5abc641952719395abe2f395ed0c3e0e6c3f48a432d5b1ee4b55c4cd29915aa66228c412d43311c6289527899a53242a79221a442537a270c303056a036c06580d705120a1c04585f12a4e5a8427056a789d2143c20985c689c35a9c360838707721a4c1b0812109c15a9e91c83b8ad4b15342a18c74ad431acc0a0807900b65a6601b83332d13136c3495673988a31346248c47189616641f6863f22c9488e26692230ae158e657f836d1841578ea649223a44613a2aecc5e72ce617d29eac5a31be548a608a8360a43b136c0aa93eea15f16640e783ed215d437e1b88e249fd30fb49fa88089fcb04ac47e4a8580b20fe215bc5832d1609ec045842f089e00a4b44830906064c4c9d08465056e2a1434d83af1fd23f9490e4fe996e2578a542c44f0066008c0a283d5005209ec21794e12bb10ade22783d507c60ad4014808b26260c0c18482b70066008c0a283e123e209ec21796a10d360e1c1d794e10d261acc990866d0d823fa45428a7f2bda57fc80fc36319992a167f4869b150a48a41cb95ed13c93fa6b1092ef203e5a64b1c4fe5872e57b41b1836f16212a1634d8a850d363f947f495ed073e437c5054fe9950e35849ea812b0b323fa40c18f50a1bf0fb410690df2142170c86d56a184f610bcb509690ad470d8c668560f84da19d290ec69b243a0c7465a960f14a558160e79236a43b1a6cb20921d14fe57fa90ec69b2c0a2a0c5478a87099a1a7c2f3921d2991581634d839f2bda58125b8c36f06e22dc2b22d64514895766b288b052d225764b5195ed193a0dd458056a38736293c1ba8a04abb3311c7f295d8a03f1a6c9778dcf2c12407aaffcd552bda3542914cfe52d3257fc485890324524bba542cd672c1e2a12b50c96112ba5a7e2f3861f0fca5a763e594e8ad3704ac9e856999fca407a9eac69b073e04acaf693d51ac15a5e30484650ce95a565458d6b1ae635546b1812b2d2716641f6900ead2329fcb09568f8736545ab46d6391b9d4f962f393e50f6d5916b228c8cad170c1cb43968988ca4c84338568789665a1624b8670ad070dbc5b356818a9e13c2b3fc3711a152c166268b05194d59f61c893b8acf70dcc495567984a247a2b3bc30505891dd61cb8775078959d616f8298ace7500c30f5653aca6572ab31d6631bb559c62018600acb357b4b2c861cacdf0fb4902566d8f4a2044a6f4e09956238246fa8e03025618e42559024acd729dc3b3c31f0ecd59a631b9250accf57b49e28e44accb57b49e28dd89bff1a6caf6940d1bfe529c09593c5159937feaf693c51bfd598e1b88d50acc31a6c0959478acbf0dc45454cb986e232e2b2ec36319fd596e526839b189d596631b8c9aacaf1f8441686d0acab)))) (q (q (ReplayFast.packedGroup 6 0x28ec62683ef2756153caf687e50fd21e843cc84f10322117a8bcc6992aba45e4648555d8d3257b4b18854f191953feaf68a47191a31dc9e2c1cf246f167491b537587b6124c22452c9839e372a7b5c69b0dc5339664e8aa72c22329a61cc36319c911ae04b8583116e11ac16082c305f20c0cada8c2b01b6070c22781f727b130ae0bb9374953f070c0e3955d071923962cc92ca91af166496448c78b324b3245bc30708d60b02444c1c302ed221616082c3060608923b5c5e725811c7e2f394fe812f16447b58583012e1c7c13d842f0ed622146158c388ed7160c04b8f6b0e3e09ec2178a9f2bea57ac3b5471f80fe01f469388b71112235c46393c30e3e5722442c69b110a57b49e288e4910b0e7c1c88884abeb22c445995dd2c213dbe09593d69ed711941c5858323e2025c03f807d08d611a47b58f6f08263da244cc31f099e2262af9c1cf13c93f0e31f8fc2abd31aa42d192ccabcf154c4f255e181b60ee25b8cb711afd576e0e7890cab7b358c8cc8d5caae75884b054de78b3a379aa66c7e50f96539a9e7c6950d2e327254fd3cf27ca0c1c9dd968709762a7a9e7c0d901b64f3aa1fd0bf1c6d4f7e31f8e16a7b3008c11253bd86e2265a9dcc3712c0532ce1b38cb2a44b0dc46b052218d363874b118d64a15f0bfc162502d89b200da809c4f109d20d0c272500f86e2267a04bc591012d3fa60b18570983f59546244a6f86d6307a3b6cc9d215e325230fc6790d7d025e2c1827b085e025c3b68d27185657dc1cf839114de187c2f38a728c3f187c3f487b92d5616245384c2b985658b47f48d2704f610bca1685892be530ae7f495dd1a4e4f9413d842f2bea577c2f3861f0fd21ee42b88c2b02ca403c51d4c2b9856403eb5593bb096e57ca7f4cc31072a290a693d6332bb51db62c1809704f610bc9ef876b0eda349c34d95ed278a376456692251a6d349e34d827b085e57b49e28e1a8edb025c9ef827b1a4e1db434d966a8edb09ec217876c9a77156468fc6b30a651db63b6869b1a3e404c69a476d82ca4ee43b687b90ae24ef2693c583012e4f7c13d8d270d361d9a68ec36719c11dae34d827b085e34ecaf689db1fd23474550816527721dac3f095cb1ba93fa669d842f04f61a6caf689db099a3fa4539831f159217ac35396529fd310bc13d869b2bda04ac91284cd04f610bc69985eb0d4e18fc81695ca9a7b092c3014d3b84f610bc4ef8d3b1a3e2a940b293b90eda1ee49ec85891b9d34ee4ef93e504f610bc69d8d3d15ae3fa49dd965e9fd312dc5618fe924425aaa69ec42f0256489469e8d352cfe0c1c9dd9687096e118c2278d2d0066008c2cc83ed028a403a69dc4cd0d3609ec217943f0c1234ec50b8acb14ee2b4410683ed063e179435392750bf134ee266812b1a7648960b28571244a4ee269dcd3b1a6950fe9f2866f0cda0b5424593ce9a7718245908d3b041a17941f685f909de50363d287d4a7cb125c17093cea7bf025c2c18c3984f610bcafa8699102e1ec461c95ed2bc230d46418165148d30e661c8c87149605942b853cf853200d422753b1899a153cb5593e50f694646524839b189510ee21d8a42a31b0dc44d14fe98a9e27a2582c68d0d0e14ca563c63924a10ade34184ea825b041c2624097812e0adc2c191f1085e04b2562c39f072e2a3a553ca4f07363142096c27b0b1204b237ad3e7160a207219bcfe929bd04b6553869b231a04b434d86f5281a0e7c5638abf158a2acc9ef869f0bce13343f283370fb91bd637a9191279e153ca1693b0a7cb1e841a084eaa7634ec455a53cfa85a2af28c8c69b073e04acb3393e7103a153c582c67f279d1bd637a8b0515991bd634d839f0256599caf6854f0dea386a8c6c69b231a373c6f28dc5154a0e7c40b96310f6214fc2a494c91b7e0d9c26494cf19a146364f4918d1572549c56b518d8d360e7c85f91798a9e58c285fd0891c494266b5584cd0a9e4f42553d099154e256c85f91790a9e4ec4a168c82a2f350b464550bf9912326c857d3e52d5542666538c871922549c6364e098d3657b4af48a8695ab579c5454a9f889e00a4a224289a792065a0f2c5e52915025e04b84970916036c0658583056e10bc2c48469051207923bac54d0deb4f4cb5541e584f6079437a869b0eea29fcb3247758dea1dd434d8e09278a2a7a3bac69b2c9d07960f2827b21321a6c56a8de31b9e37145528d550b32073c85b90bf0cba1dd256ac27b2132588434d81e515aa38a45618e1120270fb409584cd1c474ff42774ad5ac421a6c56a90132112358c0e7854d1afb12ac91a4ad595aa35f472090af1c4542b629f93faa133591cb059691190e1a64844d1b12d550a2604b84970916036c0658583056e0a22816c7e50f421f4427784eb082a1802815d4fd2d5540963f8865ea00712ac32f4fc38b463f0a54ec6a70c721b3a144c58904f610bc54e8288954f3194637942d18cd2a76553869b025a1a6c801940d073e2a72801c69b153e50b49e2839f2d3e2ad254fcb051c362b34b5584cd0a9a5a6a096d665073e04b454f4fc98bce56f26ffc20d28412c1634d85e72bda187c1cf87e92d5a2aea553caa7191a5a7c6334aa7a0062a9ca16969f19052a9eb4f8c9a851311a4235858905120a1c8f8842f1f9254ec553869b048a2c147178e291b9e2b0c7088ceb0bca1a9c1cf84cd2ae5) (q (ReplayFast.packedGroup 6 0x1a647b583990b0a28727b5d5ed0b0a291a6a3c2872b8e09ec2178d471ed635246bf8c511aea2f1c2f383ef2756083ca0185f89ed70a1c6a395c720ee1a6413d842f1ed657ecb0255c7ab8e4904224803505260b5417086710afe1302b02cc131b665824721524181ba122c24b84e1248219b2afdc39b0d3209ec21795ed2bf615fcae28e26abf710bc13d839b0d3257b409581cf0aea57ecb0295c50d961c8c0cb808f180558161cd95ed06c633049f3832b0d6a178c34955fb981236b4365808f0e46065a7b5c6992aba0cf6af6833c9a8f0a1c13d95fb085e3dac34c9605073e581c5e18d471ae6582610793e9811e4fa2b03c6bb02fe10bc2bf9640ac0b2de46268c49074257b2afdc28706e20e6c217827b1ed61a64aae95ed0afe3232aaec6992c093dae35d817f0b7a153cafd955d073e3dac4cf55cd806200ccae656059712326462e83ef2c07023caffc8030f32117aafdc39b2beb153c34c9630910b014405342878b0616141438577071a0cc419588852bf657d41dc4885818e036c2248023014e2212afec5e729c52cb6103820d057e0c0c596557f8faa1f5c3ad87a52afe0d1a54fd4cf153e0ee2afdc0c901ba0be422482c10046029aafac30709c20afc1608051014e032407e8659277555fe34184eea9b3200c3d29680a94f03f4053549d8bea4f168d594dea6431e942785179a9aa117a6ffd3f52c5d36fe31f871e993f58d46364c438aca533a558c27927360b12548c3972b8913862459684850f09ec2c18585085e0a1c1838c9f09c22ac4548857f188618246df8d891b9e42b46ee4dbf8d3657b49d5839f0fca2a8c50787cb1bfd2a462c18ab109c20a1c64f8a911bca368e1d195fc95231a6c13d8585085e57b42f393ab073e1f945488c7b8f96538a558c4e1050e327c183827b0b0616142178c7b0afe0e8c6d18c430c1236fc5588ac315a242b625294d895630fbc34d839f156136fe66283651671368e34d95ed27560e7c3f287e90fc21f2c3cc882d22f2295454b86ab0c7e1b4263dc4e1050e327c183827b0b0616142178c7b1b462b5c1d195fa9b4713842c18585050e0c1c64f842f04f631ec6d183ef0d360e7c09583a30eaa42b467f831d10060d1c3cc8dbea15b1a6c1f7839f0256200c3d2855109e1368e6d98d5d87460d9c6624c7b8d3657b49d5839f0fca1fa43e5879922f22a6c30ec3a306ce2952270c287193e0c1c2c185850c3a375c6d48acb02560e8c67983671c8615fc8cd8e2909c21d643d2941f18f642b46fe44e1863a2b2c1cf8347040e0d941628b6727361824270461d993e1a6c13d8585085e1874550839f155d18761438c9f04f6160c2c2842f0746357430e839f121135766608da70d56357230ec69b085e18726aec27b0c7e595cae54c9f850e160c6ae8c9f085e09ec63693ab0fca1f2c2f394e318a5327e2c18da318ba0fbc2178c9f0bca17d43e687d523461e6422d9455093e4bbe31993baa2f30fbcad08dbf88be081c04682c49b4709ec217969e9ad718fca2a4d5d885e325c64c827b0c7e572c3f0882d28a9310e33a866f09164c82558c8030f32117c046949d0589187630e88030c661e649dd849f07d2116a19ecc992b8a325a143c27b0b064dd42c2842f18861a6c19e84d7050e29fcaff8ab12c223624401879906e2379469d8dcf07d657d2143cc4304f6160c2c2842f050e55cc1cb839f150e29f49d583ef0fca1fa43e587992b42117c103820d011a0b141818a0a850f0cf426b8c43050e09ec2c193750b0a10bc6ae8dbf2c221a6c7b58d3b07e605040f192ef2c062a646a38da307da35aa7b5d6111ed60fbc8bc812b15a945e634d93fc9ed736cc704c3711a8d357619e84d718860a1c13d858326ea16142178d5d1b7f14fc29d94cf2afd357634d8d5d1a760fcc0a081e329f626c437a8d73159638a41f48d6b839e3f826aecce50d364f9c401867f0f4a13ac0958e08867b310c34d827b0b0a10bc19e8a7f2bfe2ac4b088aa51b7e35742bf96091b9d357634d857f278a373a558c69b1bae2abeae28dd4867b310c34d827b0b0616142178aaf2ae60e5c1cf8a87150229f435485e72756132c3f287dd0f960cf4ad04aaf98861a6c13d85830b0a10bc2bf8aaf1aba58446b583ef1c462b0c2a08ab09c471a6c0958e230a9a37d26b5cd910a82368a6aecd5d2b8a37f42a08e289abb389c2a08dfa955f1a6c13d8aaf2c2245e40958f6b1aba529c6b55179956245e454c4f6bac221a6c09596031ed5519e18186749ed736447b58da2955f2abc6b98dfd1c522b2c7b5c1cf0b3a3daca334aaf8d3609ecb028abf0dc62abc2ce88290d521b4ab02c69b02561bd2711c4cb1c45580e1f793fda7fa13c2a7fc4cb28f133966b983711c85310e13d858326ea1614217969119ca15fc2ba8c430d6614cc29f94ff2ae658549d583ed0fd21e64b01839b12a1580e51e8a452beb129422d54ffad221a64a7f8c911496313462e81cf094a48d2a7fc6992bda200c62c94fb0f4a31ee1f484f0988731ecab9961527561f943d096a514820e6c61f92371885290651e8a41246f0fbc9bc4c7b8d3253fc6488a4b189a31ec0e78541246d53fe34c95ed1892323463b854129fd33962bf8ce4abb328f452395c987de57628bcc4cb07de51da672c42f0b06161413d8ce52d225574b479178aabb1a6461f8c49188e) (ReplayFast.packedGroup 6 0x5fc34c81910896113406e80db0916125c01a803302ee0cf4149881d242e1e8437a8671071a0c341e3831b068e164c2f0853f09d61334a01820f04122d5a37ac0db01ba05fc615433d83221134019844b092e122c06d80dd030e0e7c095817f0d3247c421793bb185609ecb08833d09c20c0c3f490012b8a1bd42a18dfa8fd35844b548d74867b10bc1cf817f0896122c24b93bb089a00cc06d80dd185609ecb0884e106060dcc1b88b2883131acc349418782fe0644217818708d60cf4afd83a10312388c5c3433d8322061c0bf846b2cb20644b29818782fe10bc225844d0916125c0198023028a061c9dd83a31ab9061e0bf844b0196113401180a707aa00cc06d80dd0d3210bc0c39615089a00cc22580db01ba10bc615827b067906261d087e90f7216240c44fe99fd20e32b32d1af2cbf058c18d838cacb30e845c256538d3210bcb29443b87de52720c4cb812d562e0a0c3c18704f630aa0c3c17f275658443f4843b07361ee42b88c3f030e06241f78f46aca7205c3d89652acab388c64296ab191d594e64196ab0b123232ae4c7e50f965082990c5e70d2e2df462983a1054d331613d93aa97d70e7c66246fb873e04acae48bea8c8704acabf944684ff4c843ea421187de1a6438f88012bda190c3e987972b42117c22d821104fe03a437d564f9c461f844168d6aac8f17ac31f9670ac8b127c91a56358aa6372a97cd2f90ce91ebe3e487af0f4a1aa4b1a56418b3a4b32b1ac4cb0b3a5a9ab19ce23149151de34c9476ac57179c2fb8ac10f9a1f64711561f8d3220043e9961eac4b304cb038aeeac47390cb039682ac270d9c4bc42b7856e0d1ab05c30d0ce106462c18190ac1348541e456078d6a5572b02c6990aa258c2affc1cf12b557ee34c8b78ab9b117ca6a85f8998b023cae64aa586c63312512c36319e50a1e3e994e6832316141438191144a28fc5138aa1154a574634d95b9873a4dfa512c287032228945f08d89011e31b42178dd70d360e74adc8802a9df0dc46d18d54944b06441438a24a6eb1f2c2fb4c7b80a202b2512c42f144a1a6c1cf88010fc2388c5ef937f1ba928965be8c6907421a5c38f863f18d50a9e63d881c832316141438191054e289422e4a979c462a5a512c2870b0a06441538699085e28941ce88010fc24dd46728e2315914dd61ce94ee944b1a645168a2524da0e5c51183a326ea287c41486ab0da218fc51755c786e22a1a9bac7cf29cd0a9e50e8a4b147a291c2ba842f054e292a8bcc68b0d853f6651e8a4719ca0a9e51e8a4707de179caec85f5054e45e2672c3ef0d32200c40e95ed0f321f2c22f82a52b41064614381912b8e4dd42178ce51a8f04ac1cf869926ea10bc5f58fd91a8d573e26584eaab9b1a641f795fe9a8f36a46d98d4707460cac35a92410892541e1f0950697d71a645e98c0518260fbc40187a509e213bc29f84c90996347c5f54ce58d7604ac1cf86992b92382404788030f320d9c22f83ef19e60e8c6724e099b52351c1d18e08ab9304ac1cf869917a630141f7880306ce1e945cf84f109de14fc2a284c9299e2faaae3c699085e31745c483a11fb3023c7ec54d99c46303a7b5c8010fc2388a0c8c191050e3daa920c0cb24813dae1cf8699085e200c3cc94d929de023c7b5555d8c121b0aa77c69910021f842178e2326fe369aa6cc39f28071a6440087e1085e500c2ba8e231805500e40087e1085e388c5e8537f841e1daa711c5eb0c7e18620c8c191050e10bc2bb838d0656357634c937f0bce35741f7926d07422dd43558e230c7e2e1a9bfcb85074251b464b526d8bce522a7ecc8030f323dae1f4845e9c4749b43684d5d8d322dec1d08b79ad3a2072391c3a107362de22bac3ef0bce1a64a454191850e06442ba87231aba16145524d5d84f610bc2c28a2715420e74b084aaf872e0e745dc47238b0a28fa2bac191050e09ec2ba869b073e2abc34d827b085e1c8a2bac42f050e09ec0c88574955f2f846c496091bad1c8e1cf9611155d15d65be83a12c250646143827b085e06442c285750b0a1c8c34c8d5d275658443f2839d0f962894a734d5d945a0e74ae28ac895171f2cad047238d3228f450e8a4707de4eac3f287e90f961e64ad0845f055a3daa2baca4b08bb28c454c8acb073a083c1f791dc832f0d9c50f419195160a1cae695cf2ba209ec0bf814508ba0644391812b073e1a649ba842f2c0a065c2bf85750746351c1f788030f4a13c429f8d1f1c45351e5e98cc5041e0c749bf472384f610bc095839f0d32200c9f387a50cfe13bc1f494ee832310bc83b8699085e0cf421783a1170a2dec9d583ef0afe15dc3f287e917061e843cc845f08b606240c88fd90b7e13c222ec27b085e351ca01812b073e1a64ae8842f032e15fc6ae83ef06ce0e8ca6c8cea832f30146d4808f0d96200c7a887230f32065c22e857f0b8638a2a01c12b073e09ec34c880327ce1e9433f855109d5351e6a3907797120e84aae4d47a0ee0e846a35077970a57245bd4d478d320cf2545c699050e09ec21795c71a8e2a2c83b8d7f2c0e314283bc69920ee0e5ca01858515ad500eaf68585159d41de83b8ca69517351c143827b085e500cafd960b0b0a2a2ab10c1292641582e34c9607ac0e0e742c28a22ac0f57b42c28a86abf7161451d54039a8e0a1c13d8371085e41dc2c28a4aa0ef))) (q (ReplayFast.packedGroup 6 0xc3414981771a76560c1c6868b0d8a14fc2b885e70bee1f343ea87d90f4a2a5c5208775099a2a4a2b8cab50f6e2b2222fc5710b22119421786850dea117c33692f9092e196222fc5e70d321824ac1962b0bee1f347f5845e8deb2914521902b2c651a1634c8a47157e2ad463f8a2c8ae31a64217844b089a122c24b9241006a008c1ea82270ae21a142f395b90dea0fbc2fa87cd0faa1f643cc8e2308b612945fd46f5979a1edc5e846858dea1a143db95c51806389c10484a50b3243b23dbc63f0d4e2dc441486d08df7061c34c8191085e1db4225844d01ba036c245849700664eec37d858b19c230ac13d969f150e2a4456446fb885e112c226848b092e0f549dd85710df6179c3db857507de0e5c2fa87cd0faa1f643cc8e2308b612946b447b78d321fa454f96ab1b421edc6a14a9fad3a1ed23f4cd411b321ede1cb8dbe8df71a6437a86850f6e389c37d8d668f6f133434c96ab0b321edc8d987e1072e388c6b846859c1a1a1470b46f59b2e367c6d385990d4e2dc441486cc8ae308442b887cd29d115c63d887d92ca908466468c591906325c2cc84a50c7e461a0cbc191042212dc0c38571032e1fa225bc48b096d065e2c4819688bf28a4adc8ab4832f10bc225844d01ba036c270803500660a4c0cb858b153628d422f8ace832f1a6454f858b07460f1c0cb85e1073a1bd254fc58b18552a4e5498a2908be2ad23f4c2110b1215c41088187085e162c7ec8a1c8ae308440c3819119ca1db4217844b089a037406d848b092e1384019830327760a6c1bf8d47153e15c41cb858b151d15c634c88030ae21fa254fca9f1c39351e34c858b185609ec6a383972c4e2a1a6a3d5ed2b8d3396108818703221db4217844b089a037406d848b092e00cc9dd858b19c330ac13d95d88ae309ec3dc857102c64dda5b8c5eb099a1a643d987e30ffa15c4b2995ca8df70e5c7b546db988e2e0c64783991ed51b3631f86a70d9d1a1631f83e9094a457221dc4cd28ed08460c38699032210bc10886fb08762dc467085e719ca133434296ab0ad6500c1ce83a30e3e205c67786cd063a1b6a342c5e70f72200c1ce83a317460c74355868499cb2fdc55e839d19ca16446ce4ce198120e746ae4b718d3210bc5b88ce12a4e56e41d18367173133866708cf3873a5812670c3a306ce2e5a64cc3ef27e92dc65b88a25074658fa5b8c3670746337221dc42f0876322c64a96ab0b321ee41d1882f245e30a221dc42f08762dc4afd8c992a4e16445224c9999022e042a78beb8bce537c40487cf0fc617dc15193aa96e31644523443b885e112c270830d07462dc42f3843b2a4e58e221dcc8118aa153c21d4b7196020db4611477587de0a1e14387a309d11bee1088699032210bc37d877516e22fac5e38d6f18ff0e748444beb97d628945968bbc944b1a645124beb8d3228946b34b71899a1a641cb83711aba179c38f9611102e09ec3d8856b0ae21b34b3247758eea2eec6b08b2d873a57ea3bac42f072e1a641b88bf726fe357237dc6fb2d421a643ba8b8d192a0e648444775899a1a6434f9527191a2e0c2f3839927ce205c8d7827b0f620c6c7f446fb8d3232046458c451702153c1cc963088bf0e7467242118322084418384e10896025e2358097298d08460c381910df61db414d837f085e117c3ba8d6f1c5a08446d2477585361a643ba8a9f2d561ed43db87b90f961f8440193ab072e09ec6a48b2d2b412a7e6ce82111ac91dd634c8d751c3a36b41cb948488bf0a6c1bf8775153e1334b2183711a86154422f4a9f9b2a357c7068211872e08423bac6990a9e1dd4512d3b121111dd691285e706e210ec6a046fb83221bec3b6c59108d51bee8f8842f0896113406e83e10df632746308c8b192a13343b6845f04f614fc54f8c7e8df7256c2a786fb0bce549c21d8c548df7549c641445f87de13a43d187d30f2e1f84ad0845f2756081c046827b0585061e5b881870322289434c842f193204ac1cf86fb0d760e8c6a385890eea2fac107881d102e485c3d88347063a33acb558ce097d710bcb1147759c52386421787748df732641cf812b0d3247c421790770b121bec6a38e0907460d9c5f58cf2a0ef1a6483b943f0d3242641079659903a485c3e583470d0217da83bd6591c85326634c842f190e2e2483b83a119313fae3d896aa896f12dc2254a2582fe061cab9819116e23facb2f9241089e00d40198023044e0514920844f07aa1aec09591f1085e4e8451296670d32083c40e8ff11fde485c3d083470d06105427556678256588e5f9877517f928965128d72a74349049d04a25ac462892b2fc699085e58146098e4317d642fc6d985891c6d42665f9909917f93fae0bf95730d3210bc64390771933205c3d896ab0b1232425b8c19102fe11ac22680330896037406d848b092e4eec61581872ae60f8c1f0842f1932597c27083031fd62dc2b2fc42f0322061c0bf846b0896122c24b93bb2ae6463464c56599c3242647144c998d32321c62e8c99099a0fbc40e881710021e843d8879709de15c40c2845eaca709ecb2f5615861a5a5aae2c671061a2d925bcc671061a1dac19ec20d15d9061e19e8187032216241cf812b0d322de434c842f102e1f647118e170eea389aa01cbf72d5630026aec6991c5a422470e4b2981f2029237ac53f2c610cf60c3839f0256) (q (ReplayFast.packedGroup 6 0x19b40538609044a122c24b842f0422065c2458497085e1bec38f93bb058609ecb088397073e2a242328a808e3f122c24b86972b7210bc920871f0eea2de237dcac1193e0e7c161827b2c2108461088e0b1b462a4c34d8e171b4e2b246fd839f256d065e68f81970b322a4c62d83eb0df51c7e34b863f15261c7c2cc859d073a2f9a705cdf11c4e3f0c7064e0981ba57826f3c39d178136fe1ce8bbc9b4716646f34d1f991e119463a4c9f8d2e2b041cf95b90e3e18fc5fd4ac1955a11945604bd1841e08345744b718aae347a0c8c0970b0e11ac0c8842f16e2322c64a85991526328a5b8c0970b1e11ac5a3844b092e122c5b893bb0d36113401980db01ba06442178c2b04f62b14b0892211b5a38b464f859917a12dc604b858f08d606446df842f1b462dc26dfc39f073a28d26d1c69b10021f84adc94d89b4316649174d99872e0e745e34b719c3a38b45b88e3e9b2f013c07d80a49873168c2cc8df891cb30e46b2419188d62d1c0c880971b2e161c2c7844b092e122c9dd842f2c9e2e1c5248c8f190a0e844724d97832211ac5a380971b2e163c2f3844d0066112c06d80dd0d2a10bc64f964f2321365e0c8895c9b2b16646b8c69f152d312e6258399170d357e5c18399188d3576ae1838c832311ac04b81910b1a112c245849707464eec34a8d5d06ce56e44994d5d86ce25d26a3c39f073a28b264bc37106ce25a20c8cc97012e10bc807858f06e206445444d438aa617dc69dd1ab0d7d33961078ae699c30caca764c978d2a11ac217817f073e325c2f38b470896113406e80db0066327e615827b27cd325e2358097168e112c226858702fe036c06e8033185609ec1cf8695085e590c1b88d611a8a16649f38bd18cfe46ca5a3c58d012d2a662d18df08edb56d4615446b8b02025a232c6a90bce18fc71184030fca1f4430041918d2a18fc0c8833f0e3d0646ae48e22830f1a54b1840978eda061c04b8c6d03222a642c8846b08ca0e8cb0a8cd106ca2d1a232cd552482113c1f083e308c92a660c3809718da37946d18187012e327a3b6c187012e36243b68be118da064422683d507c60f840118035089603746eb8227041e2a646f28a9f19a2377412283631aaa33cc5a383eb192d2a6604b818729de31b23b6c191030e025c22683e307c2112c24b848b18da4eec6aa83711bca119654f96a2812f1db454c8097030e2f442329615085e2faa232cbd10eda2a6404b8591030e064453f9241089e0f841f18a9f085e1194319869b0e3e407c6a8446588ca10bc670866c8edb1db454c4bd19532061c0c8842f0b1222da54cc097030e06442178bd119ca2a62679c609061a09ca672c44b092e122c9dd842f19ca19cc1868bea99cb112c24b848b277610bc670c60917d5325e11690c297d71a6c64b8e230fca1f843e58801073a2faa64bc69b1baa56e45ef4bd18322112c06e809701b611341f083e315a30ee454fc32b0d6a1a4a54ccc6918a631ac71183eb299922de54c8c64812f2a7c0c38ad1012e1a6c45b8bd11bb656e45f24c7f874a4dca5e8c8b7030e0e8c5e84beb97ba3f2457148b7ad1622da04bcad1153e061c217965118e231a404b858916fa319c2a98beb2c61025e183809695a32a7c0c38191085e112c245849715a231fc6ed93bb2ba22f9263fc48b092e4eec21783a315a22f461b38bd0980711647c44bd18d363334adc8b9296e316645494ad1a77631946349321147e162c54ccc670b322a6255cc20f17c92a7e0c389971572061c54f839715a21a6c217871f15ab18fc6f04ad186e22a7a263c4c729bd2b0e18182c49573061cb318a9f830e31a40c38a9f2ca210bc635863f0e3e162c53f4a9f830e319c0c88c650b3210bc54cca9318d52a5e1cc92cc9527388c93586cc952338dc70591991c49292e265828787da0a1a520d49b0fa928962668887899637ba391c723143a0e6451d47e9872e0e7c1ce8a228eeb0e7c51746f5873a200a25bd0ad181511761ce820f23b9065e62a8c81215a32120c3c1910eea11740cb818723e212dc9d085890746162c225844d149628c45658a99092e138401a802307aa083c1f7830d25da089c86c90e1218617fc56844b783221dd425b8197030e1db42c5844b1496125c27093bb06061bd23bac191032e11740c3842f0fd2221c2c8844b09161dd2443c69915862ae45258c7f14611dd68f8842f0896113406580db2482138401183d5061a1dd23f4c191032e11748f8842f0eda112c22680cb01b6122c270802307aa0c0c3bad2870d0a1dd41f687e90b4616648008df48fd345648a7841b1e191dd67148da90b32529237dc4a522b11a1670c8e111b3642b470f445d830e065c34286fb12c216242c5845c8df7065c34289ff0322258437d8097060659ea37dc4b70896125c9dd918c8deb55cc5658a99142e0fbc4434685832e0644342842f0eea1bd43f486fb1c6d1fa6a938cf317f91ede1f694768eeb2fcc6438e251c220e74afa46fb8d322894609839d217d1a160c881970df6025c18386848df7112c245849727761bea342c197030e164434246fb885e1bd437d964b0dea1a64b5587b9144a200c1cb8d7e8df7437c6b146f5990e329ca938c908d0b2b54525457187de51da22fc54d07da13a20cbc197030e06448f8842f0df6117c9d085890b16112c22680dd01b6138401a803307c2) (ReplayFast.packedGroup 6 0x163c2cc9099230e10c43ba8a93073225128c3d2251389426649c89a907323316266854d0f6d0ff62c289df0b0a164434b858f135a22dc1928cc5073220044de87d307fa5682662ccc50b0a164445b858f0d660c94a4d8bd8998b22dc19286970b0a585466289710d6a0ebc1a5834d00aa04cc0ad8361250a353613186c2998b1aac9bf92cc916f268c36a8591064a265445b858f132d22de2a68cc48dab16144cd42a98b22161415488b71a9a1b544a385990d2e0e6437186cb102e20a43a487b1245e426410787e704f658a437dc599071a058c37d509987320bb4ae38c5c8dab1b541cb90989a9b16142c882a9116e1a5c8c38b8117e60e5c6a651878d2e0bb41cc91871b36571e2549400a30f1a5c1cc8d4d8dc61fc431b9002916f3534b1f88b7134535366b195c7188922de36a839d21310aa62c885851a9a163c15488b7230e251a45bc3250d2e0e6436a881d0f4226d44e284cd07de22dc2775641886224e2b1ec4a9246935362c7963d1a9958fe5db8b47178558f64d191878b32461a36ac6970dc620a436a5629865625e236ac5990da90aa61548bd92c7a2fca154c697073226f440087d329d2277a14fc5e70cc20a7c15496292bf1461e31b9187200535366b18d4d2c7b18dcae45639a5ce37ac36ac6370da958ce41792e6aa7b54f42e44ded8b3216746f646fb8df615b2b18c6a90d56335ab15c69724d9589e31b95f8a657166499556238d521aac60e56158b3216744e55611acae57e264fcc9f06c60dbc48b55f98bce186a959c63f256557d63549640abe31d243eb55ed839616e2af1c20b122957661f6956eab9752fc331552f895654baae4c4ab29ba4092a44c8010bce5222ae3c69b177656e46b055c586c625c2920c1712481570e1168602ab7b35841cc8beeaa4f13bca0694e698db321c62e922518d953be6348c59244a320aa6cc69717920e7410792c0855b0fb42a686971702315425285c70f861f3c3ca86e32b420ab42304dbf9b7e40aaa64c3eb288e083c2c78bb8a94b0e7449b4d739a8a42246b94a8b95162072232d4a5189a15341f68465087552968448994a9371a5ca4d83ef29ce1f4c40083990b0a24faa4dc9ad02e235741c68201099251faa42c20723c5331621883ef2ade488c3d181630fc233141c6547f8a9a0a1aa1fc3631991382e1cb8e0aa8530f74208540b8d2e1daaa01c3ef2ade4f9ea0685faa7bb14dc29c84990b6d4f6e253845aa76305c493553a181b613029bfc399127d4dde1ba8b08a6e70db44b45321a11224e297cc4d90d254ade2cc84cd064a153c95b882b24914ade3d088b709d54a8609491d8a4d70c94920d1ff23c548b63d8856c9c3f151c4dd4c918a9a4f7490248b782520d3236dc8b71922319c64084310d321b6a45bc9591c3e31b421888b69c3f153470f522587d212942a6922d2add36fe3da87a12add30466df8b92972f1f243fc4ae7972e0d945734a91894a2fcc6088b9f181616643558a90a4431b8c3f895bb246946c61f49476a35f502c1c6519985da19828c6c6390cc1461e3f791a30da945661cc8c50a1bf18dc35586cea17f0fa49025099968e382a708cc5316fa3844620507786ce25c270fc4cd07d2129483b956f08621e7c70f93daa1131334218854d20ef0fa425284e908b61e5c3d1502b899a15b280fc6370cbd403e33d9476a0031334a3f4feb9b3231441cc8b8c99df15346774d4f8aa6353a7f4cfd9192a15346384fd98aa615446334fc98aa2332a7e1c37106e6246a7c4c9ed0a9a27227b5c36f125d300e60195f09bf3460c85d85c3231536e66dc854d2bf136e66dc85511bf136e66dc854b1ba537e62a18df89c470d9c4994e1f8b32321a708c3990ee9382e5bd8399187d37f62f586350c3537d635292469b7f18dc355920a9b230c946bfc1390699347e2a3895698e716742cc8c7297132e241cc8c4c8eeb10c43ba4af595ea0e6456d4d1d92b615244ab4ce1818603340f393889973152c4e6433186620ccc01b4c9f92d20d9448d4c0398060ef464b836312f9300e64b89a697cf25cc1b1899c96f30e5c6df4b7186ce25ca5a3c43128592b4602f92a09583167435492a8952318e49054a818c72197a3dcc49b08211dd640b87b10b32532437dc67b25991a162a9963088d71334af143e38806558a0cbc8170d4e18e42ce942883230b349324097812e161c0c8896108d62d1c22683e307c2112c24b848b23e2064404b842f0d36065c9dd86fb0eea1ee45b8858f2ae61a1454091b123311ee6225849709164eec34d844d07c610bc6bf8397102e1ec45488ce12cb91dd606d80dd15a238da37dc46b168e112c24b848b032e4eec0c8964908d6112c24b848b277611341f18191012e10bc37d839713451bee9dd869b102e0dc43d895bd19c232e225bd15922da105c79341978d3611ac5a3844d07c2008c01a844b0916032c8f88191012e10bc0548227032e1dd437d8b710d0a2a048cc87b910060e7460284b717a52a066c88dfd215a380a3bace111c6e2ff47148b71041e37d471785a30806439a37dce251826390c6d9820f08ba166460190ec832f06442358197074658f41d186fb0e3f0e744a346fb8d361a7c96685991a3911961cb839d178508468d192e6832f46340c8c0970b0e064404b846b23e21634225844d0196122c24b803500460f841ea8b710b1e))))) (q (q (q (ReplayFast.packedGroup 6 0xab62c2819917b2276c95b89c085532f640cc82a917b206642c2856f1afe2f640cc8585055a15be2b7869506e22e146ca8c828adf1a545df8c491ac20e7446b42ad855a15bc34a8d710b32276a2b7cbdd256e2fba156cd51256e3582154c32b064a4ee460f4199855a0aa40cc832512b50ab65ec82a903320cac5b842a983320ab42b782a90656584a154c2ad055227fa3bac79308690ab6156856f97b2154c2c28bd903320c945c48bf4855b06645ec832b1822388a151c61929fa15ba0ccc775055a066415183a316e11dd6156819906e20a8c4ce42ad85461ec20ccc2a313d20664151895a83331dd415182ad074625041a5834d23fe06643b58925279a2f2c4f5476b86da25ca156c2a30d2e0d2c10382ad0ed51dd615182a90eea325262ac05907ee313601a82228a234ba428847759afe1dd2341c6830ad930462f3869f18210a8e5ec855305462f64614c59917eb2094a6f42a397ea2f64151858512b20e8c83b4c11841e350a5fac2a3055216149928bf5041e16145ec869f06e2358c2f38d4297eb0a8c5f9c58512b12f662c78774952316144f142a39afe1dd454892b724820a8c4ef4ba39aca0e645fb4b2d842a087401b42a38a9e0a8a54bcb2706d62c32548c9c5152249043ba83a3137a25b42cc836d123e0d2c10391ff069a3f440cc87cd279a468c86f89c6952349043ba869f0d2a2a446e28d5517c2166454b4a918eea154c151c69f05451dd615489f505521dd46008bd9192a083c1ce8e372c3e2a423bacbd905522a4434b8775165a2e3460985e7055216145fb84cd0b320e8c5d1831d0d5651f49174b2d8eea2a445ec82a90d2e16145968ca71c4a0e742cc86e310520e8c9178cfe965b0e8c59682a91852322c2cc922f10521e7caeb95d88eeb0aa44a582a913fe1a5c1548a9117b22fcc2c287750b2256e463047758d2e1dd4545820f19152fce6cc915897b31ec415489ff05522a441928bd923c6081c8ff816320021ed43e595a117d716444dc4bd985524ec44f14bcf87de09fcad04bcb8c6e0a7a5ddc59913c529be5dd837114dd2eee6598c4491cb239464542a3a90a22da14fc697053e1b8c40b876b0fe21f64330829d2bf10a7e14f87f10f9e1f8c7e882a32bf12de6a6695f895cf0dac4cb4a9185522722545c697151522de35f91ab1fa11ec615489ec88cb52843f742a988ca0aa44f2446588ca0aa44f44465855211944a087b112b6083ca05482f8d2e4b023d8c39d12b51c7e2ab86c68b972de46af42ad933a0e644a042a9855227c41548465055a16142e5869b13b61dd42c889b08b97320c2cc85ca85530ab415483a30b0a1c7c3d8869707461b8c41489df0b3248bc4bc47b18d2e20743d885990eea20bc2c8896a8f631ec4107893e8f63179c9ba471f88ca25842c2869708ca0ab42c788010fa61c7c3ba926d07da1ec2417c6e3105248ba3d8c59118a51c7ea748c648df7083467242ad88ca161415687b10b3220bc2e5c5910b1e53ba156c5850552172c35983a3055a164437d858f2aba0e7445b85990e3e2f849128bd28e3f0e7499085e729b210c45f546fb873a11941d1858f0df61c7c5488bd2916f0e74573471f8b320e7438f8be30956304237dc8b70df62f6495995c8972b1534a9742ad8b0a11942c88b890b1e31b44aa871f05592e262cc895895271e2c3ea471f899a51fa2e5c5cb0e3e2574417c39d12851ec6641839d17dd1c7e15483a3064a49ac1a6816302e204e44ed8da32c621b4c41487b320564bdc6dd45cb855216142d885cb08ca164438f8599074620bc1ce87b1012e2a4c1068b89172a2b943558bba971316643548bbb12252a4e2cc8a9317962e5421886ab21d22eec1104a938b321aa45dd82212c8243a2417c3a30b32588c4178a93177624541058930905f0e8cb118599105e025c5dd822117112eee9e68609039a1b2429f8b9fa82a1b4a5c4d0e90862254a38fc71f12c11ec61d187b1067e2a4e65096230b321b3c41487e32bf20a8c49847b18b320e8c417839d12922a4c5ca86ab0f612a4e35487b0905f16641d1962312c61ec631b86cf0db74b147e845cb8b0a0aa423286db116e1ec437d85910b960e7449f45cb9702315464286cd152618fc414882f0f9e1f8c3e490712bf22bf415193cd288e073422985ca954b150491b48b7990e0e745f947b18db618dcb1c882d0dca400a37dcc89073a2fd236dd32b073a31ca232c32507fb49ac0cf834c855316142c882a907fa276c2c789b108ca1a644e044658eea27c21fed5bd07fa0e645e78c050b1e42245ee43fd8b1e35cc6a842a98b221aec34b82a907fa1b6c2328b890dc6200441487d30b3248bc37d877513fa25845e68b9f2c4a0fac10685fa8df71a5c40b87b10d961d245dd8db118ba2f4c552832b2c0e1bec59c827b116d2eee49c86970b1e56e434b8cc51c212e26705839707322e242cc843115262e1a232c59107fa1b6c34b8bbb08ca1dd44d144658b1e119469f4bbb8b220ff436d94a51776166462684311526312a5ddcbb7073a30fa45bc20f05d60aba36dc585127e16142c883fd116e2eec34b839910021f4c36d8c87179b083c1f585fa8db716142c883fd116e2eec2c78697073220043e989bd2b42083c36d4bbb9b362f34ae88c54916f1a5c6228d411ac62eec1ce820f10021f4cad094c887fb1a5c2c888b707fa) (q (ReplayFast.packedGroup 6 0x4d8e0af815d018e4d8ab5bc221250a5ad6191805506990046008801723415ace4cc81cf12055ac6244847d0b8d1b3e97082708c7718ec2cf86cead5f04540ae56ad85ca090ab55c059044d45e68bc834aad530c94349566d89961514b3684eaa5831a5c923867925815a9e09c91d8ad4b081c9c156a38d221a2c29b4d999b32252a62ec63718ba3f42b50c4a707d652fe32f94bf0be95a7e0de80ff03c15a76345834aad370fb42a8968b9a7617eaacbc6392b2e50829d1d3a30c015a16270864b0c5159ce325862aaad71f7c416548985fe55f2a0bd561271b4b14a1047e18bce1f4c3f096730bed4d3602c8f9aa52f1a5ca44517f890211ec244917e868b1f3c3cf86e30bf60d142774533a73e1234299470986aa4e32098c70f0e1204c2388c10300ca072c388429581120b7406f4203852a0a441018628a4930474ab544678916119cad780a700460144abe8448a34b06dc9a64fcb8606089a3e0c79f0f09052e3e0814b0d76158a3e0cfcb10d1052e06b80d30b7221a40a587c11f975a2c43d47c190be019c03580690a925a143e09171222a41947e591a5252d052e012801b0296050a285c0e3007649da0a5c85f0b02237438980d701a616e443d802500365a6c42086a910d21524034911500ce419403591710a1649243e09417035e0dc41b9814b000a4b62a0bc8690a92505ab4dc17f02795a5e1b58846ad231674434567d8c5609ecb3e568f885e18a2b40d6812d222fd4b47568190d25a3cb40854910bd5a560b292f6ad270c7c1c88382ad235a04b428868a34b17fc8d25249a4920d54288568f90f65a04b46c8692d175a143895689882e456a46ec8690b3a166446e5687878e09dab42c59d10bd5a06359968110f55a0e09584f0ad035a0442048258b322092b40c6b72cff0d9c42355318d6e54c2a62c6e5298959ee03480672cf31a3c3438360acef506c30246e78dce1afab39d5f9040e09ec15f5667860e19ba562c0a705892a9e5628aa6a83b1a9ca0e5433859a50ca984c35526111fa635996668e471fa439153e58c4a4f92aeec3972bb94f3e34d93ce8eff017c3bf52af8bfe51849578234ace31a5c371566b80ae480c09f56678ab21b1ab32c2190695598e194834cacbf0e54371565d8432478ab2bc1cf0b9159564aa8373123d594e04d9676aca35564797564f82aa14e4a3f8536ac9749b49bf484586e2211207bc0f7015159260ed93cc90db154c4365643847208126afc69f1abd590626684ee9c2b07641e44cef9f9233ba6f7c30d256607649e64c39987237bc70a563f837a06a2b1cc52107b958c606280d7098158a626c83e4a5f31adc97c549ba1de3cbc12691169f87319cab78c809ed73f0c7b550778b3a48f27e1d49b1f8641dab12d3731235588e32696130ce10abe13e82aeab43154c57f511f8862593a86ac40b0b6e14f2866c08701120e327cdc08b2b413e1e7c3911f1f420a9486a4f879f0e0a741558f9a9f0f3e1c15090ccac3f123c2dc561585aa0a52a75c4d729d5584e16a82db0c5557c616a8290abdf18cc92853a1818e4e820e0c1c102b557660fa8296aba316dca6755c7838204740ac55b9838605f2ad0c3d5006d556e1ce8391175554be06e8290a9fb043c0a654ef860e0b12a6cc4b30ce153361839675057d0a0630b8280a9930f8422354a586c2071c0ad4fc98aa63f223dbc0c70f6d5286171823ea9373f0c4a8548585ce1962a3fc499081551f634d946c9cff143473f5139864653aa6e4ceff226a105c89c4887a7164e1433942ad855a221c6e452b38cea4acc337543f87a64caa65cc553197150561b093b982421a4a9d8c0c9018e0eda9bfc6b72d114dee317864d05214dd60998036a6570c9c1948036a4db0cb49364e2381aa388a992d5150ce14c8606d840aa58f149428d8692a56f37147c452b389221302936c32f006d49ae24784c0a4830b9411f523180c2556a916c4a50b9937be2ce8deea44b13043384d4b9a96269a8c3c6b709b60cbc34951598a9a151c63150e9899e168c91d4d6f9fd20dc46b750df8a9625ba677ccef19a935be6a78d570a9a35ba6a7c5511a9d42664ac85a312ad4226b0a89d90b46273270fc54d1c3d2d2e2ce859916953dae4b28f6b134d41de1ba8914a093269c815c97d06d224ba812c36b06ea245a0abc15727dd35966b285991add400e08c811b0d253ef60f381a89c6f16649124e2381a60eda708c9970a8626626a5cd4b0a8a2662705c3ed08b936566ca89c49b8b154449d4dc38aa227126d8c54b0aa226ea6cdd43f18c536662a8854b17ad352e2a58d4a9b2b150c4e94d7f9392150c4eb4d73a09a3a5c20d90489ae325f41b2892e9ac714e49bd8532992f325caf74d618b1606626afc6a90d4e381a6aac0c9018e0ee26a1cc0f041e328a6a0c68b0d8934fe5ea8cff841e3182672c3d30819331613b91fb04e532ce16c83b8994f1a8c9234c87965a0d2a636c6352ce1319660a820f195131763e79024983f0fac6294c11a45a205a5f7d5f105652f6635485a3099e3ef436747b7819616ea25cc4cb0f6d12c69639560855b13342678dc2853f18d414f42a9897212c406f4199833227940cc82a917b20cac19287b085530aa41d182ad17b206643d842ad9afe0ab25c4c549139d235e0fa9230855b0aa41d18bd903320ab43d8c97506ce25722b7c3671905) (ReplayFast.packedGroup 6 0x11de0318477010603cc20984192ec23d1c7a78f5100f63d14bb197650f1a5d12bb2c1ab035e06b479c8f3b0a3e04740ad5745a8623d24bae8f3d0e965d14badd51d2eb55d16bb182472e8a3d541e182f30cb64d7abb0c0831ea6104c7a3807b1e8a5d8cbae8f3d01e611e403181b10f1a5d840659576aec70b1c16482cb1e863d040fd8267047d5d86bae8f3d08263d1c7a9807b1e8a0134079874b00ee091c13397451e823d541e182cb05e6196c9a5574b81965cc620995771e8d56061e181d2aa4b058479c40af84aa02baa86c4852e963d42057c0af1e82543420e8e60aa1b10647a684151e8e46f4388c2671ea502be16583552a4a56b47aa87370e624794375950d2e62053c0a88f3b1e7a001405781b7010e01bc7a8975d1cc20b9c3888f4c83774ccc0dd8f44aa4b0b3424397510bfe0d5411a87370e7647943c19525029d4cce137958a8f0306f4ac041bb81fe06ec8dc92872e8a3d320ddc0ff2aee3d1c0dd804b1e7e09247a0826700f1092612483cd0bfe1e0493895208bab55d47a241bb8a06175479c80ff0376056c00f91b9250e3d34ba2826f1e89175628180ff0a1214347a78f510baa4cccbafc58f0ab95d7620d84131cc24cec7a35745ae8a0f8620d8e6085e30a7412482f0812f0a3404b849507c15d6e2098f46aeb34a3479d5757879e5cbc7a355538102554abaac1ab036206bc7a88f39091e174c28f85b8aea702040418f431e96122ca225751849209447a98f3f1cc25d3c99e8f4cae9f3d4c20d91f91cc15d3624782e71ea6199432b574b88fe11e47a58f4d01161c42231c4631e8d5d269848f38a49306bc0d68f391e761644924574784ae3cfaba2c2cd0cba091c07a826704da3d0479f85ff2a42104c39a8f470e9e4cec17983c31e795d0e0e3815f02b2147c00f8f4f083210747a691b91cc15d0603a824b1e7d0f362ff83cd090e101298cd3190a795cfeb9f8f0b0836455ab9fc413082e3c927c4cf892dfb1544b7e573d869647647fec055027d14ae7f78ffd053a3ffa28cc5210a321a4a293c5270a564932b9cd73904855cee07581d0ae73194413c45318a621a4ab9bc6b70a6d5cd649d88f5025624c2ad3d5a712fe0e5c4a757339372254c1b88994a03b4bac8054457ae66407422b8f4cae6711642298f4aab33566471f5731835e14240a8572f809a4a1ab96d47528e60b0ab95c303061201e2b94c3d507f15c9e86482591dd5584e0e1838ca7a31a3c311958c8ad713349e8856aa793249448d81cf11e505d609181749faf584c326866e9f971b242e795390b6216042ae48ad8836104c78748a58b060fca451c8a5115a0e4c45148539f96214c83a4f7989521732464c4cb0a8a13aa445c085010e06a444588c91ef13dc67b88fd6914b0e441ce88a49f97021404482c290a700740168fcb04491d0607a8740908b21144294193a792064ab92ceef292d5c8eb898828a0eb021404482c0a0db033c06683b69f9b1ad436348b5916a3f327edcf7520da06147ed4fd58bb219d2737c1851eed39b683a8fd49cd339b4b918e69053a39bab91c2a1054a3b22b90c0d1019a145c2dc571f8afe16e29fbc32b21993a967528e949ddb022c044862e9db73b6c30b8eec8aab13442aa85389ddf022404393f6919322a4477827d119139b67368ec705563bbab8ec4d70af95c6e146957d2e330b0c07d80a6ae2f478c9f88055051d5c56a3a957b0c555c4e1d086e2ae230fbca73570f8b8606c40e956ef8c6e5bbab86c99f06e225728d5d1ab28414a4612c9290ae170fb44ae5709a90a19c2b83c10f029d4d6657f8c8d04162e0a5e8c05926b20fe2104cbd117f208245ad570584162df2b81c55112a95c061b98924adff0dcc49354bd86820d0ca5e56fd8aa626fab7dd2750be95be61cf8aa8adef376c2a68e2cac6b1544b1a56f592ca083c4fa56f38a9e279ab78c957120604ac4dd526381ea498a151c43105450e1618f827d07095bbe3558395290d1b6e36d940e851f0a341478222ab871abcae156edad5a56dc337430186020b12b75c2e90fc15ba61719259047a07f41a556e78a3a10222bcc2e32a210f861f08579089d5b961b081c7282a53b40ad42af87260abab71d3f52c35438e768841d21c54d460109350adc3013c05656df96e2256a89bc421226d592eb258036ab97096412d95cb0bf537fe1f48dfea993135ca645035836606b40da9034adbb017402f80631d3114460d981ad1d2103de35485110da5011e02380f69a7753a42a88d3aa4374de4265921aadb70c841c056d98d321a6c4aa430f861e08fab6bc6390d4e482ab6ac8fd12220dac47c4f65831606047b256d3a41e4fc411356d185c20a62839c48d081d3f9e30486c89fbb1a643714f7b839216ea7b4cf69030a06047bd4f699ed2062c8394fd59faa3d227e7cfcf1e813f5e7a78fd703063f9a7eacfe303063f527e7cfcf03063f72b67cf47082a3d2283dc18b030a41ea5cdd6cf184608245cd56cf841a082c5ba56c7807e5b1ab66c11302995b2e1008290ad93080490752a7a54e0bbab63c25700dd5b1606380db09855b0e1b389629ecf020403f8f66a4c70b3493194328e8307bc14e8740ad8304041e452f3835e4bcc93956bf81020b2414e9264ad7b0b2417956bb820601e2b5cc95b0b3a255a16ec1fb05ba08f2038c11500e205620e0c11d0381))) (q (ReplayFast.packedGroup 6 0x12747a8801907764e1c1db829906a60cbc79e83bd0c46170ca0a835f25e63ce200cc2d31eaa125c7a5849b1e920f4424e8f51004a4c5c7a682cf1e860b2c7a280bf017202dc0868033003e00ac1bf833107163cec2b4950f0e321c743c984390c2a555479f81ed003200fc9a2d7611cc14c5e1698f5503f6124498b41ff892e1884a2e41fda68a07f40ff85191e9e00d4010840b019610947308267250d4d1601a840ca66710947a752cf821254a2940c3bd26760f1c79e81b125024cca140c2d1050146f6b988f4900e63cf42478103237a3d3cbb285d3098a3d4c99e866b1e7e3d1412a80731e7a19ac7a280f10cca3d541668487267a3cfc32d810300c601940fd93451e820a547a18081053a4b3a9a2c66b1e8a19947aa933d1e7e040cbb751bd9ea65cc47a491bd1e8a01ecba651bda67a3cfc081848f2e623d24b6791bd048e099c7a093452edf01cc79e81ed00ca07eca8f87350e9e4a2694494451e855b3eb9896ceae9b10547a35731a8fe008c8dc83d31e8e3d34a18841f1e9d4d16ba68f54a60701cc79e8f39035e5dca0fdc1fb1cc24c0c7a480db018e4724011840a83f707ec7a693031e92036c2da533b81de03cc99d530383f63d341f081fb1e9a031cb9841fb9ea64c0c73080731e7a07ec7a0976f1e8a0b2c0789344aedf036c063866b098a1624b62534583963d44bc8934500fe5dbabc8c4852f263d229a2c1fb1e8201840d580c123ca071c79c9345038651029a2c1fb1e8206ac9a2530383f63d040e381c31e723cec98191e526b94c0e7a981cb1ea2070c0de8f3d01d64c0c7a497931e7601fc0fd8f4100c206ac37793051e7e5e440605793891212047aa97931e955e460fd8f4101b20b3c1659790a607070c79d807f037a3cf407581cb1ea2071c79c94411ea607ec7a081ab01b212142869567246239fc8f28f45059e1bbc7a1930526063cfabc9c3db27095e467a18f4526070ad4981578f8cd21312bc6c2010531559606d80c7098950de07880ed26773cf40398e6083f707ec38694371e924cec06d80d9048a00d420554378356071c0e181cb1e725104ab28f5083f71bac0fd94371cc14a26164829d251107ee0fd8f5304ca098c7a28f3f2f1703b4b63533b83f64cecbb3c2631ea54cee0fd8f3f267606eabacc2651ea55d2e7a391bf1e914ceea1b8e61007e0d4c99d80ed00de1bac38681c703865d6479c54378e2207ea283c40f1e9107ee0e3978b2e963ce499d81ab01b23984a1b80eb03f6141c0a891e50dde01bcb73c03f1ea6519479f5437837a3cf20fdce61267603aca1b8f552ece07cc79f803f00de1bac38681ab038607eca20814ca86f398407581ab2dce5d2cbc68003000a00fc36e8f3f059a0b447a294371e855e3699d80eb2e9649dcbb7c1c31e75141e7a785072edd4cee99d82472f17031c03c533b81b239847a9946526755dbe0e58f50aecf036411f56e7890e12242418f491ea25b9c7a5574b86a60364121570fa53a0204a3a8f42ab1f0ad418a5439a6fe1042a1bd257075e51328e9d1d31e8d50d69438e6083f707ec7a181f31e7e140c01a802d004e1ee47a4850d0a123d447a7849d0dee072cbc194632ece042a99dc2591e7d4cce077970ea547106c7a445b58b6a07162108f4683773d4c1328f4481eb06ec0398f3d035e07147a092a30e6e47940a892730a06143407a9440a54707b4a8f95ad1eaa0b1c16584912ede3d120e2c71105c6040ca1a41bb848e092c12a8f411e8a0b8c080943481eb3d440e285d32c3d02be28480ae80e73d4c07a80731e9103d607f80f51e82099cbb88023250d054e01191c880e706ec7aa81531e8201cc248974b1e99054e07f81530e224a1a8e2d75d1e99054e3888021294103d607a807381fe01940de81531e9206ec7aa82e700e5054e03280ff29c23d0c8e28f3f2b1609bc7a282cf03da091c11581bd02a608c439992bd287247b47aa86170b3750247a540f581ea3d04133943681eb124c246849908ea019407f81bd23da3d5407a93331e8903d616980ff238a3cfc0f6822b00c23d2c0418f511e9a093c07a865d26763d1c975815304621ccc39d87350f1e1e6c958958f0b3647328f6c2e7270a126c01780de82a70d4c07f8f4106aa4a8c79c400f801a003c0a942f18cba03d416382e305be3d047a1974f2ea23cfc95691ed05e15e268e48e60af0b0d6c79c53b9823e4ee20f7c1ef059e0934119578381c2040473081051e7a5e0c7a081af007e032c06497891e925e1411f8245048e0d4c03786eb0e1a05441ab835d0a0650a2bc4c1011cc20424bc3c41b1e995e1601a80cb08155e0e0d782cf26595e060ac8f38aef7122c7a696bd9ea6099c1f055258a061434a92430f821a00cc01880870a060b8c034823f048a091c1a9977b1e86053c38a86df270a3d2490e86f726be038432d830f1e8a5af4bbfcf3d2efb5d747da577b83860d5c17181fb07160a6431194eb26fe05f2bbcc70d23360d4c1ad81511e715c7e0e5971f0b755dde9968f40aeeb185414c57738a060b4cbb98f53267a56cc79f57738e6e47941aa8150aee350dc205576f8cae199c7a9576d80ca040406f576b86a60d6c9468f38aed3106c20e8f4d0ba63d3a98bc2cb059e3d1498b8f42aecf12442e985b8a87b0f5ca1e574580d25b1c0378f3f007207cc020803707ae3d1ab5ec3c32d79) (q (ReplayFast.packedGroup 6 0x3d44172824501be0cbc09384df09b61eda381c0171e7206cc03f8019021a1b72324c48d1e99188600b83551e7114c616c82df1e8a3d0ca1b82512aa510de1298f4086bf00940159370824300cc205812106a6005c79c803101ba0914142c3551e81048609084991ea2005c79c8475036e12347a6933b021a00642498f4b01061b720ffcf510a3a4cca04bc49909263d442b48f4a802f025c00b816785ce3d5200bc097002e0b647a24017812e005c1718f40802f025c064801f002e02de12382512869005ea1b80b71ea2122400b415f85be3d0a08ed4370bfe234c79f974f0e063d3200bc16700c2047479d807f00324ac43be870524e207ec0ff8f490bfe547c8cf801706a61014281815e83ff025c06e8120816f00cc0ff847d090e3d3405b8f4883ff0184a1b8167012e047479d807f003200cc382927101ba0b7c7a181f12a3e4d6c7a44167812e0374064811d1e7600cc0da81ad1ea23cf40398e6126b63d2420d841d2ed23d347a7926b0a3e160c7bd40b78a5a46d204bc097016e3d24090c033081502de0908f550a6200ac01281fb012e037c07080b71e82018408e8f3b00fe006408685ff090e5df479e81ad01821c648cf93a923421c6c7a88353002e10142d1938102d90486298802b004a07ec04b80df01c202dc7a08061023a3cec03f8121023e0064019871d0c2a10dc7a5835f03fe1a4c31193d11e860d4c0aa81f124ce1ccc39a92bd0f1e4ac414281670c910d7e04b86570cb607ec08e811f02421c7421b8f4b0a6200ac01280df01c23cec00c810d06be0eec1dc837f077a48547a282f30e9a1c5ca878f510a5e5c7a21bc6210c4a10dc349471d812e521238cc07f233e0d4cba146498c2a10e43dc83d11e9114c604b80330a62102c7a44531805607ec04b80b71e825d447a2976d097910de1af958c812f02dc7a08437012e14c47a440b981723d3204bc437048e02dc7a08649012e3d0c23a80cb00c2047479d807f00321264249849b1ea23d2c7aa81b50ad21c1c3c988232eae12f61298e60886f02dc7a08649012e3d0c23a8061023a3cec03f8019097a3d2424c849309363d447a58f55036a15a430b87070f2610da25ec7191e9a007c25e47198c92025c7a18475019602dc7a0811d1e760064015848d25ba123c7a48f551ea217fc0da95528c9302dc08e812126760c3c7a6848f091615f4324470f883a3d3a324cf3b26763d342458f4b091e3d442b48f551e824cec7a6848d1e9217fc4ee4531aea23d1412997411cc1025e08e8f3b012e06d40d68f511e7a126424791c51e91025e00f80970926122c7a48f4d097b032c2984097823a3cec03f801908ea02dc7a0806101821c6c3838793012e032c086801f00623d2c25e829906fe543c7a88499091e3d247a6853188365e2225ecf4b1eaa11d403f801900c21c1c3c987050f7a185421b85691ea212642478f491e9a17fc1e88649094e10d221bc4750066007c21c8437079e11441fb8f46812f11d408680310936127424b8f491ea23d2c2b4950f07a2025a0ffc4bd1ea212142408f491e961ee40ff8530897b07ec3878f4908f23d3425e847f1e9512f632b84bb097a5404349852f0b711c3e29687b8861f009401581fb01c24cec06f84911e9903d603a8e60816f0d6c05b40afaeba3cf204bc43906fe5dd200cc2c700620064122832f06a61c647aa830f1e92025c30a8019017e02c41638033003e00940158031047e091cbac8f4505923d0c311862506b60d743498f4b1e72467409283d11e761c7473082611e7e5dac057870f1e9e1e3c07a83f9086a4bac7a6471dadce49da38cc019058e00c416686559e8a1906bac823e876b00fc93b430f812e00641878f4b0c820ed47aa4641806600c4ae98621065e19021dac02b058e00940fd830f1e96124c06f801900620b347a283b5047a0c2c6aa43b5861e3d2c249809705a23d0c3138033065e50e2187c097003210bc1da832f06b60c3c7aa82cd1e8a18a4abd8f52861f3ce401987b909b60c3c0934641a6fe1ee22d3c38b1e750ed600c82c7016f00c4122409780320b1c01880b71eaa0b347a280972eb208f204bc019016e3d541688f432c020e2c79d80330056009400f833106fe04340fd835306b63ce409384df012e3d241da91f11ea23d2ca87871925364a3204bc0330056009400f8019016e3d541688f432c020cc41c5835b024e137c1d182cd1e8a483415a834f058e169c7a5844f012e032cbbd83188b4f00cc0158025003e006405b8f5505a23d0cb00833107160d6c09384db09be00c48ce8f3906a63cec1668f45058e04340fd85a71ea216c494785891e9a104c9018f468b4f15a428691e70c8237aa05bc0b70922126c24e84971e9a3d2405ccf511e96106c9a240b7858e196200cc2c7004a00ac01881fb1e820b4c16582cf1eaa3d147a18019016e0a4c9898654816f3d041678f43016e0e2c019802b004a007c198801905a63d54018862301723d44b8f84db2d3214bc09340b99e820b3c7a182d31eaa18947a58615016e0e2c79d837f05963d140158019004a514c79e93171e9a02fc05d810d0066170c2b4950f0e3a1e4c3b884390b4e0f4428187b91e9102de7a082cb1e8a07ec01582c70032009406f82cf1e8600c49078305279500660128f41262e3d341678f4305963d141698f5501620b1c086803103f6) (ReplayFast.packedGroup 6 0x12349678f4504aa0bc439686df25110d7e0318f4d1e9246e4026974c85e350dcac042e580e63cf40d891bd1ea1018e0af80731e7a003c0fd8063036206b47a88f3b0a5a14bc7a484771e961254924857b088e05f41c4950880c7018c2ea415f801e07ec0ad406382be5d8c0398f3d00c63d241e18f3d2676127c00781fb02b6148c2968f510bc211ec435886724fd018e0398f3d08ee3d2c00784131e8e01940268f9b08f2018c99d81fb078610647a791f92a3a056c79f82470a4a146cb5f82011e85057e0398f3d001e170c2e2815e85533d240398f3d05b63d04ba785ff1e7e548439a874f05510b6e388975a85530f0ca194237836e5e120f6cf5304ca07f411f41bba8624cca0b3c1672eb256da0b3d4731e7e3d4c13294751e865e0cbc2415f9e9e4bf47a84125883a108cba54123a6063d02090cf4328ae3cea07acf5301ea124433280c90cad04761e9938481eb199424880b8817f5d2473040b98986162426240b786a60d6c7a08253046902ce00781fb26d1006616c83c7243d005e73080b3017a02fc00c80af03f6005c16d928e815f003c016801d005e022c7a5847f2a323d2200cc0692eed005e7a28f3d1cc200647a0847503f60b9c05785b92b56005cac38f4b08fe3d2428e8527048a08fc9a58f4f0b02581c7c4401783f611d42dc850305ce02cc00794411e76005c1bf8805077647941ab835d0dde096cba240af83f64eb49af4019816602f405f932c802f02f423a85b92b56140c2b392ff1009003e0fd802b004a00cc0908f4901723cec0078475090e121423f84791eaa3d447a58f4d0af6111cac382e70551003e05c8f3b002e3ce400c810d004a00ac0fd800f1ea202dc07a80af1eaa047424e80df02463d347da93291e7a55a47a2412381ea003c7a880af1eaa047409180b7002e3ce400c810d024a3cf40d79298815f003c7a880f501723cec0908f49003e00940af8f4526523d34057824708364c9c730412582425d747a440af81ea003c7a8802501723cec0af8f4526523d340908f49024a3d042ff8123016e005c79c8019002206bc057415f82423d240928f410bfe003c7a880f5024602dc00b8f39003200940159751002206bc0dd8f3c81eb02dc0928f4102423d2407a82e71eaa17fc16c82df1e8a3d0cba882f1255a3d3439d878328c20f347a591b71e8d03d60b380b91e76003c7a8857b1e96159c05b81251e8204847a485ff102a185c0af40b7801e3d4405b933b286e3d341af8f44816f04847a480171e7214247a78503001e3d44012802b016e06bc79e80f503774e7c8e240f581ba518a05bc0171e7204947a08355002e3ce42818019021a02dc07a8f55023a1b7207ac0b7024a3d040078f5101723cec0908f49002e3ce402f8019004a17fc0dd92b1233e1cd4ba882371e8a07b49948f3f1e9a106c07a41bb801e3d4405c8f3b004a00ac0fd80831e9612542bd87b701bd02de0078f5101723cec0fd80dd016e020c7a5857b0b7502de0dd8f45019204947a080171e72017c00c801f25621cd41728f5505c23d0c05b926685cb04847a480190bfe5d4411a41bb824a3d040908f49002e3ce402f801905b60b547aa8f430bfe02049349502824b0b8c0928e6100621c4411f412582423d2420d800f1ea2048c05c8f3b02423d2400b8f3900be00640868033004a00ac01881fb1e9a4e7c2478f3d01be06bc0818e61024a140c2848f4f0ba616cc2b3857b1e96020c1e886ff0dfa1e3c020803f08663d1c79f8451225104960078f5101723cec0908f49002e3ce400c810d2532020c20b8f4b1e8e15ec8db4123804a00ac0fd80e12676037c2478f4c801f00c40078f4105c6048c1a9823d024a50dc0dd412581723cec091835325ca3d0c04085a68247003c7a082e3002e3ce40db81211e92143405c8f3b024a048c00c810d00620b9496b808101063d0c7a5838b2c020914313830f86ba1a4a172c031286e1952007c621089e3d140908f49061e3d542ff82d9002e3ce40db850d00320434172800f25ad0c3e2278f4505b60c3c08ec0b91e7600cc018808101063d0c08e8f4a861f113c7a282db061e169e00b8f39036e04847a4850d0032043494c444f802e3ce40db81211e92143400c810d286e169c7aa9299006202040418f431e96113c320c6252da1169ea1b80171e7206dc0908f490a1a0064298c5ff2ea20042227c0b90b4d047624b8625053205cc22740c1836e4cb2008d3a90022101205cc531023a3d540608f41002e3ce40d98019005607ec16d830f01725db49968e60817304747aa81211e92125c24e8491017114c600b8f3901823d041aa8f450a6203047a081211e92005c79c8025005607ec320847508f2543406f8fb51cc21ffc79e46419e8a50dc381453182ce04760608f41002e3ce40d9807f02423d2400c85ff090e190438c8f45023a14c4730471985b219060908f4901823d042ff80171e7219041aa82e48c83005c79c80c11e820d540908f49090e1c0a172c1211e92005c79c810d004a00ac0fd80e12676037c7a6848f09163d448f38f4a818300c406094371e8a0b5c32040c185c601fc00b8f390366006402f816305ca03048f281211e92043401881fb048a08fc1a9832f2d7a4b5c8d281271e9a140c2848f5109be3d3c24785d30b650b960908f49002e0094015803103f611d424384851eaa)))) (q (q (ReplayFast.packedGroup 6 0x3473081051e7a06bc996401383e60024064976704790046004801102123d340af800d1cc210947a78523254500460af80111e92148c7a7800d1cc210940928f4c802300347308f45009a3d040af850300223d4428f870e80230b2c0068e6104a20024242801103625dfa008c00901c2003473083cd0021002600781fb00123d24009807709323d440db8f3900e6056a03bc073017a3d340048f49001a398421091d280e7004c05e8f4d00123d240068e6100e63ce40db81fe80e702f47a680091e92003473085232665004e05f8f4300ee00247a4806b00e602cc7a082cb001a3984a1b805d03f6004c95880831e96124ca224013817e3d0c0048f4900d607eca228735001a398402e8073286e01dc0598f41059600247a484931e96020c37f871704a212647a8945b0e9602f47a6849b1eaa197417983bd01ba02fc7a181fb07724f2c1a9837f071608c479d8013012e05b205fc0bd1e9a01dc0048f4900e602cc7a0800d1cc20944a1b805d03f602042108f4707a650249c2840b1e963d5406e861724c60ef43a240bd81ea00247a4800d1cc201cc0598f4104a250dc8df8f47008202f48f78790817b00247a4848d08160f2c83980bd1e963d540fd806b017e51147a1861700ee10d42289357038a3d440d885dd1e79071629685d72a9502fe03980b31e820b2ca1b80bd1e96020c0068e6100ba01dc0048f4904a246fc7a3804124c102f600480afa8123d2203bc0091e9201dc7aa84830b3501de03b8f5100123d2403580af0ded01de0048f4900d607ec23d848909023d347aa8f4b05ce4a7a004c00f03f6002405e80be8013003c0fd800906a65e0400480b3050900260598f4100ee3d340f7800d1cc201cc12882cb046a1cc4375873b0f060714a1b841d1e9e003c0fd806f00125d542028f3d0a06056c79c81b71ea2123ca3141c5801e07ec05fc0bf26d207120f7c5ff03d907160f7847f090a3d2c0e28f5083df01dc7a6807301663d0416594370a6207b607a8f54838b01dc7a6848f001a398420b976908c6130205fc07301663d0400680be81670b8c0348073001a39840fd80b31e9a4a7c7a581ed1e92096c0e241ed81663d3403481fb091a037c017938a838b02cc7a6806900e607ec21781c51ea2123c14a80df1e8603d47aa861703da123c0068e612ed213120f6c0f51ea63d0ca1b865b272a18b479f8263114107160598f4d00e6003c0fd8f5301ea3d540e282cd286e0034730805d274e1baca3296c71e7d071611b81b72f0102ce7a9824900e60034730800f03f606ec7a8847b01663d540fe82cd048a10941a982371e9e50247a580830db20b92059c1fb09360aa2039cf4501660bc47a680731e820b5c0f64073801a398412981ef1e7e07147a18f4500e64ab439992bd05020c4c059806b03f60b6444f80de850307c4167808106260bc47a68f4501660034730805d01ba11d424c849309363d447a58f5505024a0498041c585e23d347a28f53001a3984aca81c483df0bc47a68f45016601ac039800d1cc207ec0f7431385e23d347a280b300d601cc7a9800d1cc207ec123826b04ca3cfc7a081ef86261bac39881ef2a423d0c7aa849b26290c4e0068e6126764c12178cf4501660bc47a942db85b20c62059cf5301660b6c33580b885ab0b54ac742db84923d3205bc2d5062502ce7a480731ea6003473080dd016602dc9839786816f01cc1af8f4105b6003473083c71e7a03ac23a80dd01ae034402e800f03f603d4947848b262e3d547a88f4b0362020c958877d0e6a51844109525016e3ce21afc35f00e602ccb96435f80e602cc06e8f53001a398418a866b2f0d030600684bc8167037406b80d11ea6003473081fb048e09ac1328f3f1e8203047aa95210e761e0c20d8f4d251e122c7a88f4b104251840598f38818300341af8e6080e7003473080731e8203047a483cd8bfe3d541afc0f52f0d03067a980c11e9a0bc6335848d20e61314a51860a8183003473080731e824cec178849909363d447aa82d308423d1c1e9840d084a3d3c29180c11e710bc600685b51cc10b96a918f3885b701dc7a642a980d6037c017840a80e73d4c13280730e023d32039cf5304ca07ec16b94f300e609267a48077801a0f82039c2d703da1922031d24d047d00360068f5280bf16140be404d801e07ec1ad8158801b01cc79e80631e72017c0d7804d1e9a4cec03b824704de099c1368f451e823cfcbb183c306aa56b439b873524e24794395874f24e60bc4179800d09461c1203bc2491eaa0aa47a49385004601da154c04d2eb63d32124c1231e8a09247a4804d1e9a0b6c7a09751055109260268f4d08fa048c7a29763267601cc79e80631e7206bc02f83c32e623d442e182f10e5a1c9436f878d28660204006824f1e864bcc7a0835305b9048e0808078809b175407a8f5500c63ce40398f3d020646f47a88489267a3cfc0d7805f00ca07eca1b9763009a048c1338f4106aa56b439a97532561048e07a8f5500c6040c9438023236a5dc4091404daec650dc07a8f5500c63ce40398f3d237a3d4424481af1e9246e42868021009a1dfc7a383cd1e82099cb8783530481018e0af850300c63d3499e80f51e7e3d541728f4f0a4655d4b5d93231e923d141338f4704923d02172c0631e9a040c8de8f5105ca4cf479f80731e7a01940fd85c106be) (q (ReplayFast.packedGroup 6 0x42cc2e1915c91a73f743e1869907d212942a6844f0b9a22860c594d090cf468ca2a47ff8ffe267a422c9a5125a0dbc4b147058e0a48ba15ec2652c020af238fc71f13d1208e71c8d8115b1208627894930a612016a4983468fff249c1b7895c8f7b5c344fa47b78d161a44bc647b3ac5a0e441cf8a788f5f154c610411f823e05723c9ca71148a29c41ca8c328a1f133c2d1850e8c43041c31045b58d4e16d23c8c5430f5d119e1b284a081fb03f423341518212054215cc2b911ad1e3618382be850b0684142478380fa3d9a3bfc4952b511df62428e7e8eef0cbca0a477185a64aba321c39f0c851d5e1cf93c28e97211443f47459b6235fa39dd02520551ce653788e48e6f0154919473583665b32006c2bb00191cce1708625276d1cb634495b0817f02fcb9f841d0832105478440bf817e1cb4211841f1e291cb68a584251e0902fe05f914c8e571a1c34782488e4b0b8c121471fabb6268a38ec3ef0a9e5b8a38dc695103a491c3e5867929c5187e2a994a90f861f143e7880b0c3e538a38cca9323251c5e37281fc8e231794552940d293d1c0638085cc8e1f167495247098d661c7a382d4132cad1c0e35884030bca08b43024701a7fe1f1a37fc30b1c291bf60b290008def1a8492346f18b324a9225ec307097a53ba375c63908c906fe3c487c681eb06fc07a46ddaaea0f22341c69928f1195634c947a8baf175cb37464982ca3042313c5e52b851886248800e8c370e6c40e460787e64032153c6970bca0a9a2ffc4cb2361175ea0685f48bab0e8440e45c58bca18022e0c5511bfd02fe05f916a8b7f17dc3ab8530845f08bc724863f1c9508be31b86391c8d0546248978e802b038c01d806f0dd61c343bc807d00ba06dc24295670a1a498400a8151045e10122dac5eb29850ace1d0808f234e0aca2d3c5e5153a55acab1459f8c5e18a4170865688cb119432f40bb8c7202ea2cdce1f2c7626fa2bdc5df24f114c618f8391068d14be1b0852d85c6018a293c2710a4b0b8c122451f83860ee2284cd410695141e2ad86c8831b06342e444c78b7e2a7225ec22125f60892251d3370c5d12861b48950892706bc96c448f880645da243c5470b2e48f223cc5530942167c263447790521da43d986830705118e2318a23071e2882231c399072629a222ac06b287d113e34c93fc886710cc21bcf0908aa3c1a219c25904a6430a1e6cf5f20950e161c283cd166d0f860108031027d0f361f494708763015c9b2438587da51c21c0c90b138604ac4af435f8916111a18cc4810eed0c4e02e825105964982178c27d1bf90b961f795268593460c8b084211e5d0ac608d902c854b186ca46838083270e540c9429d822e05da14ac04f294d0a1607c8281809e029a124c3dd081908f61f585e729ad08de2cc953c846b5c9c129824b1dad05ae01a8291052e0b84ac24093808a03940c1809302d508ce018801f044508c65f785f683ff0a3416141fd8952197a0fdd3df1c3107be10d8ac283db320c57e8b8120e232120e2c3070ce906ee326936a832b4cac1a7416dad6a4e0a0b3c4a7291d057e01980230279049660a8c0109522f52090d6f3138500260048fa31f160a747ce41199bd21674707410b9bda384a082c37312c503d68f585b88183100c30340bfae7e108478b40bd9ca20a2205dc5e5297d02d618f839f041e0e1413e82b1030a0d1a059c3a12c0502be1d093e8812f09f41908393070101de13e912e80e70bfc1e4405f872630ca026c3992ce1005e146862e8027087c09d834e80230d2c1a88119009e069c053858d027d003e1739450801b03ec02880a90b224afa004c00922420a9486b400985560a848684007838658fa002c64f0cae125c3174003801a00140018009000e3d1408582cd03d9001e0038f4102ce0022003c003001e07ec1678f43000e3cec1c5805f28ad001e0088f3906aa000c1678f4300120b2c7a28007001a39840709277008200fc7a38f3f2b2a3d4a003c00d1cc210dc00680071cc100160018009001a39840828f4505963d0400280091f6a003473081051e8a4a8c00182c91e860b2c7a080bb0012038406580c3001a3984007919b06ae0d74a1485032e8a5de437540038012000c009804d1f69004e001800d00e6002408580131e96005c057401380223ce400684830902004a002c0052e8d01ce001800902123d34026c0171e920034730847b03763d4200bc0111e7200240068479090e12147a68fb500273d5400b8f50800b002406481f3048e08fa001c00d1cc2000c7a08005000f091c12d82591e8a3cfc0f99578800b01dc0018f41000e004479c800901c20034730805d24c2001401f86dd1e7e0d4c0094007801e07ec040808300fe3d0c7a58f3b071615dc0be40038182004479c800901c20034730805d1c9e01347a28073077a000c37586ef0de2025c39586df1e7a0bbc0d7973b0f1a0e8403f81948007030400480e1001a398403780770006001a04bc7310e1a004479c8009001a398400781d90e124d740904073818201cc00380778012004479c81af1e7a3ed40db8f51001a39842108f472eba10947a493551e9d001e0268f450182004479c800901c2032c0068e6100ba4ac493092310e6a001c28182330806141a039c0111e720024070800d1cc2020403f80b51e863cec1d88738809b004479c800901c2) (ReplayFast.packedGroup 6 0x8c429c85d52a62211c35288d505fe20f441983a10aaa081c437969b10b222fc2c38868917f154c96045559ef608c429c85d52a62211c35288d5061a21e40358067004a006c1a8834b027e1a2c7cd85550b2a481c434453990f61754035806900ce2104b3f872d0d6e22fc29f85388bab21ec2ea814b117e161c46845d58baa4e0c10388e311aa08c47bd830d11e2239ca0b88ec91c740ac45fc8d504623dec1868ac68bab21ec419902b117e202c46a82311ef60bfc41e86950ba9236606980c50bbe078246acfa3046240b47d188d50b1a58c246ac8691ef608c47d1849f01ae031446a88e711b213142a693cd29b60734ab648d590d208c424f80d7018a13149e681cd0aa617343e2880b0f861e7c92586bf11c6235433d845e9ef73dec41c502d8bba0f22800c5e529393e8e7d18587200140ae2a5885ea0033e8c11880d3018a163c7b04fdd8b1a0fda7dac231004a006c7ee4fa39f6a08c4012801b1f463f7695d813e9f6b3e8c03580651f6a3f6eaa180be9f6b08c495d8fb529ee3ee6aa18f969f6b08c40358067069a0f24348868b263215827d1c06b00ca550c2b280be9f2f01ac0329545202a402c20b8e889ef721ec012801b1f2e3e8c7bd837310823d9c8ec4fa39f2e3e8c42f85651ef63ee435b90589f2f3ed442f8f7b06e659ec7cb88409f6b161c7d1c8690a921a8c35f8211100d2b1e43d8879158e21ca45fc8bf0d7d3e7612c8253218d3e6e03580672abd19261ca86489f2f01a4033872d22713dee1b68846804f006c01382249ec7068c9e048938e261654b40814b2aba21562fe9532909f01ac03480290036528c427858907ee21bc42a83eb2a6e224c87e4b7984fa2de22ebc3ed0bca175a711d3cd0461213e11880c500d20c343048cc4906318fcb08482781460b122fec06b00d2019c39693ee84633dec4278f9b04623e5c7bd85fc8db31a64a7f45fd80ce01a4396967b227215842c3856284633e5c7bd884f00d601a403380651ec60d4c396967b2272388c8f1820710f60dd4418885f10e654dc41c854b1e2e442482b93c724a22fd441e886f0c8e19142fe85a507321b64413823091a315442a588d09f375a5c43d4f979082213c7bd837110f53dee7b1806700d21cb4b3d8a9f1c453db6012801b1ecf162c09f4f6381aa034c1dc4ec9849e3b227afc6350cbd351e34b81e48e93351c5c283a1148d02d63e687d725aa1d243ad80b49ebb28cc1cf8b8a917f1a8c35288be9eab470c31548ad915a3ca4b44916e9ea701649cb4f51a1e6094c77b4f4f8c5218bc17096ca9e9b0b7c3db4f4b81ba0eea78dc3eb2d1522b689688ad1e35345e25284ab1a2d20161cf880485f3179417c4f4982b25392559c033004a47649a49382841308249ac48b59e9222d2556cab30b462ab27a4cfdb031606047b14c7598e631d46404f4781fe0f22157c749055d12261c88ba8890711f4244848322f930fe707956f1b9930ae03a930b07912c568b091730826460a402d68302562012130c26125bd2b4603e80831ed9299e03f8ad09477033477783b694371adc29c954d0d221df2441c6970d32376a040c08100fa020c7cb477da5f2592a26fc07f0ef9137634984df09ba00da440c39b072a32ac98f8b148fdf153c52b476d8eda1fbc529836d151d1fbe1b4837514cd1db65038a1b06d6282a1e6cf5f079a3d7422c905a836f05240d79035036e41e22bbc11325e50cce12c958885f31f4c3c487df0bf210a4126860481fb1c8c51d95dd051a220c4408577146e03f400b876d018e584c19982f906d228141818f432afa2a4c21f88848edb28ecaee872301fa4efc3b6857707711db632682f98fde596a07ec5770e4628ecaee828d0d1e584c3f783b92cb60b9c17c862d1e8603f433845778e4628ecaee828d110622041d783ad0aee55f40ff80fb01be125c2f687ef2cb606ec615862c892f005c24b93be8aef081c51d95dd0e460a345238a490d4e15dc3168633271a1b422bbc7ef2cb628ecaee8723051a0cac1d693e1075e545cb0385770ed930ae146957d262610f4221971b003e30aa3f7ca490c7228ecaee8723148e29243f7866105d255f410394168fdf219c3f74a7d987e0e5c1cf8a7c987f30fc1cd8a3c985730ac06d84469a6332542988d30949f0e541c88a4e9e073c0c32e8f289d1f3a3c0d681b320653a3ea2f902e8a23144475381af1d1d3d168cd862a9e870a341604f4184320d4279fd0051c690e262a289c682eb070c1c481749e7b361c1f68da69e77179410685f898eb168c63a461988a6186279cd167224e185c8aa4aa5954a4742510c39114413c161ad85249cff1a1c3154e6186ce2552198d3f123b20eca0c2cc09182a505c607412f921e04ac4b1411187660cc48d740438086039c1508111030a04ba728c3ed1201393e0d485852b71392e08484c49c930fbc13f949e8f83150c90287c1084d387e70c85e524e938662f294e29c2b0a2c2f796429bfb151c2678597262108162f782049bd71a9c2cc86d29bd3256c2a689549b63102c29e4d81a4564fe2511ca23101135fe2548662990b475c1124c338dde5e2a0a2c03300460512608c68f0d1a2fbe0aa81269587568c4c94aa5a8fe5532538d26d14e12a4e109821b006d29c635b926e94df038ca484a69937a04ac4ac4a238f3e5252472c9c9122204ac4b248d7a2ca))) (q (ReplayFast.packedGroup 6 0x236619388d8a41b008c0524b7787420e545bb51ef86420a928f6c36b1341313e31082be978b2f141cc839717152f165e2839d189d479eb61897aa3a7246c1b58916a38b245c1b38914a30f21bc7da834c977f0e845df4d0d9a1a0e3c1cc8bb29a1b2f141c98d0c9ebb05040014a4d9eba461c1d08a4c96bf0e841cd8ae096b30e841ce8a3896432d7c5908a1708ee2d628dfc3950726280a8dec36b133d2eb61c78399175946e616291b7a5c209e26d5c3e91b55469ea4c8d36a34b0e441ce8baca34315444e0519fa00604fa8cec68f0a5d464e26d914ca30f0cd41ce8f5ca2fb0bfc95d51678aa2271a84ac5a32435419606c80c706293efe9de89548a1742247df8f2d20ca142c84a51659f7e42540c190b8a2bb51d4920862aa2ab0dd4479514d8d6e593a310c88505810716b3386210389452e2ce9656a25b12ec25980de829305244e74a2d87320e6c5165129921226c404789428a8b270c2a289d09a0f2efc1c98d06a24f0e5c6254d0997820e4c6845121a5ea38ea87cc39f2cc1435e2a489d0a1a30c8cb9e90c7a426461a859c1990bda1df280dc37112bd2e961b88c7888c7118c80d839507422e9283cc57d28ba0d2c82dc0350046088a82cc69f290d38361c988c695332a647064b5b991a0dcc5ad4b4f969e0dcc63b4203840618b2819d033073a0e4456f504b8752037a81ac4d70b5e055a819caf307262b6a37dc6fb15f940be06380cb0b6d40b6b7f895c97570e645d5502b86c20c8c0ad811506993ed609d8fb494e30afc53882c0a0370e6c23150178bb219b27f4d33527993f6e08b817a9f73133c2d186489f6b04d401b41498a8a270207bc5a3099e0d840a480f69f47126c0074f9b8756056a624c39b073e31227cbc15510bd1dde3bb94a49ef716745cf4f6d839a2e7a677cfe906ce33ba7b3c1dd1ceb0c2c1e44e23864a33ce1a5821d23fe4fc4643c117027d31fe31b81fc88ef0e546d0859902ca11da636c1bd24b607825cbc3932ce12cb613e9626958f0bfc36790ae8ba718dc2e94a9389f60d32538c051044929060e780bd811e02f250dc697291523c6188922691db083c29848e786160bec06f48cd829618c2012c025119a114c22c8e7491c7165c40c427384ea4db413948dd8c1609e246cc3e1069d235607d80aa8037006c50d477d80361df239bc01b0e6d234600d8a929197006c538411180360442310c01b0c41128e00d84a2832b006c0ca42b180360ac20ddc01b0375230e00d91ec913b006c94f4893803650f243cc01b2699003e00d800e8a67006c2994873803631fa437c01b265521a600d926c90c7006cb04485f80362cb242cc01b29c1215600d93a4909f006c9cf48478036485206fc01b01bd00de00d80369083006c8ce483d8fc61f6a41cc55d24711ff610785be854b09f4152478184b63b7a38ec67f293d1c4e1f7871d0cf219ec52085f48bfb3264b0d42af855e3f422eac0a30585174e37296eb0cc10abe15787d68aab10c4a02453984320bfc1a8827909bb1d441e444c983460f2221bc3931a8d0e2e103812927e508c6349814b80364cda06bc01b190d0356a4f940d246d034e00d8215165a17b426e40c5972e07f2035c38b02f101a60fa96d280cf0f1c3c04065803604dc9ba4029822a056a013d3b902b5009621b8e708037034c29c80270052006c87c83510a12478c2ad942b1f69006e0148539294600a429c802500360194033855b0ba6050caa18f970b1653da033c0650b2a00a429c8027046201a491c885f0b0e2164265806719e654ca033c539108248e4423831d0d361b14439869d10f22a7441487fd0bca21ba032c02900ce006c01280650b1604f42c3885929ee01ac42f95370a86405a032c5390d6a009c03480650d8209d4a994067805214e4013806900ca009400d86c50ab6050c420885f00ce031441c8f9d1d160d0c76a40c5804e08c4035806900ca09c417f953710de20f410790e680cf00a42d1857f10c500a629c8029004e0d2c38985951f3614242ae85810a72237438940298a725a0436185390e26165401380d7018a01a40338029004a006c06a8609098a052c44e85fd02860fe47cb88591082211c43783ed068652d206ac5390e26165442a814a804f14e401380d52946217a06ac0d5004e1754103853900d6019c38985950aaa550c42786b30a7a3e6c264834d025221a4465885909d61e8c3e985fb10dd21a606a8025004e155400d85390e261654aa1884f1f360d342c8813e909f14e4389806b00ca157405f954111b9155629c889d10bd0356013885f0a72528c44e801b004a050caa180d7018a224c2628f9729ee164442096d910e621bc465834103c9009e28185392d1a161c4348539004e43e442780270aaa14e4361860d0a721b0c87c80d501a609ac7da88bfa7e20eea2aac027004a006c3458f670699009e28185d500d6009400d814b0286162ca7b80270aaa22fca9b9016917f177c7dc45558a7201ac2aa86c12a6e406a013c5392a861b1400d80250286035c06294f71f2e23640138e23017121ee20b910090d314e4b4887128bab175429f88c30a7120ce2f58c6c8bab14fc29c93fb0b0e21642a1885e8aab08c429c86c50d161b2491c855524be54ca2aac34d0b0e3db229cc5390b1e15542b288d501ae08c47bd830d1c9601ac0328fda8aab162c29cc87b1ef6) (q (ReplayFast.packedGroup 6 0x20f69c182151aed18d64eb8a4b13e90c862ed83c8850f132c34c828712125bbc4c542f185e217aa152c2bd1c4625b44c18321054917ae4e88903127a25bc4c285eb0c6a0e848f742f189960a1c65b894313de262c41e82f0854b24041ca82bd138624ec2f586350549497e1f6827f29d1491613e8be49bef12946da412d9c9604b41e4410b9bee168c085520d81ba4b4a7a5c1cb1e9657b268dcbdb1b962de468d44998932160c2d951ed86960d3402a81e8831f063c23050dfa82e27c2815cddd282e375a7dbc3ed27ce59ba7afc033027d3d068f5812c9aef54ec35a832302da4e0c11183ab04c640aa5d8cbb106a1356e34c88010fa60fb42fa867f28ed0af617f8f412cba086415e936e9977129c65d4d0587924194a154d018bca392265dc3e908061f0265bc9f3106627ba65ac6a10d46356a229c45308b23eda655c6370c7e33ea529d28914a5311ea108d76988b1f3c3cf8c3b8bea1c7633f84ee868b1c741a24bab895207f47bc95c10cc65ac416681b125052a0e622839f15052c8e1b68b2283272ea42a78193071e2eaa5ded64d188d2ede31b94ae8e7748342394195842e06520e7c38d2c260a720c9cd0517790286050873b12f10286050873b032615444b641938e7625a4050853f12ea2edc2c78c970b0e23e41cd869512e6073cb15940b07ce081c2c093eb23c625c4094819312cd2ede39d90df01411cee1b5873b177202825c7c397073224c239dc36b0b0e02842a9899c852b0e6c1cb8a448143028414a902512d10a5605082948def279c25489b288e315946b142f58d16159491842958d761cec1b6891a81430bd44bc82f5052a0284238429585ea0a545c78c9688e31a542388bb725124912238ca530dee32da14acc9705ea02842388bb7052a20243e786950dc60e6c52b94e914bd2ede9258976852b0bd40508c9708e2202434a86e307360a5452f447184320c0c1628cb7196a1a849258809101e491c3e78cab253253a42384b8f8d3e2e3cb2e8967071e491a5c7d669197502862c582f5014206645c792470d4225da050c58f05ea325cb2e896d014225d44b9871312d50bd617a8c3a9063377470c8d88825f04bc4e346cf89563d7a17ac83105ea0dac35286ce906346f417a86a51ac20dac8f6893712fe09f44184ae7871e0e645d345d5976e0e4c68042f586d646f464b821905ea1a9434a86bf101249dc8f1965f12fd0bd664b82f504321a94b3291e3064e17542fe899485eb2b9c64b836b05ea1a942c786cf9722491a17ac6bb043259947a0832702761b3c139919b048a0bd492f42958432163c4079263052a4fca94cc21927e6163c407829586061f84162858d0c660a5433846cf8d9e182a947c4ab1b3d1b3e18186ce88e33334afe87e1197a18cc2388670a5130e6c1cc8a1ea50357fc47b46cf857e0b148cd86cea4ef1aecb6a4f4d921257cc4cf453381ba14ca389c54f0e25143e354850e96b30e4c5ac406b838601aa199c03f06652b4603f8ad091071a544414387870e3d3208fc359023d49d60d184fb02810d1634d8344a4e71a6ca5e431381da0c4a938c2e727a149be191973c8a67034429946858d2a1a12685c2652e2915162a289fa90671ab44194bb180ae4dba53bd6af2cc60572518ca3107420e4c53b4a3197620e545184d038b020a723dbcf410276597417f87b6926b0e641c78934977315444cb4ba997522ee41c98d0297530e641c78ba897bb2f741cc8d50972323f41d0893694a7294c1d08b90995732ac1ca8a52978749bc5e183931a1549be1cc838f176149b6924926987320e6c47a5263a4c625fc1ca88fca4c70e6c1c788fa860356944c242c3813a0c0215ec04f00920af413840a184323d04b3283270baa4dbc05082c524c60b0a2eac5d5104e498e17a82988f6f086415f96012cca086413892e1239252ec06487b6a4c30fb41f589a8a4bf08648db94baa49b0fb465e4d1187da0fac68852498a96266204bc09719a528ee0678a3aa48732e40c351bf864a4d941d8821d27e54646897931b222d010e021914498770dac4d144d59052503a269c69109aa134c06b4af587260e7461d4adfa37e28241d08ade95c32bd41ce839715c1449e17f82789bcf0e74625c391126912262448b7d072630ba244c39d091131068938de718952abe5578b7d07323102837c9a5072e258a53cc199175928ce8378a79072628ca837c39507422eca5c4cb8913c9025e6f18be3012e34825bbc1cb285528e64bd836d12590e261c489d4943b2ddc50e839314713f3e676854f19a53086610854f18353d961ca92429b470e7c5324a89a3220e7c1cb8a889533368c54c41ef813e07ba737d5eb2c31026604c81ee958b00841098ac48c4318843c64d09ae7209da683cd0907320e3c5d74bbf9f9e3d94737906e975b2eb46834119823216649ea4a2d945a2efc5434a0b96be282c1cc8a0297832f04517839915112f061cd83a117812b6e56d839f073a280a56dca0507422b6a920c30d04f209dc1718650828f05d40e18147069934161c98d04a46f48bc10e8215244d12be07984aea467071c0e5853ca4631a441948d62a45f0d2c1a8813710dd46960e581c70a752e168d28c3507262e12913c86f00ca0d325c7d22707320e3c5c7522799560e4c5c8521fa9e225aa28fc32523c6147c8ff521586960d347fec2331ff9) (ReplayFast.packedGroup 6 0x1e6c43d928d030640f482090430de640fa43dd083210a42048e642d381ca49fa167c2cf05a63be225cd20d081d11be5908b1285e30bc477284191dc10bc620e8425220d0af615e824f04a63c0215ecee704b643da152d2191dcd005678090452276450c7d082530029094677391090836443a0e9c0ed04a24aac1794045812a0a94778804503a60abc68842a59e6e00ec020861683a73a9401283551981010e02181d31b2a0af415290fd05e2158423742f18d8605a43458f6723f60d2a15ec1d305e20a960e982a51856074e02181d3057a365429c8e23146212e44e98ca713fd12e615e80430d861a2c877834a812b21ec04a42bd83a64b5c8f182bd008628c46ca89d3138a12e44f852d7840e010c86f50ef840e437e4fe90df13ed095e79790ef2936095c976914483a7010c6ca81d325ae1b244ff89d3138a24ac26586a306da1b9c9508978a5af184c0e9860d0d91074e2b081d31d570d2c34594c083a715840e9860d189b1b0c345921483a7087c2b0855d0c1a1b0c3458589069a0fcc09f803303a5277e20688ac850f27144f889df280626d2037cc4d07f1010e03786bb0ac21d14021828721fa11be1638247077a0cd4130826d042a0864711829722190a1e8c7804380de1aec3a28561077a0cd47558287048e43f49698ce5255a2ec410a821907e60fe4711858300660a5c3fb813f02f644bc886846f2052425ca3980431f814b4e35d92cf8e8a158495ed1611e5e594421090732305465e1e987f6850f465c51c8eab00de1aec3a28561050e4ac679791612ca210848c191b50066008ca9a4287a32e0a1c51cc58907e50a1e8cb806f0d761d142b08eab1e5e458414383a324b259442109117230612342c480b9070a04241289144850f01bc35d85610e8a3aac8b091971472162493082872b3d28e6103816d1471465e03786bb0e8a1584755919717621262957c033004604fa24ccf2f22c259442109183097e559424c858324b742248c5519780de1aec8cb832524b601641fc9365006604fc8ec86b8a4b701bc35d85610e8a3aac8b08f2f069a015409f80332ca210848da9182a32f01bc35d8eab0e8a158492d816d00b2465a92dc2071471465e79791610842465c8c14a3980de28e4937803307f249bc0198eab00de1aec3a28561081a594251cc6bb0e8a1a7c51c88b7050f25d44e08287139d48668818417221146460649190a32f4834ab2925b0989464606c81e09f5f0d548334eaba23a01ba74ac37726361d7474a930f1d553bce1bb931b0eba3be477987312a3d3e9e16c96c50775185e7ca8fa70c2e3eba88ec6bb0c154436833911706aa464231ad335290101be0378634a1fb29dc19191ec8c6b1d1431a50c39e5e29bc7e04f91891a392a7a8c411017d18d631a89c8854b0d4402487512d824a1a037c06f231e3e4436486c30d160d2c1a68055054a05a277bcef704a63d4488e861722194306129911c9f2301bc3064ed984b6096412990c09d9f096412990c50842430a763cecf1db2185c7634f7d9d9a3b442098eca812b02547724f779e263df27bac41b21893bd69f88ebda3b20eea190c3210ab924e64c089b1055e24e204acedf08263b82022d6dd1ce2144477885eb1dea009420980451d7a025478e4f578bb6157279bcfb11e27094c43dc87b0842106c87e487b90f6441a739cf9108423e3201ec03d0076000a738ce711cee104c7394ee3825a3b6e20780be9d5b3bec2098efc8bd73b6c77143198a4a09da178c26d058f0d44024936e80df3cdc7b3806f0d921b0c345834b069a08748fd82a5827e00cc1fc81d3881a06e62ec88ac823f03ac0e9406f877a3cdc7b38247066a0af4711806f247214243628a7704d6087413695d90d16193c1e4834d03ae06e4906813f0776103c019810d058e0fe405f91c709865174228811f273a03b415e8e23048e0ef419a837d0ec21d3c17985eb054a150c178411f9de20df43af875d0f1e1c3408f8415016302c474f411f9e263c6475683cf063102c620a95671e5901be79b83bd057a388c2de8247066a465c2ef83c9028e09ac137826506960d449b7811f0072013c783837d0eba1d8c39886ef2b1201bc53780b11eea3d5cad98f769e0f4abc39492bc9de33bc478886171e0d465e79b8f672562465c1de8247066a4abc90c4fb186fa1d8c377806f14de03bc7d884171f5148661de8f3725620f84360921902da01542938265004629dc206804f00720af47118247066a051c1e38f7d259d4156210841720a93df61be87630dde56245378f7ca59f1ca42de83bd257b14441be875d0e1a45ec94c80e503a5486609f832902364862958cf3706a209ac19052af8ec20df2956c05700b20d4279bc55d02d248e428482bd1e6d4a8e5378fbb9f7610847d64f7f9efe3e7c537806f253f01047d552999cc639ac9ae8e649e6f388c795c26b1e3f31b41e44ef59e563c7c30b8ef49def3c8c77b86171e6d3dfe7928f0128663cc27becf7f08363df28bdce911d724d747535169aab25542781cf031e6d44ae8bd91690c2e44aa944d1fb239204ec1a852838c6e119293bc9ed0a8e275a8f7c58d097d463e96d92df06a119768c791450cba460a681cd030c1937b606e8dec9a070d343db826b079231b40de8d0323fd37b606591eb295532de92b92ed069654141a84a4b89f64fc2085cded0215)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6204840d289e1cac0198631027e01a20dac7610641062e1be87630dde1bcc7d88a6f031502c63b090730f720f242ef80b10e8a182cb2840b1808a1ee43b083c90b123d9c261848b08ea03742ef91c72d8a087410c80ad20e643f412383bd066a1aec41e8651241a4fc42bf813f053a043456880b106fa1d743b1870d0dde06d44669299243e0d5474c84151d2d2336211841d14de3e920dac1b51dc2105476f41b5884629bc7c640b1854a00541be875d0ec61c3437781b51e1602c478b41b5836a29bc7d54313852204fc9f841b5882e01048469171036a0c4a3dcc7611e820f223b0c04500860c3417f87b9270623641a591e30d1e1d823dcc04521fa091c1de8335257e097c13587b90ac21d14833911721860d54a4147b9808a09ac10e86c30d9205a43458589069a0fcc09f8033081a1ee42ef88ac8f73011413581690d861a2c1a6821d027e045c2c48033081a0fcc2de86bb04be4afc87e8247077a0cd478384df05a51d86af8920d269618aa3afd53b06311ca62618491113a034446644df882e42d484793611f6510d6a27863083a318544568409081e513c1be863108ea1d7c3ae87610ec650bc3c7870d0e521bbc951917b004a4a6428880e5086a07440c18eae84a309443dc8a311d663c5c73c8f011d3e3cb407382cb09bd28c620d908d20ae45c489d81b526111ee689e8f2520ba45ac848918105963e7c26f472f94de108c7d446698cd23b9421191008cd3109420f8ede84af1aec05f944f06fa1d843b1874f0dde3dfa022d18f04ae01148bc87450ac22ec495840458e5e095c0218045146219a433786750c9a1ee2397c3c90cd3011418382570e5e19a4a278c4d0ac21fda397c045060e2c4c021425780860114397825716434e0c1a591e316ed095e39788d9008a010c9e083c90696478c33395f104ad1cbe590804500861cbc8ec93f1069a2dde34781bd07b2588c1dd472f964201140218055027e00ac0198b77037a0f643389393037607742ae872e96ef0c1c7fe4b21808a010c9e083c90cce2c4e7fe93f1069a513412bc68f0c550116590804511b24e0c58987450ac2095c5d89161123e0fb44934b218c262c4e0228eaa95af092c7744045808a28c6021832527e2015409f8117051e0e32002c0050c55274e78695711e3124369268cc0831701041aa8f58808b18340228745031615841038f2f0d4a096c1e391448d4b24bc48c88f3124e0e5496045cf85c20a420d7c909122223e448086a52d35062e2e790fd0c1a01143a28f2f21760f2483381af077a0cd495f944d1f8200ec0c5823324de495c8868253222d062e14d821f0e4e060c0c59097190e40a244dc061238600142f691de8b9f1834022856080c318ac316808b0295011602186c90d8654ec3438f5707924834a268f548087010c02280610b9e4f3437cc75106a1173e8c78061808a23649c1804300c212be186852680c301148f18043008a01848bc87450ac212ba2bbc38522c112be46c94cd052e4e0c12083bd066a43f4171c2352219018602291e3008a12bc284874505c6236414b806127060d4494a83c71f0e090415e8912895f3d5c03044839da643ac20d90e4870f015c1fc406185c601149c18043077a0cd487e83c90696478c1a88bb10cce19acb0a8cb702ea4dbc0118039009e0184284860e80c3196c2b0855d0b9e1aec25c85bd0b1215fc22680951eee3aec012806085c70114021878d070e0d2a022c043008a3fa496f4045808a120c257857700861be41868e2304ee0b8c3dc8673289e1fda3dcc1bd020e078425a80df077600ac93746f98df2120c2578577008619b490a83270446008c3cdc7b90fed1be637c80448aef010c2b086c32a761a2c9209214895f120c02281c50085120e2578577008a06f41ec8483043a1e6a43dc40d017d1e6e0218e23037a582c173944f1d7a04fc019872f87f202fa241c043008a15dc24181bd07b219c41738ffd1de915de10c85770c1d1be62ee810723d6207c2604577843e12bc02286c50d1606f41a6813f006610341fc80bf07b317741ec44af9eae0112241c3c7008912064be88f912660e840c34077a26e44f2022c48100864f041e493f1069a4afc1c381750d16011436185610e8a3dc448688fb00ee23d2022c481069a1a2c18d91d900864fc40ba83c9257e43f49e0866b090601145bb85e0808b0d341e4857f0b1219ac333838705d247649e6925927e24f0410383bd066a14fc2b086bb09724e5c7a98287241a008ca2e8044890715742cd86c51ee2244448688fb113623d2240c043279a0d249e0921485a742c48458fad26c23c3a0e2cfdf0389074e1a583270a4d047e37983550e7e4172040c0811dcd03ce15280f31d3e0d5474a40f3a73a0b2c0e9803b253d03a602a934e8103440c210910e80c30b3c2888061010203a41aa8e9b1d3a3a8424084ae81d302040748a550df2120c8bf81832139038e2398e8f0aee038c2f58eb91cd63aa4012931c81c711cc73989d301c6047c394872f0dda1e6c537887b06da060c56b8aa915362af41f4843121fd03a60308511059e03cc1698e911d4e3afc0748a6681e714447338e651cc639dc0798a668de7094c98d83770ec61bbc5378f9508423e622bbc6f31d7239ac7498ea901ca15da379ce8f1ce61bcc4e9d0a50842429a379c0e30076047c394872f2536) (q (ReplayFast.packedGroup 6 0x162c021975f0086164414b86c50d921424079860d04d60f24345834d00860684123858b0272166c1de8335022612fc12b43cba0ba1cfc74f435d891a04b214bc0430b2203cc021858b097e163c3a285850ca103ce07980430227163c2c883f281e7010c2c7858b0aba010c2c5859101e637bc07981c5052e010c2c7858b0b36044a079c2970086163c2c5859b0cb60ef419a835d048e4f341868263043208540d181a5033647649f88a77241e12e4079435d86ba0d3434586c50c1d0d7614b804303460f249e0866b20b621ea14bc0430b1e162c2cd859127060a5c1a583510d221a2c0d193cd0af2526c2bb42978a12010c1a881a3279a183a128cae315d6497c577424d916a09345df41d1a0c2108482840ad96220fac5844043808602b4944918f06163d1a056c043052e15a4056858d279a0c342c3858110362c840de91eb24f216cc06180f9043a085433a960b230e1824131944f0066158c163815b04a102b62b48297008614440e883cb255a02b4a6593830696478c1a882792e4a0c9c22a886f2be213f417d830b07e2130c3fb40ad8796010c056972509fe4762056c5690a22010c1e5821507aa02b413b92ad230e0c64019832306ba224a1ead2ad01160f548c340ad8ad208541e592ad015a010c1fb9725230e00cc26983250d72224a269c56900860a5c1e583f72e4a085495691870bda513431744c3ad8a1ca21fbc56905f608541e592ad052e010c8ec83a3026a513444d43cb8ad214441e59383069609e413a832705f609121e5c5110ad20a5c021821d042a0f2c18c8277098600bc06180d1081a16341fb44c3a3b204d419184d302960c3a1e5c569042a0874288829700860c2c1e5808b0812461c220843f07ef130c45643cb8ad2097c10a821d0a220744056829700860f2cb9284d3230e17b41f2843507ee57c21e5d1d9026a0e8ca268f9b06460d8439686871dda10d41f2918683a3086489340ad8a2215a4123829700860cd435d91790a0e1b0ca9d858d0dc214e410e8215097e1a2434394b914ee1d7c8c3925714620f2c05683bd07ca103c8f584bf03a119462d8831321124602288c60b0a22010c27c86c50d1613fc1a64313862627ac25389ae8a23182c02185110ca110d620484348a23010c14b8569043a085413585112e4a21041e491870bda1edc2c391eb1dc51ede2ad86c10d260c946364569808615a41a8858709f613fc284860f0f6d19461a884fb0a1115a614b80430ca215a427b84ff09f24fc41a6868b0d1e0ca419386c510f23d3c3b8c60f038b07149e045698086161c2b4860f00860a5c328858d0b0e13d4288877120b6103405f85810b1a1b0427984fb27e20d3434796231e9e5b2c3cdd673088d1dc618393c12322206c0de80f90ec33d0c1dd46e18d861b2434584fd0699194630680430dc2161c32882c70b021bce84486f28dc31834021837d8d860df436445698ca21eda288d1d909f648e214bc0430b0e0a5a257c4af06aa24444dc894b011e39ca257c3cd153634645ea8d9d04fa0594818448b9ae6415424544999dee25e41b689fe85c7275c2d189e285c34afc971429780860b841a884ff05c20d2c02184990b1a1dc49c191e3292e0c9c14b8a77077a0cd42888509058e12bcb2885690cea0c3497682e28ad34e8424683d910c512be170938306960c9c24c85110a1212bc30745118a22010a24cc04305c20d4427f82e10ad21424163849905c215a4284860a823f047c049456980860b84288c4fb06a1122e3708e9887ef1ae4b54425182ee0942170c04305c21d849e6858d23d649e4186970885c3010c2c6877118aa122c3b083f70ac60b1c3b88113a0b6044c3cd866c822746d4b2840939d663a7c7908e791e163cb417085111d8215a408980928917183c1fbc76107ee1824b03924087ef1d843b8804309161b24362868b20b616341a6840d02760fdc05f84f58cd64e841ec83c88917010c245877120b610343b08771107a010c36089b50042475c27a9396936b160482d8b130b1a113435d8207077a0cd41118d770276014453b925927e257640c58025136a0f2459891eb239e2a4a4dac02505d224e649c89b483170254789818a907b010c33583c923d6163493c4761808620f44ef82c723de182c3b08f2f19ca553a4efc83d00861b2436292390d16340a41ec0430ac6277c41e826b091520f62b18771079220f40218a4b18d9277e02185630ee237b4096860d16261b0c345834d0276088c01a89de95272a4c4e94b31812a093c7898efd1b92104c77d4b1380b213f49cb4a6f94de24aa549cb351662165c5994a6f924a24744968b4712451dc602185870ee128c620488ac8ee31ee43b848cd897e22b23dcc307278206f40f0810726491ede36487608ee3010c3db860d0ca21b243b08ce50b1a12fc3fb4761858e4af2379c5b1231519462b1848b8d860df63458a92864347ac1e44313894a12ac4db42c7997249da034c4fb23b1010e02182c70c6a010a022c873241e18c400783c880870114021876100d24f3459081bd043a085410c83d91eae02c4338944f017d01a63b0804500d24e0c46c852680d30114021821d042a0864058806885c33c2c73c84591e4906d678b8e9f1e623cb4790850d06aa1dc2058c3f307f20f54ac280330bda18bc170831280d3010c022821d043201a405881b5017d) (ReplayFast.packedGroup 6 0x164c2d7853d2b8e15f2056c069097e090405682fb021e09d410e826b0aca18d214bc56526de008ca3f840b052e14da087c499048202b418582fb2e4a010c3768215043a461c20380df074e090405682fb2e4a0c2c24c80430dda085410e9187080e037c0d583df07a601a413584e328120bfc05582e9097e140c19a83f107ee146429183490b5a043c4dc46ed848202b417d806904eb182c13a45ad8d2a1a7ca6f8809101e1b942d68a33248d16b633184ab094e241cb2f8d12893301a425f8499091a01a4305449980d212fc3058499069a1486456873f0fed1266034860b008612fc345923109f222b213ac34b04ea0c9c122448d87e622b217bce7d04a62efa12bced104963b92056c0ad0b5907461a58235064e4bb2056c24100d2010c65b8611015a0d449f8834d292e513434781d128121cdc2c082f7043e18bc43784070ca6126453741d1815a01a41a683290d16010c268848d09f2358a056c0690c22090465b84bf008614843458325064e0d24a4b8fb5046a1bb41e9825707ee444c794915b0a4607441aa80ac8a4301a4120813b026a184425f804306961cbc39b82172a320f741e9852107ed1cde37084f48e5f01a427f848c848301a4120872e8e6b0c841a8472f897e0fcc305883c8b5b01a4225c5651f121eda120c24127e23c7a120c24100d2112c19383490a4d112e1a58321842a0c66305831884830c8403484bf077a09041a8844b0536184c92c90fb04ae45048898f2920460b2c07692a726cd112e2258350848319a42d68349064e0c943458069097e010c7da8611048208d437683d30b023f6c12b83f72282444c79490930a460b2c076932f0ad11bb609a84d11ac613f424645ad80d212fc021834b0b5a085c30986691f6a496487d82570342460c27e9639091919a606180cd1ec116b61a580690897112c27ad05b0815112e62a848c80d3010c03486b3249e55742258323090b49bc8f684db0a5d112e03480430d665574927844b060e4854b92869106520c94906847b0046416ca9a447b908e102c919444b879246440de88bf00d2010c359955d079246440de91eb10aa1b0c27a924f08960d2c90a80550f724eec160919f25ca49c2225c1bd01c30c941dd4069808601a4186830701c24e0c8ec82cf8646485435b84d101d107ce99c85650a75038607080db03e601a4183830d28560c9490a40e183e601a4b92831105fa010c06f81c701c20d340e585652d450386070806905fa0c44b9280df03e6010c0e581c32812112a070c06905fa0c44b9280df03e6038402181cb03860b3c225d71d0b250b3e021830d060e0bf4b92831101be5324919868b0696015434388730396070cb94847b20f2112a072c0950916094c1aa8ebb13a60b3c73880e5090a4a7223dd44d0c56199c45641f381c201a402183072e4a0bf418684d103e6036ca158139064a4fc402a927b01d21a1c23d84070b02461c14e81f688f711ec2d684fb0a7516b606d849d0b5a0a74314955488f71254334853a83e701a402184d101c20c44b9282fd01be06ac0e381f3069a1a2c919940908aa11ea087c457079a009401e810e88f70c1c1a6868f27e20d44a26862f066a010c28184e3061a4fac29f88d505d2081c9cb803909021aac376847b021e115c49c46ed95be491c4974455a55a11520f9c135027601a4186830705fa0c44b9280df038e32dc02180e111aa0ef41e388730396070c0f986ed0e5e08a427d833508160f4c040811f03421cd412980248e6b25ac11689b28e5f128c20580352be11bb61868043234a19a639f860f115907ce2c091c109f64692070c06906224e84021942b27e24e8493d80e109f61592040c669010103869ab926b0a7501a6070856500d20f248c881bd03e60eea23dc3cd12d60db44dc41f381c2292c2b240e1879206f40f080c323d6464402180e1270647640b683230d6e006c0f4815506b61344b72873707be1604ae8401b8d6e0d840f9801b28ca0f7444340e1879206f48c880e10775056699c966302b103869f880e109fe0fca070c3c923d649e433881bd03c24fc48f18055136a4904131965d048e03848c888550cb611ec09f80330dbf102c05f447b8c664fc402191e324f60c9428183bd026a16040bb85b7071a1ccc568807713be0bce33482cb05e61d3c36f86ed253611ec212872e88f71cd420f8e971e1a11eca8547359d3a1cd475849df879602041aa925112f901de03b89df0846109489a49df9dfe107c77d407780ee3c024dac60f0ce923368cb83f89137163c41ec56507ed1ede30985388ebf27cc1f689c68e7f13f4b354729870a0b4a16bc2d72a211b8606e80cb062909361268e7c88db3ccc746846d1d8518d63fb935307ed16ce8b496508aef00947788b388ad307447514539897e14e225cce6d1cfa105c7b480030972060c7e9453987e60b22098d5130b3d043e087813129f91446aa3900b082e4052242c48508f63c52284c421083644ca269ce871d11115e22b901d201112e67f084171fc5123630788cc88db3ad479193471d450fde16483f187e2108c20f8f2887e33c3c212915a87ab37144a5429781b649ea08ec46d023a19c212bc257094a12ac59d425796c2129c59a41a1925e154c49240f3a66a1be2021c04301e618d41a8404381e6010c09b875125b639d48e44139a706478c1dd40f38086))) (q (ReplayFast.packedGroup 6 0x161c8f640698012004402185870d6e0c8c9c191ed28e60d82004c0110086528c0048069079202b42ee89b4815b004403483c903ae0774004972503a608641ec80ad0b0e388c0dd960a815b00441e481d707760b9c3384069878e00241838011061a01a482d80432e4a161c90a86910d160c94906847a80d3010c0088009060e5c942c3858905fa0c34a5185bd077a478c1a58139028e1a44345868f038e16ac919857f05ae5b24b51940908aa14fc31785d9110601a40e889171232248c7b288f280d3235432d866700d202b42408287296a3b1c2108240815b092c0714069870a2b7c49589170aee37d425740098022010ca518009015a162410c92590c2601a41e490fb03ae05642c383f3070a4414224905080d3010c00894a3001202b410c861324b2087c2c48207056a4afc2c383f301c201a49f881471f4e0fc40a64069869201a2070c5dd0bb618d2034c0110086528c309813f0066045c1c68068815b00240088043015a0f240eb815901c24fc41a686910d160c9c98c812d241a13d2096c04329460c62070c011015a00241a4810d0086528c19040ad81c204b49f880ac829b1a9417b81ae825b010c008834d00120f1c0ba826b27e2091c95f8207077a04b42c48fa6825b528c2c38a390a060fdc456851d0a46502423682d3035e3eec210907b20450386004801106920384086c5872429038600480550022161c0708f5f07f10386008972500120f1c2c3826b05f63d9c123805506924afc92b82070086528c28183bd066a47b409f810d022e038443983a70b5204b44068569036e053438a91e50eca1bbc1bb92a306aa3baa096c2d3035e137c73d8ec303063ad2070c0110012161c02a813f006609ac2c480699f4e095c246400980220d44004858900d20f2414282c480d30044004858900d20d448f1804329460c141408147078e161c1de861307e60744394400980d20d2c193868b0d220d448f180110086528c07083c90af2483c94a8613046a002448940e180d2478c056c3c71a0901a60e982fb0022010ca5182748023010c05686b3249e1b0c008938306460382008c0ad00d2004409683072782207c8c880f9037a1d843dc412d80861accaae924f052e04b402186b3249e557490a83290d22160c16783c9103e0bd40de85211e910b3e02186b30d86493caae9215064a1a44b928583062219ac906857d08f647c439d429780861acc927955d242a0c9434786912e4a3d3ca04843d0afa3c7a008c0690b060042096d2ad00de2ec2008c0ad0086493c35986c300d21834008812d176246fc7954011843242bc1618010825b010c05686b30d861834034972500861acc361924f025a0c949f891e31c4647b41f0821d04d60ac48cf83c90bda47ac1d390d4825b010c906812d18da5c9435986c3249e0f2417d830b04d6470ca15937d06a20d2c46c925d03961a4434795f108e6510c29e41e99ab6276a08ecb410b322cfa056c11d03d24f1c3b8811d270607a410b8069278e010c35b832302da47640569365052e0ac48f6852e852f021414b41e98086047435b832302da47649c18069059e11bc186858d0aca07a41d4936500360d840178263110e16ca237c11d008601a405690d100861adc191816d26ca4e0c10a91d905c20a5c15cc1f30ef90a5e04580c301a202e423941f38bda1a340a585652299047615c8297079201a40f9811d2812207c17ac4bb01f211ca14bc2b903e601a418683072e4a502414b8351069a4afc22a846f08e50a5e15c8307061a01a40f980ad1b2e0a5c02a82f508df416c9c542f5a81201bc239429783e6010c0568296857307cc056806905ea5c94a04835d09320d449f8834d040e1a3c22a84730b061cd4308925921f60ae41f8862f08dd12662d7861109320154986883c8b5f0c840e942f583e602b40348f910dda16bc1a8834d257e0ca422a847307b6217c17a45af80d202b40f98f912812126495f80550b5d1bb600e8085011616be98684728933010c14bc34b0d221a2c14b42f58c2620f20f9c0ad00d2010c24c858305ea07cc1e44521ab5646ec33842f5815a010c29082f48afb48cc4234521815a1264034857d060e14841a492148afb160c02193cd061a07ce17a81f32b5653648f042f585ea0d32237c57d08de1a7c45b9247142a0e5458e45ad8dc2392a2becb7316922d8c5b5822f2b91148602182f50695126605684990c160d2c1a68055027e15947c4803322e63cbc1fc955689330bd402140ad8b1a01a602180ad27060c8c35b8069249e54ec070d1ed06c2098c92a4069808602b435b832302da47649c1806907ba0384a3f8565233e47b48e840e186461adc1ee84d1026a475ca8c406980d2182c05691d900d212fc29040ad80d2010c05686b30d860384306410f864a0f24682942b043e033443740e1815a043c24c80430d661b0c13583c923d646440de840b01c20f7224cc043249e478c1a8936f0046095e906840a8483095c12c82532189043e0568069021e0902224c355122d0906021814f8d665302087c10f015a010c35986c3249e1aec03484bf0a060ef419a824704d6087413183f3079206f40ac8c6d27e204fc086809509160d541bc875d0e1a053a087c0ad00861acc36180690c1a493c1a8936f004600741a5868f0d2223648f1852705f60c2c17f82910d66483406f80050892) (q (ReplayFast.packedGroup 6 0x5b60038159a3c60eca0a6c40f2a5e10d20a3cfd12842391a096ca250d05047e4eb89ed139227d44fd87111371043e34780e110dd03ce14880048087151402140e98d4e1baa072ceed0ef9038e2f6806123be195a070c43f0c5d02b62d890891f8a3ccc85e93612135025e34b86991bb101be6ec94951c3501a60379561282e01a2037cdaf015e2b4a034d723159d0116af394210241010e71094951bc1006e83391731bf2462c28689cc801b47ec8e4804906a1002688b824f2289001e004800700ea03cc1e44009800e0d443a883c9000e4e3c1a840078012162c004800723b200347b1938302da006c01680450445006e006800723b2010c35b832302da4e0c00d93fb2aba4a14074851b06c1006e00380430d6e00340b6832300125a9c9b291d927061594034801b250a03a41b085290b65006e00383a900860c8c0b69383279a0c3410a96871e0a006a034c60f0012001c00691d9008b068c9e6400d800e010c35b80092d4e0c8c0b68045278e4d9400680c301a202e4087860d2a750036003816d0646010c35b80092d4e01149b293c700d20f74306953b0019011600380430d6e0024b53832302da4e0c1a983bd066a4d94022802d011200bc042808b0186034411184c5048e11cc03786bb2a76098c205809506f21d7439892670626448a037c6b726ca030c06884c5005e159436f4045800e05b419180430d6e0024b53936523b24e0c02280e9250a1a341b092c70a5248e40064045800e05b419180430d6e0024b53936523b24e0c91b83dd001a54ec13584c8801b159430585b2800f00242c58009000e003418393c10346069416081d505be22fa006d725008601140039539001a1832022d725008901a69178217043e489a022c007001a00242c8858f08950036004923704320bfc01a8526800f001c00680090b225c941e4800903b20104906800f244901060d193f0802323341fb400d801200341a6800709910036194868b0d225c94004804300d20034a9c847108aa0d7444d400d8c1a01a41938325000e5c940048043246e149c103860b079207540ec815927f614fc347831b241a00341ff83db008a1614008804102ea437a020c04129b60fb43c285fb084e1f3425592d5012d010634b80410956317481540419bc63484a348be2802300446e58e2717f238a4a588d2a8023004405685fb0faa1e94a0b8c3e802303841f68ccb1b9e373435786da801b1a2c348853d0b0a16da003c009008601040348011061a0c44003834d026e01bc00695390aca226c2d9859126ad0036020972500220c3482d8009000e0d3403281f903d601a409b806f2b260bf40219257077a19ac33385910c5600341e393410b0a067c226958d03961e0c19a80e327f602047c4811e81c7140c19a85650a321aec04a848b03160d540728ef2800f0104008830d00125c941a4905b10de014400383252419001e0038846802301040348009008600441a6813701c601bc2d6814f021f184c44d40e38012010c13595391f1215942c88538802301040d7972500d200442d683491ea60c9c111805108e61a3c192812d07fe416ca26820705d2010c22593fb0a7e4e14318810f039a051c0a687850f161f3c3fc85fb13ca583407141af80821a3c19283492e4a01a400885ad1ea604b482d944d00124e142c29442812f025c4bd89fd132252644a44175928627044ba94991315038e60380e319e905361898426828f49840a3814d09561c020a6cdab1bb1051e6e5813987d2367a096c60d11590046194868b008609ac361801080d3163c004404185d25c9400480432766478c1a8834b245e04a409b86910d161a3c19395f100820c3417e831105ae01a422a840707b60aa49be85850c5e07540e594852d4614fc2c89357015204b409c88d7028e09440a68c050c7e27ba0a6c14d0c2e497c2198bc8829b302c5f08d0117a5051e0a389ef03f618fc4bc8dd71a6a1abc34c8e0c828f051c1058ecf1d95051e495925f123d04e61c2813912860fac1f68bc8827304e44f7814712ea08b476785ea828f375c1f48da8827334441f583ed04160abc6c4412d93ca04b40a394b50272082c4a041399256497c5a04069a41a15f2020c00906961a2c1a881332e4a4ecc02180110d861834004834b0d16010cb9293b323c648bc1a8813300221b0c9fd853f064e57c434782e9048e0bec185826500d20ffc7c88455080e0f6c28e85230552195c31881ab03aa04a40bf83bd034e0102070ce2b07da3742020c4730272010446b80e1195625e2070c313296d010607084ab0cc61fcc3fc87870f9210ac2e6804125b10386070959d01c6301a09cc47313ca051c09c8bfd1c5e10dc696414787d60fb46c1406986961a2c02191e306a21a441e380688273401492f8d1a825b332c673925f19d5038e6ec91a71c81038667a8cfd24be334a056ce2b1e7e34bc5ff8b791c6901a69a0853d039649f2008c68b0d223e242b284711f22115430582c8801300440218009270601a41e480e1015a1adc191858724de47b490a803309b60d8498c8263110d038635b8323278e161c24240ad80124e0c02186b70646004403480ad06c2476417083a3079207741d483ab06a6528c1de83352d6e091c131858724de0ec4015803309b6453406f93190bbe126c0708f0329064a8a070ca33138e581450040ad8646) (ReplayFast.packedGroup 6 0xdf66bd8d4906ef0fbc0f2435fac260ee2122c0dd04890d764fa83ed13910d26085918a8127024c1a442a9a89e41cc336427d8cb219c210cd409043200d417041fb889e0c620dbc5ef01c5069e69c827d1811005610c80150bda0532071c14b01c602240304015a81208641ef84070b3d003600a858b001906264f8863713e5024e1c983991a1d01de4d3838f1325003600a81b71dde0c946c893f1246e599409481990bda00342c280770c5210bca83869d01261ae43048fe70cda14fc24f9089254a26fc2b589d8812706dc19280151b223bbc91b93f1268259940cc85ed001a01dc31485850efe0f6c128853a80ef06dc192966523c6085400380770a4a35549c88cc480ef06dc00a83252cca06647779237001a56142f691e31b22001c136860b07e612fc03b855d1c123b6a03bc4d9031101065ee94952b79003600a81b71b2200340fd800726960b9caf0400d802a16440db8015064a59940cc80071b22478c9f893410aca3e2402080770c960fcc6aa800d09820fda03bc5910a7212fc02382610551010600a81b7064a36447c4856527e24d04b32819923c6001c135826d04c6182c325864d0cca16142c8804107e6067c0d383b92b520e340d5873300ee0f2c040930901250d265da838f178d0ca656a8de4864f008c01980352b0a0b840308441052257c4064922486431794300941b0bed0c666f292451a450c5e6ef8ca4860b448471d8e3d285a389a17dd56b2ac10bde400844f28ee1f4c272416b8bda03860b580e085e70324065865681c7193c0a58623019e038a178c6e323ba20a413a42e18bda05da16bca7905a72ea45e18bcf059f2b9c2ea42af817e09b415742c9ac6a5bda15ac39b14690abe58a82af22b610648a842af883e10548b742a987e62c548c19161222e50242298faf12190a963f591dd1c890a5e1769596836b5c6415f41a3834606d46ed4281840e099213ace452ac238fa132c69703d72074a0591dd0f960fb441841d3a842511c72341b98c5e173c31441b587d20fb46d641a387d60fb46c6418b940227eca0b89f482eb1faca0b8bc082db0e841cc8a8e822317944fd410f8d1a3bb442040ad815a42f41e19146802b001c0e9810f000e06dc19291e327e2087400a81111fce161c09f8117235e031c06d81cb037a509a088c10f002a528c0db93f10ab64abc1c3840d022218240dc4111836e4fc48f1810f002a156ca5192af081a0e1c10a85252682081c2ec848b012a0d544bd8977282e25d200ac1b7064a4fc49a091e3043a0854b32810f000e05d40b6813f255e0e1c08b91ff235e0e3406d81ab039649740de85e102221d1420885890afe0d7c29286b92006188c12385b3054a09ac0d181b5002a4984984904e82eb06dc19293f12682478c10e8215021e001c0b6813f255e0e1c08b91af01b6149420585890bb2122c04a81a306aa25b44be85c112d505b62c3810e82234e2c29d410f800e28ec088810f02da388c0db416d821e001c0db832527e2147c09a80d9031505762f2882e821f043c088d665064a06da087c15d03d609447f3815d03d609440b6821d02ea043c1a6813f022e160c019800703c63e2408885b1076646bc92e908922ca5b52088c251043a001c08842518aba1594359955c83d7001c0b68215043a05740588175021e0d348f681eb027e045c08d8033036e46bc06380db0396559492e91fb08e614d47a841eb827e046c08b80330aba159435982510765043e192886f02d6043a0bac15d02ea07ac0fdc60902d107ae0ba815d02da087410a80b1000e12fc0f581fb04ca21bc01b840d069a045c13a91af018e47ec05f4275843a08540588215017e003413680c901961b1c14886571cfd0996019813f04af35041a641fb82ea4fec0f5c16d000e05d410e815d042a157435981fb03d621bc01b834d09b6045c0db8251a35e036c0e58db08433102c9c2940901ba080a0f5c007043a07aa0fdd1ed064a0eca0bac16d043a08540ae80b1000e05d40f5886f006e0d3408b8565076646bc06380db274247ec7a841eb806604fc198417582da08740ae856502ea085400381eb10de00dc1a681170223044499091a483d700cc2f6813f069a4fc4345817707b648c20bac15d1f1215940ba41d39aaa00320bac4bf0c160c4c8c1415d82da05740ba800d00ea09b4081867483a349a45c841c7abce27d20d1c9f5237a25d20bac15d034605b410e8215230e17b442081b7064a1a4c35c81a30b1a196c2c08174834718241be4175a7e2001c019832502ea49740e585ed0d261a7410a85252682140c9d081a307b614641e986290c66078c12383f704d601dca2c81c70386277c568855305e6252c4f189f507321a5c46341c7933a27944d789e712820e6415341af933616644ce41a3806605d49d081cb268214ec27e85ed07ca10bc04a848b06aa25ac4bb8973215a25d20bbd37b0c5105760b68215043a461c2f680331082001c0d181b7064a1a4c0d78581006605742d8817501b2036c0d5956502ee071c84485250cae103c68495850d82194418982f11e4e417c984913e838f0b1c2b1858d0ca106de00383b28347001c0b68215043a461c01983b3064a068c0d7c00d018e062a0d1c00702da085410e83b3064a21048c385ed0d261acc3058525006609dc0bb818b8b0205d20bbc0d9018e0c5a0bac177235d)))) (q (q (ReplayFast.packedGroup 6 0x118c00d82f1043200349e3821507e60c8c95791ed0ac205dc13082630b6505de1b08687241e1e6c0bb42f191061b8c40082f110521f4cacc942104e9043e00693c7000e118c00d81f102525b840879607074f161c167410f83e204ec003800d026a28ec0a5832300360fc410a810f0d261ad43058587187216c42b182c7231503ce11c823b01e50df634b869906fa4b245504389900620043d287d30bf219fc2f284ef1bc10df65438d511ace234c6a241a7834e390a193ce071bc2150471942cf83c60b3a14bc883052d0b4e8ed81d2859f269c4a589b9122229044f640bd904602f215ccc132c56302214ec39b071e29ea14bcd7506fa355a148cd751a9635ec6a48d011aad006e00d93c7001909a69f0819d03fd011e19183fc8053160c149401b801a00a400d832323c608549f880472d4e0e22023c01b001a0c8c01491e327e247fc0cf800d0052006c1918cf28053011c2c6802883275a944174029808e1644014801b01c343440064029808e16340148047801a001c02396a708c603840c3843327050386023858719721a7c003800d008e5a9c2319246808f006c006800707e2081c8ec8129008e03845d68ba90326341c5e182cf0afe18fc1f789350aaa266a070c007001a006c1f8820723b204a402382972341011e02382d31759011e0239246816312e441b40478cf21a84020c82f13dd006e00d858d0036011c2c48eef07e2087410a800d06461aec15c86bb0082006c023858907e2003434f855f1b721afc40480b1000e03842c286f281c3078c0e890bb2ce23d32058d3f11dde087410a826d075e0eb48968591255e02c443d404780360fc4020800d0d76011c2c680ad81ce098c12f8591043a08548ec83df027d011e00d83f1043a08540068007008e013409a91d8809b28ec0704047803600a61f8821d001a0c8c35d80070e8a15842c491d90b22160c64391ed0b62496c1a9824704da0ffc9d880a480370fc410e8215008200341a986bb000e091c05680e7008e5a9c0878c7b009a3bbc9f88fb50b0e17b40f185810b6232e42b183af0e1600a4aea826904da19cca27801a805300a414e83fe809b0fc4023800d2d4e02b4073800708c6161c9214047808e00341f880ad01ce001c14840478d7600341f880ad01ce1d1402393f102521a7c1038695000e162c2c286bf1012202c3e7879f009a0e9a148c6bb0e8a1a7c0e8924681cf087410a8323000e1adc07283610bda055451d885e808f01041f88215043a0fec05686150cb61aec12382910e8a15841938277198a011c06480e6864f1aec020800d07e202b410a821d07f607c42b08219000e09b421a858b026628ec42f830f064d10d610c832323da0d8490786870c560c3e33280be852309ac13492ce81cf0a4407340ad87e2087410a800d064610d408780ad1dde461c2f6830e815b0fc410a821d086a0034b538323000e118c05680e50bda161c8ec8fb501af21b40c340ada35a5a9c63d826104c6097c10e821523b2161c00396a703c6091c09a8a3b01ae3f6c2d89089015910d61f8826104c6003410e821500820c8c35d84371dde4fc421d80e50296045c1c69211086910ee1f992ce886f0fc410e800d0646085421b80e504c6097c02086bb07be49bc0a5858b01864aca1efd1d9064603942f6802b07be3f540f9443780820fc410a821d07f6098413192d2854306ec31541f1a3b20032073d1171f8244bc8a280e703e20a8496843fba4060fec43c82e0886b097c131866e87ff16c428540e18296038401b40d7806e11142514041801a035cb53832323b24e0c10a83ff00820e262c082928083003406b838900824e0cb53800708c610ce10383230d76161ca7685e3105e071a1ffc00d01ae0e248ec83b1826a04ec19181b729d90e261f882070082001c00680d72d4e49b42c38b89105e17940a4d0d713cd035e020800d06461aec00381490c9e0ec435b83891dde478c86380d723fa0f5ca8483dd0c16370c79c841522550e26006800700820c8c1a5820723420e2468694171a0d0e26006832302920d2c1038297a81620bc2f289f68293010429f800d0646001c1ff8eef23c64fc41038215043a052407282b10bda45340a541498d7605246a58d9907120a5c2a243ff80820034191800707620fc410a821d01ca17b41ff8a3b246d0ffe003800d00820ec419183f1042a087407285ed0bc61a340038463040e003402083b10d6e14fc965882f0b2a21c47cb853687bf046c8a643b18d76352c6cc83890a8a558431c83b080830ffc02091e3040e0034b53800707bd09ce9f1813b01c23ed411c860b04e510ae9e285f687e34e0c0064041801a0c8c1f8834b040e476409480070b0a1a7c35f88090f3e10ac020818688571f3c026c5f7284219fc3cf84eb00990ffe003800d06460d2c10383ff175a491c35089ee87ff0ffc33c86a11a0e20ba1ffc6bf248e20243e78bad2842341a1f8c00707e2478c10383df87be1a845e0818687e3001c231818687cb179430143df8d7e20243e79247145a50845e043db8d2e231c4f143d39c8636b471f911f1c390f2e61c915e8787355c1cc8be4874f0e9c40e42b59ad635ea0b6c16d056a2f1a149cd5d05260a7215ac16d05690eee17b843b1c390a4e06c82932c250ee63a08660876348248cc404d97be01346a943a7abce01021c3c71d293d) (q (ReplayFast.packedGroup 6 0xbc41b9836705d90bc6ad0836d0f5d0bb62a98b0e85c731bca4a8c8885c3154463542d785ae0e7c1ce8a2685af2df41d08a3e85230a4451e42d38d3e1352167c2cf073e0e7447a42cf92620e8447b42a58aa60a4e1498a2b073a2912149c3a105250a762a98c8e852f154c6404293873e2e0a148c3a1073e2dea13ad56f2d062bf2139c00702ad097e48f88c9124108ee4938375133d08a604280c31f79087618785b2842b4b1c1b041fb805a00bc2f841f3801a4d3a0f8c9e3086226e20dbc06b024d069e50a8aeb011e2cda0cad04903274094b12418b801a5c5a0c2c195006d05d63d5946e82e725d41b6892682af055c1ba937282af00348e9414d8a9a356a0a3c6af045a59dc838413b942a284c5078713141904b600696e8821f004c1a58217230d039e3b5892481cb154c4a040e1924a152449040c5818a3de2069c97106d2266a05ecdd307de3692021d2971bc901066ab839b1551005614e8a8f072a343a006c0410b220fc4006804305e20052014c55b2471006e6e485091d59005600a8eef064a00349e39383042a087405e877d00362acc0a58d60803700540069383042a0c948ec93c7008200a400a800d1dde4e0c10e8215064a02f43be91d9040e4f1c020801b0b1a052c2f680e7190e0554465825f04c60e3490883af031644b433940bd8082164400680410b124f1c2c68db9000e006c0b681e30abe160c2d88c3921723d34056cd5f07b627b204bc207031500560208591002901be3e6804da346558200ac043009a0384006804d0086005402080ad27050136021800d278e010400d80070b12220c23185831872357c96640438b1a010200ac007001a4f1c231801b002a193c117822900860ffc1f88207103a205c3e591a3028e09d2021c015001a4f1c19180430452006c117864f000e118c305913129da069c2f18192808f081c417404380360054117864f000e00349e384630c16397c1178d5f290d005600693c7000e010c35b81f107620f7c11d80f30d1a0f841db81cb002a055a021c041000e00349e3801b03e2011c441812908c6160c500881d102e1e848d1804305c62a72023c041001a4f1c0038135027628ec0db804d042a09ca020c04100de3bbc19291e327e248dcb328215043a04cc023800d01a6528c8594047808201bc8f1821d042a0c94b328eef246e003404b877d0bda011a04bc04100de364400d85850b16157c6dc85b11872068c1f9915e80df0104006832323b24e0c09980e501a64fec0208585000e003419180412706476407293c72d4e04cc06994a32c0e02f410381290a7e0b5c1038265021e01bc34c8677012e372c6c284a5062e1192037c6e3100620a43d2956100dd043e1828e1681cb02f400693c700824e0caec820723b204a4b53801b000e024c0d183f301ca15fc2b28f8903f64492072c09305a502f6020801b017a003419191d927061adc07381370266085413180e502961b0c43f40bd8082006c00380bd021e00349e391d9270604a409b8133040e085451d814b246e0534b0382e10126220c6dc8445100204b43e98de12842376a0a6c3f3097e15740a682ae821f162c02040d38d6a1b0c13194a4817b0104b53800c80d3129c9474041821e0c948f193f12cca0874020817523fd01060878325001a478c10e8eef042a07cc3be86b700824fc4094966518f6081c00d800701ce034c12f8263026a05cc2bf838d03c609ec908866f2a76220c0c28069017905d60ba8c8683e700340f99607000e043c020857f23c6006c192966502da4fc40948c7b059d07ce0ba800d021e478c10e8207064a59949f8801b000e0bc40948c87071a09ec14841758b02010205ec16d15b236d405e8c148083043c9f88129064a59948f1821d042a081c777800705260a9400680e701ca1adc13185e30bda461c0f994a32aba3f3429f817503c601041be8e58808305d43718803100220a43d287d300825584037959d0bf107ce087800d064a0a948f182152cca4fc4149821d1dde03940a581550bda461c0e7921101ce098c13d8129040e006c00381f30bda2a9480b829682eb05d451642a5821e478c15293f1042a0874192966505260bb4178800c85db3bbc09a884102962a7c0064291910605b4148818514020bb48d442a5821e478c192966527e204a4103801b000e0c8400d810f064a59948f1800702da4fc40948c7b074d0a5e44181a302da0a5c1c48801054a30243a387e68643220c0d1816d0e8a0eec1c48dda821f0034190810f0b020ff21e9c6a90d4e37ea190c00d278e043c0f896e10252006c00384630afe0b3a0bbc4030641043e0bb800d07a6434408743df801a0c8c8f6836082ef05dc006810f0d6e0fc46a680e682ef006c1e981a302ee001c00693c72d4a0fea0bbc3d303e204a4006810f000e4f1c23183e102ee0fc410e80e7027e097c13183de82ef006c00696a502ed0ffe34c83191cb90f4e087924f001a001c9e384630036476409496e1074d043e006810f07a60ff6178938287a7003408786b503e20c8c09a94a51a9a0fc2087c0070036043c1f8800d278e081c23182d307a61a5c3718d5f0fb60fac6d78db32c8e364a1fdc46305a70f4c34b82d282ef220c371880110521f4c13a838928425662087c10f001a0fc40bb82f18d6a0c8c8f68d4d06c105de0f883f1040e043c00693c7000e) (ReplayFast.packedGroup 6 0x9cc1d1827301560b7c231813b27060dcc26387b30952137c1ca84b9186d137e16f8273270604ec1b980ab08c6131c3d984a9149212e634f8a810c7212e226aca3f072a30ba263d38307461e4a09dc46304e64e0c16f82910156131c56d84d5073e132419f8a190276005c2548c5d142d13569c18a05072a0e8c579446384e64e0c16f80ab08c614e2263caff073e284a25cc48b0fe50b7e34284b906e60b7c9c180ab12b512e614880ab05be4e0c25c8685093512e625c84bb8aa61c6a25cc0ab0522249224dcc5706e62cd216fc007052202ac16f449990521fc42638a80891717943e587d11a7a508216fc2ed030d036606c82df054109ce14882730a3d121660b8395146d116e25784f487ab003427a4387841e20ba14bc00d12b50a46148800d052e0f541c38c59073e2a521eac0ab001a0a442a983cf957e0e7c64643878522003414b874905fe0e1c05594df101e1b941e783d51936291cb348395090a25821eac4b9073e005c24543cf8522003414b84bb0e910a5e055849905230a4435d853d0156118c148c291001a02ac15282910aa60a5c05589ae852f0a442a980ab052e0a9c5fd42978d2a20043e98bcd001a02ac14b83cf18ad0a5e14880ab070e1a7c00686950b02231c14b43cf815600341538c8e8523061c148839f07220f3c30e8a6a879f02ac0c38291073e241ca6f88110f92203c3c488090f2a1f3c22d4291a9be20240c38387001a1a542a483cf0522317c26a9669002e25821e7c54929be20443e488072346203c37288090f2a1a7c0c3800d048e02ac1de86950a9e0a6c17f849b0c2a0f54abe90af0f26137c0468f792b8235fc254863b0c7a4ebc23080f10b320bbc1e784390f1e1d322a7d4df10221f24407878910121e543e7800d08b60a4a2a4c0ab08c6061c00682ce8a83083c96044bba9de1e3405584ba8a530bfc55845058aa2154c6c14499abce061a1c3c0ab0d763e240c38387074612bc006895d001a02ac1c38fd9001a1a7c1d1828488c71e3425d94ee87ab00341ea4387870e02ac00687b106ce3f241ef8dff12d50e1e231800d01560e1c16782ff1fb21ec434f86bf050a2024407957d0f9e1b944b0849912a5118e231852908c602ac1b38fc9030d118e00680ab08c60b3c9e694ef037a03e40f04463801a0e1e0558fd9030d0a1634a86bf10120c8464c84d481570a149c180ab205a1a542318373123a23cc1cf8803103a1e943e585872caa0fbc095838688c70a149c180ab205a161cb2a85c112a502ae23186bb0a7a02aa1f1ca9d0a0a558a170c5e507c502ae14293830b0e050417094fb2252000c7b380aa85c30a149c182cf050a4e0c2c382e08a6b5c0c0c34463850a15049c184630b0e14d22a2c9b107d227022a0cfdf0f1a53bc9e081d703ba0e8c1d480df014e12d401093bb037659d229ac2cf2c0a5952231c285270614d42c3853905c226c423189c085c31a541708187103a37143e592612a7d0b860c382e10aa20a9c629453d85fe23749cd90ae8a730e8c1fe4535861a3f7c3c693c11ece2b141d183ab10b259d40dd84b527750f5652694890f650a1614282d3800e147a142c587001a0a148f387b107aa14d429489610bce1a7c169863725061f3c3f185f50c32254a29ac3d5001a1ec429a836712f225ac2ba83de8a6b0f54006828523ce1a544b086e305a50f5600683d5059e3d9c17f8c4f2afa14d41e443d5801a0f541b3896b08c60f7a1eac3d505fe14e21eac00d2e060f5229dc4b92bbd14e67b383c92afa0afc29ad20d10b114a61b3839f11f114861b3896a87bf39844b643d5859e061a142c3d5060e53bc9e0939b050a07741a880a70a3e008429343d587aa18cc13982cf07bd0f5613983d50a3f585cb0e91c487ab00343d8851f0b0e00343d8830d0ce2127c1ea451f801a537c404858705ae061a1eac5510d761a541ea8f8124c2534c4d4405faab6017a0a3c5e5028d1476006918e8a3700cc8c9450d8d2e5bea0f9c1f32685142e34b8e1e8a130c1c31041b38366299a27ec6a90e1d13d647b8395129d137e404880f0e2e1352246c48d18bd135651e965f185913261cf8391141113160ff9653010a027c43984970d1e052c0b793e0802f5c6c00f80230b02005c347888927c1005e00b8497088d12ee9e091eb01f221621a2c7cf068912e61cf839114e512be1cf839111f51276146800489371f3cafe896089335c442468c7f18cd1236649871318dd122e55f8acd18fe2b2a242d57d18691206421883f12c62eac4ad445b9c32116a23dcc5b07de31aa238c639295d116e2a994a9094a0facafe85990b3a116c40a8426868b0fbc1a242d7a9b60b5a237c8d52b5e19d2236c7cf27ea55242fd8b4504162f7a231c55107d2112222ac37112b5114ea5793db0c665a3a226d01b1341112e2a5924906e2255a224c6950dc6202480786be888b2a34b2d443f89e255bc534890488771a8c3508ba5196910de35d8d6e886b34741b980e088672bd45f643ff8d1a46721feca1d16b20e7c51043fb8b72587c24e867084fb46448f5927904f90fc61d1967487bf1a5482c43dbacaa153cb808fd8820b041449643bb8aa6256a1d8cb7b072630b21d3cbb718dd0e266338c5707d23f0a02fc05f17050df65c083a114850c8651f965f185d0c3e1cf839114a10c161cf839d143d0bc608082c485db))) (q (ReplayFast.packedGroup 6 0xc06b2a849b2b2217dc33f84eb0682254a157c02d003a08920ebd4232cda0c02090c00d02420abc88e885305de3d9c1d193c103ae0ea406f84b50b52582c14a8633118607f490e8ac711a2136429e94ce85df162400686bb2e6617042c38fbe855f0abc88e82ef07520eac7ef912d2c1618cc35d858d1f124942187d51501460782177c2af223a4f041778345002d0bbe88e8121055e1aec18785650a360eac1d493c11fbe1adc46884d905de1bfc2c280df080e14cc62195ab2c150bbe35d8f89278247ac93c82ee861f0c3c2c78016861f0abc88e8581024213441d593c11fbe0bfc35b821b061e05541ac82310b1e09f2187c4d127ba14fc2c783d905df57bcb0542af801a0abc21b82d71f7e5374b1742af8b1a003435d82d72e66154c1f582ee824304842c88121055e45f400686bb2e6600341f5844b05df400422642af82420abc17f83ab05de0c3c7ef93c103de1bfc1fd83a901be47241908345834a53ba190c20704c61a7c1f986bb0ac632e445b83210066161420690891e5a45c420b915e8643056cb3c96850b0a0a1a187c6bb0ac632e425f83f324c20c4c8ab42ef8b1e0482157c6bb001a5ccc16b87130c3e3efc2c090888243048415786bb0c163f7c1d483ab225a582c319858d0e8a4942157c01704da084c09086bb0c160e8c7ef93c107520eac17782af1ece142406f8299096a0a52157c3f30d76158400b91eb081e49e415742efa7820bfc2c085870d7632e42b183fb23d64224207927922e23cb420d918083fb098cb00878c8243048400686bb0876112ca8b86bf10121e7c2c68fbf07da59bcb4189568243003422685e50896005c103842a808b003402294df1012048424682ef27ea03c423d41218f9e07f2022c00d0a0a3f640909167008a26fc1a288292ac1011609086390d2e12a424c948f0f9e0cfc02241fd830e0cfc1a0942103fa270a182c7db10520f8a177cc6f01e231aa0c6c69f0d7636e435f88110f9220243cf818705de0634078896285df0cfc177418d991e31e46358a490b3a0634a0f42ef8f3e1f3ca1085f72ce219fc1cf834109d62a8a16bc45513390b4e018832d04725292166c00702ad07f634f94df248e1b9c404833f0cfe50620abc0a10b16055c050858f2dbe07f4290871307bd07f6b6f83df0e26254a0abc591014103c6a6f880f0dca1f7c40487cf0d3e1794aa48a810c72104c300400b806a4f62000d5c11ef235fc9da8c7f03fa16642d080f1059a0bbc932874d0002002c3c791e908724eba08bd1ab249502860508157192e0286050858d022e0b4a149c6cb0ede05941c1427394220e5458c4117822e0034190411784e6153c149811706ce0c12149c54f29be20243b487cf101e09cc006869f01421a5c186829306ce258445b8187040e0b5c3f0837d061e597c31f8c3685270284a6f88110f92003434f85491fbe4f040e692510c6623c4b05849f096617344398793248d09ce006854f04e61aec67742738a6a153c13980a1001a537c2aa818705da2094149455585fe0a3483a943b10e610f4af7862c8a931a5c2a443218aa20f7a139c00d0d76153c677800d0d2e537c404827306ce536c19042738d3e09cc923454f8b12028229ec53f24a114e6127941c860b00344b09669001a258434f8d3b18dd045e00681171f9e30841828539073e1fbc52e43058d3e0c1429e8b932b222e6208bc00d0d3e1a5ca6f8549248e203c08b85d312c20e7c5314549801a1a7ca6f924710120c1451b971316e914e634f8697030e20047e785d30a7114f634f8bcb0a7333acac88cd08a6b160c05044858c722a22218c28d06bd0df67ef830729de1f8404e8633277612cc439430f9fa2081c3c6827b29d229b451f95f72db50bb61be839f06fa0e7451442a5851a125ca1d887284e70c3c24241179b46309a050c273001a0284003843081431aec139800d002e081c15280a10eda4ae41768881043e0c949f0828d27e2045c1af82e700c1137e2ce8aaa88c71674ae0443188620dac5914431a6ee32c2176c6bb0eda294c1b68b5e854b001c13941cfa7e2062c19281ce853b508443387cc852b3f7c9dd93c10523192c0ee800e816b02d47e84273852209cc290429192a609ce64b8291002e081c14a827312c2005c1038fd10f9a468c6b5895e84e70a4400b820704e60a561cf92b884e710c414a8273002e081c34f83eb053a5a2a139c017040e50843e9880f29be0a9417682ff002e081ca1087cf0fe209cc238879319260a347a193c101f21422218c5870d3e005c10383eb2e065a2a14ac017040e4ae2148c8f706ce23e2139c69f07d6154cb4540fd98920e5c52340ab885e09ec317401788c602acb8680ab04e60a4400b938314f9005e139938301560a4400b8397073603f4ab984df2bfa0a543ea84a50aa61f2411ec3c10b99005e05582910e4639bc26f8bbd0e2629fc00b9573094a08f421885811505137e05582910b82161c53f429188c60a42263c99506ea2472224c3ed08910a4605586bb05225cca25dca2329bd0a4613993830522131c055829109762672263c4bb08a912e68aa88fc85230a44231d38304e50b7e1f784ee8523161c14883710a690a460558bb9030d09ce055819301561aec09dc00d180502ae14880ab04e64e0c81640ab85220b7c1399383015604ec1b9895282772bdc1cf8a0c8157) (q (ReplayFast.packedGroup 6 0x12fc305822f231206368ca8df71c7104fe1098e14824358ac09f82b881cb1a5c40087d32842031c651406b81ca01ac34b88010fa60394a10812107d62f52072c69701ca07946074121841e17cca718c6081cb1a5c22e81e51945035e25580ba80d70fac6d74011802201ac016801d01ae088c9c181210b160392090c06b0022035c35d8f6b031a0e8c44888a310da4b0206bc01100d6003406b858b003a00b411380e58b12005a06bc06b0d7600343a583a30022228c06b406b80d6001c09081a12e06039403581210b1606840d78011059e1af434b8803103a1e940e8893f2e6a24ec26680c709de0ce42f987dc83a31a5c40b92d5041e117406384e7137a24041d1898302ca5a4a0d7c57f01c906862c380e48293083caf1412180d60e8ca6f880900221a5c3718de70241041634b92c281cb01ac00380e52dfa041403583a329be202407280110292536c5be4149a9be20240c3839329b630ba090c931129e0e4c0c3410580d600441d181051896061a072c121077604842c78011059e039429f820f08ba031c1f3812924e64fac0a4412180d600440d0818d29be20241d18121073a061a0d0c58d00d6160400881a129be061c40887c9035e2e0c5c08b7b27f21664ae081cd279a2e2a0d7c06b00220e8c62541a180d60e8c2c08011020a01aca6f81871022017c1c983b10f9230c42cc93f92b8207349e68af4831b24c41b98912827f11744b04121972e253a08dd2e71279045e10780c681c310f410140c78d2e5962035c0c7001a0384035832300220432070c0c70646003400896a706964764103905b02520154032959303f2038408b94eb132e266c5dc84ba822f004435d8d4b29be20243e780f5926e246c83889a081c31a7c008869706ea244c1cc9487281618cc315892a80d7031c006801100d6038425c80f5022e2024a6f8d4f126e246c0e884d1041620bc2f19138822f1a5c08b40f5801a004435d837524d206840c340e180d6031c34f8323001a0044b53834b23b2416c03281f929d603846a781af17e903861ba8913123e24941cc959080d7031c00680110d2e0384a6f880910221f2407a84b900d6045eb89893680d71a5cb89806a81eb031c00680e129be20243cf87cf06465a9c1a591d9040e04a407a9421134103d61ba825e818f004434b8117126e03d47df80c712a20e74107881d105e477490b868109ce0d1a063c0f50022031a08bc011171e03d47df8551089103d62c382d701ea0044391868481eb0b5c2a980f50b0a266c61482d6820b0e742a040f580220dc45c783bb030d03c63e7879f2025031e0c38337155d01ae1ba8ae515d2452c501404599422582008c011000e004451d80450b120044003806b00224e0c10b820723b20154191800d098e1a7c063877d0bc617dc3e9880f29be2ee41ba85c1123d031e35d87451e3501ae2c380458022001c0088a3b0022011403596a70b22004434f9383040e003406384c680d70114008869f0d764e0c10391d900aa0c8c090806b0b1a04fc8f6811b01e23e242b28bf50b2a5cda078c1e30d7636e42af88b70e3e42ea035c04500221a7c9c18207001a131c03580c7adfa0d62035c011001a12e40229383042e081c8ec8055064604848c3813500d614fc07086b70a3a0f74449916880d71a7ca6f88b7258220241cd87cf188d01160089383042e476402a80452d4e04cc913859100220c8c9c191d900aa052c97c8207001a0c82022c011001a1a7c9c191d900aa04a41918045190e4f841a286bb1b72075c92340458022003425c9383042e081c8ec8055230e21042f6913901c210ac96085e507362682008c0450b16004403582ef008a0e8c2c496550aa20a12035c5870089004617782ff024246e402282ef05fe04842c383c9043617742ed93350021011609082ef038a011417482ff020a03d4350806b07b61afc40786e5231901ae2c780c6808b031c022882700d6163c18040c7808a0bbc09081c5002e031c17482ff020a03d431c86610fe6202ca6f858d07b5031e1778121038a01ac08280f5018e0f6c07840c7808a163400b406b808a0b1409091b6808b0bbc09081c5008a081c082941701e90116035859102420bbc0e2806b0b1e0112035c2ef022e0bfc09082ef022e031c14c8141031a01ac1e4412789b62fba035c1c5232247ac32b907504260e8c1d581e1287603fcb3a82772b0a0d6c1ab88d109b6049c2c1806a831b048417781c503190a662c680c7818e045e103881301ea045c29f84350d6e0f6c9f584d100b2321207ac92906e6257a063c2ef01ea04840e280c7008903d604480c3189d031e09082ef01ea0f2410d80a70436084c16083a30692031c8c88299266a09dc1bec6b710820d6c1ab858106fa53b4118817924ea30421a4d1eb10b103d609082ef01ea0f22053c0f9014d03d60e2919123d6195c07a86bb097e32e42b1865d0b020d221c1c441080e58a21bec6b70a364f7426c803685df1aec7b582ef05ae154c226924b10120df4a6e8fbe86fb1aec22682d70aa6492c40487cf0bca538c1b0c58d2e650a1634f8285095e061a1acc8b70bfa27121a2c6b706460d2c8f6925506c10c8635d8db929be201c8d188090f9e1a7c26385fd284236f49738dcc81c303841ba8d5882431aec090860e86030f6ca6f88090f3e1f3cb2a869f0bfa0c04923833f12a5) (ReplayFast.packedGroup 6 0x1f2c3f8834310620e9c62940999ab61a5c18b86e3013220a4a2a81ae817b02b402380110d2e066405e88170fb227fc4c98a01165a252a05ed2390a7e011c035800d0d2e02f440e87cb1ab603941a1940b28423772072c96118de31ac14f8b7c817b003407240ad808e03dc05e830d015a4f041d483ab23d621540fa40ad80d6003400880bd2c0e239407b8141015a047a0c6c531132503ce6388d2311da2f92056c3a32c0e00344728583015902f607b801100d6011c07980bd00e60ea41d591eb10aa06da05ec00d031a239405e418d801a1a5c91c853f01ca04bcb9a838103d60a7c107896081e701ac02380f7002203cc006923902aa0634097973507020a7c978418d8a7e03920aac2ff00e607d404e881e81cb02646ad86970dc61fc4072896118ce31bc3678c6a81cb1a5c37187f1018e17cc10783dd17c22f7c3678bda81331a5c227962b03ca3772023c06b01ee004404c80472c0e0c342b280e50dfe0eac9e681bb075219c489680df26ae213c582968481cb581c006814111ca039408fcf890aca047a072c5832c0e00340a085650d6e03949e083ab01c647ac2db84d90bda1c2c29b40e5ac0e0034472960707460034056c0e5015a09da023c0f7008e01ac0088155037204967c4856503460fcc0c684bf22ad02f634b881d0f9603946a18c652a9202f40928320837316440234155a47216440aa8073034a06de857820702d7477441785e5035d055629f800d02aa59c4414816b0d2e47740f283431ab631aa0aad6711052055450d816bab3a55840d741558cfe17943418c6b035e0f02052c31321b5011e023858300d60fcc00681410149054628884d2808f01ac0088047001a23947c489c907da113a079c00d11ca050402d40ad8d2e207490b80ad10061e940728337292a575c10792b681c70eac0f0943b0586086c468886909b605540db405b9f12159411c404780d600340a080f7008e01cc02d83f3014b075c11b84bf0626402a02dc3a307560ea491c853f001a1a5c1e482e90616239c21e82030c66054402d946b0701016e10186330d2e016c23980a5004206e42f1967110061fc43d2866105c6356c1ee405b82d60f9c1fc80210372178c50d404780d6164c07b919123d6195c04c806b2b0a102c1d183ab078e56a40f08855243a03fc02388d1215d011e8c891eb0cae00340a0820308d203cc2f185ef01c6011c02d40f3800a03cca25827086671444742432da042406420d8e8a846f351c1c040998132161403588391b72157c00681410022239404c8583023f068c303409980d620e400880990b22047a04cc8390abe36e4006814111ca16c461c902680d716042c7858d01ee01aca9d82370dba493cb03953b077a091c0088353079209ac04c415b82be1032013c0272426056a11bc0f7075601ac92796070b1a54ec91c801106a6078407f81a1878e16c41de824709f642240d08263097e0dec1898763227e40848888f270dde4a2a100c37b25264a320d0c5b1211212fc1bd83130ec644fc8768c331e4d02662d884bf21120dec1898763216e43b479386ef066501ae04c80f7002206842c6858f061a0034035827d2781068604c80110b1a06820fac2c1058a07d41f840998b1a0262056cc951802083c698409981ee0eac07b83a30b02163c07b83bd001a091c0088353015a140c35b84d104020ea41b0830d065a4f040e6881b07b247ac42a80990ce20b04857837d0c66188c32096e50e1647cc9ee853f09f20eec6d28daf1b3a1a9c11b43bb879a115cb83929306f50cb6008832c876b037c0dd84e104050d86196860b012e14a2196c00d00d504fe196813e86733cd4878906b213a452407683b48473182c8144205841e0a72100c32d0472475c1008204866f322c7108d2917ee17943fe431b8b6230e48c542ef8c16158c16384bf031a460a124c20f02ed065e35a868d0d221dda07bc3612c0e03dca51924f032e0eec4df8337138d065e4f3814d138503de1b086b501ee1b1429f8d5a82330bbcaa440f786c21ad4b0380f70d8a156c4e189bb06b2271a07bc3612c0e11342c09607023216c484480f713d60d644e640f78bca581c0068697032e0cdc4b189d50d6a100c2a38dfd06360ce412480f721ce098c8bb41978d2e27840cb89ca8233279c08c869713a227e422ac547247d11364e189bf1376097c4e3444b87da10d44b2436180220d844fd83bb139111265618d0e86c3003400889fb054e0d82220c3eb0e32386221dc9ed25ce275a21cc3eb2c5502d610780b4886f179428642ef85de1f5221ac69723ba20741a187cb0f4230ea1c3c5e5070d10aeb7c8c70880f0cfc1c8839f282e29d21fdd5f709a90f8e5278c3d073e29ea0c8c3ed03210e4e1f18b8d072630f21f1c39d07222ed219bc4ab066d0f7e25584fc87bb0e1c5f143db841e505a1e0c45d17bd04861f6812087770fb46a340ef81de191c996435985f60b821a5c59d0b4d0d2631c9486866f1a5c190c639291d01be03795488603153435384030b3a486a177c7a509d90b5e962954885731a5c227834305ed0a666bd8397194506462558b9529ba57242a687850f861fc4b58842d0b9a198c02e80ed078206c40c84285894a324213bcab918e1049609284a919fd097e255859d2dad08be86c90db08363df20ebc1af2b3a074634b84b0835f0fac79e41a18c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c86941138af6026e083881e801f0014056924f007a0e8c8f592392b1646440e682190a7e19c4319809b075656a400788550b2604941f382f527ca044a092c1250d0219f42fc87cd0faa468c3d286d7087e0472092c91f11e6201448a409b87fa1a5c1048db70df5018691c953b000a562c056924f028200f41d1821904421ad41159475294214b40108031006a145c26b8b2907f2018431986650226049404d838128421a9ca0d83e4824b050402f811f84aa0964741411382820884089809b053a0e02089c1410442082402f86fb0b320cb2056c03d074654ec002822124721ad42ae80ad023e0bf4333866b2aea342c0cb96cb0c5616042c683ff09f616c446a9399022609041269583017a04842e18aac82433e7476a41138b62044a08fc03d015a0f22089c2212112026447990a31fee060483f40ada47215741d183fd000a088435a86972b160eac1e383d909e619c4296809f0c6624945608920813f027c05640f7813203ce1f99261045d02f684f82531d6d02b676c8ec91d89027e12a824b04b23b7204cc1490131026e7f88ff308263fba04cc913041a24c202fd735252239a2021c31321d900f6a9d860d000b0044002887f000a00bc015801d005a0034b0386b5007a4fdc02f86c52a3214fc2ad80430b16349c42e925f07f5017e002803d001a4fdc451805f05fe41d202fcce11cdd010e00e802f07f200ac0a180430b16217201ec00527ee00f48368004807b581c00280d1018600bc015801d001a48e420591c9007a162c2ad813d07f2217405c81508087030c00e91c9019e00ac04485890986054201ec005010a02240218005019e581c068803d0ca607ec006805f271202641e38005003a003401682270186472491c86b52c0e091c1a9827104560d6c1ab86932e42161404d88b911d622a431f82048137021c31b8339013623842cc88de81370bec2da409991de23a445383db12c1017e002801d001a581c01e83a3018603340158697027a0784445805f05d221dc31b87f480bf19a4002404385fe0b0201ec0052c0e0344067808b0112195c3164005801a004402180052c0e017c553858b00220034021800500be581c5538feb007a112404c89ff06560c0c4f682990136179c31f86cd10521f8cafc827b071a531c0b181712e660a8c4f1409b8b322a4204cc32b06063d0c9f0828d01360ebc04c82a080bf581c006830d07464f341c983e303b207541d481db01be017c0d281f480bf0c340f7960703765a142c793bb0b2217b40a582511f120fe493585850346146c1e5403d871e0e446284005807a010c002800d0b16111454484850b121794b508a7c800b010c01e800d000a41ba023c63f05390016021803d000a011c006804512a20efc4af925328a9011e0218397067e505c4d04005808e00f4021800d00be0cac9f0828d075a001404c84451512121404f9561040e20b4a62957c813f0a3400680050132505c54440998bda05bc0a588d1013e07fa02fc03d00860034ad34047807a010c0068bc51882003407285ca807b0044021803d001a011c05682ff07464aec1f14047801a48e42c583a300d60ff201ec00d007a00444b2803d00860e441d18011132500f602383a300860034a9d923900e614fc0e69275007a017c2c8858f0b0a06948578207017a02643ea40bda84211ec2fd40998f4a1f241c4922d0b9a12ac62f405f87460f5201ec07305fe0a6c1de800d048e0e441a0839f00be16442c781a5022642bc13682631a22000c7428fff1ff200f416591e880bf101c3d9404780860ef400680bd247214fc02383a30682017c1fe817f0b220ec425283eb09fa0264927848929b61f0c3f8848081cb1a9c31c84ab08c902f60068011015b0e8c1c9404780860ef4006824700220d4c91c83a30a7e017c1fe86ff075616441d480df08ea011c1bc83b10eba12941f5877909fa0264927848929b639243c285e90bca10142134099886602ec63c4047873a0e445d38d1717662ebc1f580ba8087003400880f70086011cb039649015a03dc0218047061a0eacb2483a3013207147b3904b096a0a540fe81f5158e16244424099808e581c04c40a3899e4c42023c0430b16011c021800d002202b400880f7008e028c1d18073039a00344b280bd040e031a05ec2ff0d2e42bc15f808d04f602f41448a7a817b1a5c3b340a3808e004402180a3001a02b62c388e48147011c04cc0f701320e8c008800d0d2e207490b844b01e502662c38042808f010c2c5804301ee48e4023806b8bb601ca023c04301ee48e42ad800d0d2e011c09784b10701011e91c853f1ab6528c91c855b001a1a5c02382e90b1205ac40e86e30fa21fc4035820f18de46346354047a472156c1d1800d02821ad4a5182d30d2e16240b5881d0fa201ac907804680d72f8c5ef82e117ad011e1f98207041e307c295404381ee00440358047015a0264b03830d0746010c0e281fd03ea2b1c05182808087003409083290632010a04cc0f7015a011c03580110d2e02f404c881d0f960e8c0728207023e272409284e703a5049634b881d0f9613942b88bea823f081c34b881d242e0034698811f024a0634aeb41258d2e207490b88030f4a0034a4a82b70b0a322a08fcc710a62348a072c2ff104e049204cc0bd01ee011c035800d247214fc0aa80991ab61a5c40e86e302d6) (q (ReplayFast.packedGroup 6 0x245435a86c50a7e001448f83ed1ab60d0419f827f0bf5010e00780270d6a010c362853f000a4f041d180a3026e03c44ad820d137e262493089af1042500cb1b858513b103c607893c1039a043a09bc3ab07520c1c89693bb023a0c3c0fa411da25a4eec32581bb10aa50ec25e94ef0516190402c82f4821f257c3538b9f0b3225642c284f50b060a9c4a940f1841a4f040e6810f07da03c43e188290b9a48b424f93bb0c664fe4a2a89dd0b0626ca087c98307220572051c92527820734362853f01462bcc58186a7173e166457e8585140a160c1ca82a715ed028e9e081cd0d8a14fc05183ed01e21f0c41485cd093e4eec31994551251028e29f8b17168a0e4435382a7173e2cbc2c1811c8087009c007829b000a010c0a888450146043c6f4836f02f5043e0c6836f026e265a051c84502a2246c0b780a3021e2be2051c3971ab6247a021c027001e48e429f83a30086256c0b589bf07da0ae2021c005247214fc1d180a30086258c91c853f031b04dc4aa4155a8ee19fc50d4043841a010c4e3899107da0e448ee404380860e444c1813787da537425587852b9610b2051c9250536028c57c8b07021f223c0c88d5a8147247c48c83911ab5009e0078005004e0c8c8ec810f006a0c8c35a924f01e5009e00786b5000a00f492786c501460cac1d784f30a5e07049f08026814704dc00280a302a21ad4362853f249e05544ab858112be25640bed2e725d243a20aac00502a21a5c1b789992b4e26844bf82a70bca0c7c4ca8dfd0b06266a09bc0050146054435a86c50a7e493c0be858f0b024f240c640a38d6a1b1429f80050746493c2c093c1039a028c09b895b0d2e279c4c489cd211222644ec4137a49e16049e081cd032e08340aa8136832f31cc5cf86a70d5231e2051c69702fa063457f8b4d16ba2c6c5aa85e5063e168c051418d96962e7a0bec6a70d522d420b8c7f12b7617320b5c391131105562c784ae826f493c34b91dd2bea0fac2c689aa824b12ac91040438d2e010c0e683c905d222ba08dc33d170d044eb3782f90f45017e191805f02260d3c11980f5a4aa529202fc3232706476409b8133250a5292007c125001e1ad4002805f06461b1429f80f5023615744df89e707da50843ea87a52ade276426b92152706476409b81f28237055434b96a7133a250448382eb056616344d740f580be001407a811a82bb47741f6815d1385046e35a86c50aba0c8c90a83230d6a4e0c8ec905b026e019494281f9042903d6007812500be0554b53924f01ea49a4b38882902360bac0b592e72d6505aeb388773078903d6007924f01e9055635a86c50a7e00140aa8b5d0bca50843e687d50f7e1e940b58b4107da4a84278416b96ba0c8c35a924f169a1ab420186050456529409a8233069d055635a86c50a7e00140aa817112260e640b54171964a2cac1f681712841055600296a7141605520b8c7d52c42476202fc125001e1ad400286c50a7e05f40b88197031a1a5c1b7839900be25520c6c19712a2265c1ce8d5a82fb493c0c6817c832f24dc1b78930831b00140a8869701ea0dbc5c795f512ad03d6002899901ea060610887cc82fb0014570815102ab493c002815482f715344cb417182a22b840b5816f8a9a247a0b5c69700be247a0aac6972bea24820a8c925133a0dbc4ad413d91fa0dbc47b4125840e4e0c092411387c203cea509229294902d635386a91b79017e1f682f680871a5c6be400f800e48e429f953b000a0d4c110800f0746010c1d5803d00be0f2443196152aea199c23a85852ebe493c05a813d218e16440be83f302a249848508ecb2196438483e903701d60b440d940b5800a48e4a9d83c92aea19ac2c2975f249e0e8c1d58221077a00441a98099218e16440be83f3070a03cc83e8523040240da02fc043001e001411092390a7e562c089924f016a04f42c8801907e6498402f41518a7e04f400282210a46052433580f282930d6c04f413d8416092c1068b8712c22df42da94db0fb502d6089924f000a0e8c81980b50b22099205ac0b50b220e14b154113aebe48e207dc925124224a4220891c816b25841078aee8087010c0078113000a006405283a301320ff4a058961128e382c4e240a5874654ec333866b05fa58540028221014a0264a9d9575249e00141a980b50b0216c4844812121463b5486790ed21e240e411f80eb05a211f401881b302f641fa05ac6b5004e160406d81c92112103c76a90ed0836439a052c3a3000a02d2021c043022600143708e4b0442006404c83a301f6160c1f99261014903ee0028099028241941fe822102f247741d4831501f622d47284043800a044c3708221249e160404c8e4b0b1a010a05ac8f3122a246448980b51255049600280988227044c1e440438b6242240214113a32247ac0078659247200f48f581130ce102b67f6825b1d01003ea9d83a3007a086400785910b1e01843359575015903de1258094815b001411080f680c30eac1e481d907520ed2007c03d2a760e8c056924f001e0bf433382030756211c21e84430b25003e00783c880bf434c12d8eca801f001400c80052b160884030809f007a48e41d18219015a46448f581130ce218cc002958b249e050430a82210a7e1ad4007903509ae2154b65858307e60e1423687db06665cd41c0805f1cd21a9c1f290cb1f06) (ReplayFast.packedGroup 6 0x242ae806700c216441f98011013e05241ab83ff0a32591400a40198126025200ac01b04aa096c7be400f8082581c00283a90756003c0a094fb015a005405283c8802b001400c958b23d6215400a81a7000502b60208005001e53ec004814107560ea41d187492a7602b41e488630cce03844f7946d13e102b6b0380050032562c00a8926801f00141d192390aae160400740938496094c7be4065817a092c12c8eb8808348e400283a3170a01042ab809305d2002440b91a300ca22bc4f940a591aa44a40014093a47201042ab800507462e1429f83c9039a021e00488172346019403bd235095627ca032ce2b2ac2389a020c8390b1e00b641c858107460014007402b82423e7456b4015823e02b2008cb0116ce51f45b2400f92ba24244e7898b13b61a6c7dc40098d321a6c63440058022003c43f80090b160054004802b000a161c1a24015802a162c0044015816200240618015001e004401581290d2e4e0c103857f0b12161c15689ff13723f4417287d30082200200ac0c3016200240158323001e001400880152706081c10f821701e61a1c8ae802d0b12161c2bf92af039e4ec406c9287076e036c223862f0c52513431980650c1e43ea032c29d16dd0056004802b064600140864009805601949c18217043e476400482b10d6e081c191800f000a004400a8345026608c44ff8fd10f9a468c2c289ed13f637ac4f14015805601949c18217043e476400482b10d6e081c00780b10646004434b96a7026a08c44ff8fd10f9a1f4c8d18801016a0ad2004c02b00ca4e0c10b820723b204a401680b10646003c002801101e61a1c049855f1b7200242c889b9002a161418d8077021e500c5e78e2480ef4efc9f0818b0cce0674160401580ee021a004c011000a003c01591d90252033c6dc855f27060c8c10f8207190e00549f0838d2aaa51d43078008802b004400780150149024e01593830162003c00896a70126269c05ac39b1221024e103808680cb003c01580b10646001400880cd016a5a9c9c191d920b601940fc94eb040e252c043809307862e8c1cc81f7099a35940b1959b0ad902d605880cd016a00ac1918005242a081c007801102da00ac191882f0bc653b2066c00f0056001400880cd2d4e4e0c8ec820700aa04a411180d1033e07da068c0930149033e5b18b4928222d4a066c00f002205b4b3888290875030e8ec802a816b4e0c01540b1800e00aa052c697105e207433f85e50f42378419384ea8057003c008887f0055022e18f86a902ca133c5ec96950c661ed43dd87dd0ede178cb3e408997ca04ac51a402b8056003c008896480570224002800f1ed60044015820d0116162c47280a50746264a052c9c90a6216fc3ac867f0f4a0d74277408b8b0e0226044802d000a003c7b5801101164f041d183a9075600ac10689c913260e44a0589ff023a010c4dc408b8112003c008894b06ba1172044c005001e3dac01680110d2e02249e08581039a0e8c1d5892f041a27b44f189930b320e442c6858f103626e44888179205e03e40b28f73103211648ee4089800a003c008892f041a252c1ce8087822220ba042c39d022d00f62cc8648805b003c008802b1402003c00880f113f500ae0078005002224ba007c00f0056001c51d402b801e030c002801d250e03440678085005e00ac01680870d6a0abc05a803d29461b142ad841107f2050c11f809f00ce06a4058403d816a001400782af0186007494380cd010a00ac04380a5028600f40f38229027a22d412c8e7c807b003c00e80a5016a001415780c3250e0344067808b005e0224016953b07460fe401e8fdf114608fc205809f0cce19ac31680f70116007401783f9010a11cc13240a5a49e001400780a50186034406780cd005a1ad4a7a823f07fe1cb454f83b6814b02d4002800f055e030c00e928701a2033c066802d0d6a493ca7a803d1fbe08fc1ff809f1dda00642c780a4816b003c002883a801f003c2bf86b5001e1b142ad94a3000a00f402f8137016a046c0b7853f07da13a43d1879d0fa61ea4082815102ba255c874895e82bb0dbc79d89a08237528c00286b50d8a156c02f853f02de046c1f684e90f461f4ca5981ed1e762fc208dc3ed09d21e8c3ce87d30f5252cc08d85f90bca251208dc20d023643a45bf40b5800a1ad400794a30d8a156c01e805f026e14fc0b589bd074602d4082c5db278102d60ae8105016a133c4dd410596fa318c63590712a5a43a205ac9c313060c7c05a810480bf0c8c02f91d901e6085c9c1416f899a132c4e5416b92aa0dbc4cb415d841a5c1209bc00f0b16003c35a86c5000a156c29f869702ba04dc48f83ed04ea1e8430d891a82bb003c35a86c50ab614fca51800507461a5c0ae86971ab613241398afb140a3ee4579415d967e283c59e8fb9162d0546491895906de266a09bc13d11e5010e1f78434804f08347db400f800a003c013804323b24e0c10b821f040e0c8c35a883905621b141a2853f02661614118810f0252497c2c88286821f270c02389c481e31a9c31c848b0fe6198412a853881470e5c258404380861ad401386c5000a054405180f112be255429f895107da1a5c0878953094a32641bb87c30479043e2c88583250210fc6c0895881e31ad4362853f06de265c4d083ed1e761f543d284f12ade1b547f240a3800a))) (q (ReplayFast.packedGroup 6 0x28e24190e3084a1064766409d929a128448a409581fe5cba043c001032901de0008c0280d30fdc9c585b280c70b5c54e405f8276412202dc4cb0a8646c2026d33f00f20c24162404585b20d7a020c9c70a86275201ec40f081a032c0a9402d8922195a015d6f51295003e1cf802c800b04bc31c83808003000400288708003003c35b8001001a001401e8129000e00dca51924f0d8a270429f83450b0a276ca4a879d234627bc6f589e4801f0004007802a807b4764000402b801a00140158037847627d2015c323001a1ad402f91d9026a03d49c1400f800e0002004d379009a1e72000c0090002003c00287ff005654ec91c81050c19002600080050ffe0024000800f000a00ac00289e52a7648e429f860d278216140e689db0b3201844f74015802a12da016c59909bd00564e9841b0842453a008c15f2a35002600080050ffe0044000800f006e002426b802d0d6e0eac1d48307278200142c18063028253ec8f583d92b160fcc13e8855277612f416086250046115c2058b31166d0026002800f0002004401b802d001227941d1853b2782073400a82c900790056002923929f627044ed853f002900de008800f000a4f040e680010056001491c853f00b5004600080050ffe0044000800513ca010401b802b000a002491c8583074653ec4e0853f0a76113c092959e808300144f280410746001402282c9000a002429d803d830e387469c8acf1bb6133401e4045800a0e8c29d923929f6270429f865513b501060088037800200b6002924f005740b44fa4011800200140088b5b012a2d3c2ce869f240d004600880051c020014716859d159e32741cf8e45279e1152008c001000a00b43ff40018002581c00287bd00220004015800f000a0eac7b3858720964684067402b805600440009607000a27940e3808717e900ae01580050002581c3de402b8022003c0009607000a4f040de81e1038e041c9779250802b01149fc4011814600060078001002a45f400894a3006d00560088001294600dc0008015000a1a7c1d1853b0b0e02b200ac0110082000600a800513e6001435d802b001e1ef4123829b07461aec4f289b10d3e1ef41de81c70d7e01a423c8809101e20440bf87950dca1f2400040698a761a12015c00513ca1a7c90385990b06276a00ac02b00ee005401bc0050f79005600884bf000a27cc4f289b100d200dc92789c10a9a27bc00a80878b3216144ed4037800a27940f18f4d006e395cb1e854d249e270203bc02b000a1ef4008924f000a16444f289c10a9a00247a6803700ed01169159494806f312407e8a868057001404e89f5001e0bfc0088005074648e429f855707560f241f981cd01861bfc825802b010e00dc64683911a5500de01b83911936316402280c4806f345469b80bd1a6500ae91c813f034a066c93a90af0056086c01b814b0705030e17f83c9039a001491c85570a7e0e8c29d8086813b0014007801113ea164417f83c9075648e42ab814103c2027417981f52b0a160c071401181860014b86800f0022033406180050756273c7b383a901be152c067d251096a4bba066c0c3000a5c3406180112c0e003c00293c10d3e07344f282c71ef6273a061c0a3002102c62a38b9e8153151c0be40118022001405489f3139e1ef401489c113de030c65d89b08153004400782ff257602a400289f3074614ec4fa80b113dd030e2c4801081530bfc05483c8817b18e40624011800a00444f289f3136212a400289e5139e151c4f9859d002a27ba008c591002102d625580148023004400289e5139e3d342a3800500b7273c3548f7b13c90046008805b107200144fa800513e62e244e794df10221f240c383cf08c626c202dc011001e001402d8cb9074614ec0c3405b85fe00141779239079214fc0e6858121120f4c3698b9f105a38ac7138d9f0dca11c2008c58d1072050400294fb00b5003e0088005001e5c32058c6950961003e058857f001d02c6008800f0b16001434a874912ba24244ed83a313160c7c14940ada342491a015c32f024d004600780050022528c4fa40118056004400289f5001e162c0078005005227041d18b85247214fca7d86d9139d02a62ed9238814b18e40b3402b801e00ac020d4a3008100ae01580a3ac0e0102018d2b511aa31ec13c402b801e0014015858b0e9100ae0158005006227d40078005247214fc2c5800929f627cc40086e501461b6422783e91b1d028e6ea84711b0900c62c4800e8057003c002802913e9003e018800f005600141d18b850d0a003a04acb6906e6326a049c2532215019e09593d30df90196207917080c31a9c5cf400f801e010600289f4806300144f2402b800a5c32010c7912c65006e2ce80158b8e504c54e4011800a1ffa007c005001e00444f9895d0d36267c05189ee80230014b0387fe801f003c00896070441004600782212a76003c13583c9001e0e8c00281cd247214fc0088b85010d0046a9d923923f21aec1a985570b0216340d0400f801e0eac0209607247214fca9d8005074627945c280150792218c1d483110cd6199caba85852ebe155c2c8801b00220084a508241094a26c2010c021006202a40a18e4e8037342c101842f092a006c03282410b8600aa00dcb43070a11ac5ab4015808200141d18b852c0e279400786b5247214fc0e6958b0b1e) (q (ReplayFast.packedGroup 6 0x9244f24103aac255ac41940f980620344001800117ce1b0c35989cd13ce1b24201853f06ca249407c89eb2ac220ac41687ad0dca143c23889d90b0626ba07cc6c30d0e000c000830d248219d4b42810301f21302077c6330c724fb44f540d1814a000c4ad40a58062000c006892506d2001c4ce408f80020b343d8403180620114000897d059a25d2018c0310002000c4b9870912de1674047897b09565b5c4bb408f800200c400189730e1225bc2ce8fcb12ee0aa42474031800225d400181690013000402282cd12f9000e00080d1000625f43f486c90a0e1b0c4b7853f12da1a744bb84030996002490d92050b4a1e8c3ce87890fbe1ea428989750bca17143e0842901de1812004c3ed12e9000e068858b000624443f486c90a0e1b0c481853f12021a744858403001224241f6921b0b46160c48240098b16000c068891112161fa44818507120223fc85f87a30fa638644844003800600243f485070b1226cc4d589a90bae26c2004c00301a216244dc40038006034402284510b16001c4fa83eb0b0e23940a083f32021000e00184510a0e0fcc00487e9055200c433a972b115900c62ec86c880131b0c34e86c90a7e141c3f485d908a202241f98009006215fc4f040318012271c4fc875f08064252004c451094e00c44e089ef07d20022018d26122b5000e068800312961fa4283893d1276251485f87a30fa638644a1400388a203442c5808f021a003401880030b0e041a001c58b08a20434018800d011e0e8428396d90282000c1c0811112aa0d8c1a18997014a043a088c58b001a141c0a0808f00061b2429f87e9074204ac2ff8956821f1b0c34e86c90a7e141c3f4810d001a023c228858b0002043c4dd89c3138e100c920846f26c600f47ad8f8506aa09847c7410f821e255c4af83e90806486c2bf9098821f0c741f48804821b0e84068810f022224bc08685070f4a247c34c88028223081c1b281110fd21b2428386c301fa14fcb4e85ff12a904460688045000e2592087c08f08a2043c068858b0d3204444978507123d0446088811b11aa395208dce5318f6396a088c25b1caa4e6c726410f811e0e8422880d10b160acc40182e90f4a043412d824f021e04449cd8c7b1dad04467c582611cf5043e87d933f1f25043649787e90a0e248485f891e81a31aec022800701a1041e4728f5c81a3162c00080a101a104163ce91a30c721b4207ec0a7001a255a04ec001013901de000851f1ae22592022c04500ed033e067897a81c70fa4252818f245903860708c9a8133162404c80770002253423389152aba1acc7f3853f12a2256cb5c87050b2223da04cc001129a257c4ae80fd05d20bf4183830d048624c404c8221122a41c40a3822d0fae038c39e866b1eea097207ec0f70b1203e42c4895d12be1794000894d0d5e256c48a822d01fa23c431986030fbe20b42c18da112b103f6000872500f2027c110859123ea4f0207ccfe70b1a094207bc00112ca055c4ae40d9877a01da066c00d0199021e6aa83b3013a478c05b93f100aa03dc94382bd010e081c4948927051e011c4954087813a0ecc8f193f100aa35549439341064a03dc05b82bd122e021c51d835f05ce03e407e892d0d8a24a4343863f01b224aa07ec639125103e688c835520d102de05b802481ef027407ac3b324b2478a04ecc9f013903ce7ee8a8481c75bb486440e18002055a06fd40f105a1b94b0886db07724a0a066c00102e5029e000896f124203341b48007133102264e789d1135626ec4ea83ed094e02ea03ac017001a161c2c485e100ea4c2c37c407587e6022430783f307ed01160068086805f0c941af4025864a011200bc5890b0e0fcc2f080250d76005c0ee8076802f17842c4858b004a005c03a8587005e3e8c10e402f803a00bc1fa9385043900962c385890bc20094053807507e6022203ac0752c1e4c2a044c0890439029e01282070b16161c2c485e1014e068c06f80e1119e2a6c6c686431b660a44b9940e181be161c2c480a703460094103857f0b1623949f380e12c820b7c55e867f073e55fc2fc40e1885603843eb875b068e000418e8cd481c338646f040df814e15fc2c385891916318463880df099a0b7c3d187d31c32328a053c0a71939037e2c3858b11c9029e2c38025040e15fc2c5858903462b3c70e8ddb073e133409584ef0f4e1d6c1a38001063a33da012c5890b0e009405381a307e63dac2c585870bc207740a088e500f2402c80684251d09029e2f080890b12161c1f9958b017d02269fd944e804b009433386c90b16162401286670b0e0fcc0d1814111ca4042012c5890b0e0fcc2c585e10cea18240d180a7004a437406f80bf27361d4416292010112403206fc5870b12068c1f9858b270a0514472900c814f19d430481a307e6029c10e9385028a239480540a7a26a436c9cd8751058a3ea4053900a804b16242c3858b0cea18240d183f30bc2109420c8025226602fc86c939b0ea20b147d29007014f0aac1a18b8c804b162c2c485e1270a008c0539385004615fc2c491c10b0e068c1f982c501be00947658d3f1b59037e8e585e081a300043d840cf92c60d8c4d240cd92420d944ab40c58ace16c2044c0891719030e00083b2817b18240e24051851a0c1c3c68f4314e256d4005805103f207dc2518497054a54aa056cd5505b5) (ReplayFast.packedGroup 6 0x44c04580ab001e04ac52c8a65011e097c52e408f819a48e40558113001e04ac53293fb14b2022c362868b02520d3404780d50b122952007c00f247225b2055c58b019a022c9fd923912de05244b9408ba47225da007c1130d36033409486c50d124fec91c858f0b0e16342c0850107ce003c66c8a61198633ec6748cdf073e12a445088e2801f1b143448129247216042c685870a02163c08980cd0d3a1a1c9fd897307ce1a6c0078cdb14ca331c0858ce3073e133c8d98cfd0262022c06e8caf093a2e841a180aa801f003c12f8cbe801f18e434d84a90642003c9054113819a1b143458129069a1a749fd9239184a309c31c81130b0e16342c0895b183231d4a124113a4721b143458129069a306c91c86c50d160d3461293fb183a175c61140cd8d8a1a2c094834d0d3a1b249fd92390c12033460e8c2515e2308c201811d0226306a08ec6c50d160d342c3858d024103369fd9239019a161c2c6897312ee25bc4ba844112d5033691c811d02961644066414ba47204746668ccf27f6332465e8441137e162c066c0cd14ad047636486090d8a1a2c094834d0d3a4fec91c814b12de04ac36486090d8a1a7491c811d14c2330c2c5813512e50476095811d14be33042c5813519cd04762a1840309961a6c2f2811d07da2c2417c833b0ff5052e0958591140e298452c808f0806044e2a183ed0225052691c825f12f50336362868b02520d3400d9239025625b2047cc230256297a022c045019a023a0a3c1471df6094c87a4147849e1e020a2c32523c64ab41eb80f2827b1824a3341378a8e41da049c00d00c208b40968f4b223500c61b1803080eb26340a28981012604dc0a4898b0d4e051c34b8075131216649544137828a16444c04093828a26044c6814b0d4e1ba44c0814b026e14fc03a89890b8e172424f84ad0b06263409e8991024e18cc4c0866d0c1203ec31f898f0ce2342c09b95750296262cac286470c8a14fc03a8989109a212c4c3814d1306493c4c2840d080616c40498f18829b1a9c1f6956f08d636fc3d181ad05f21c1c2008774829701d44c48599028f160c4c34145931a01d44c4898b0882261409b81270aae260c03a89891c6e261c4c6858502920a9c4c5413d80ea03944c441379316049c03a8989026e16749fd8984826f04f44c18137132201d45ca8988827b04f42c68980827b0fac03a89890b02261c2cc81371322018c4c64137824e1b2409381470036182407d9239026d01d60a2897f00ea04f4ad34145800e01d42c5845a827b00340a280fa80eb16244c0898b07d6052c0a3801b027a049c400845d00ea02cc4c8414b9302263c21c898a828f0034003814701f5052622d800724c5051e4bf814580020da44b3413f86ca03ea09ec6971315049e4c98001024e259a09bc36512cd049e1b3836d015f006c00680fa813b02bcab0407580ea000c30480fb00020d9449940758b7a0cd40688609013a0c1c9e085db00e9040e04f80fb924e049c07d8103123e24740308043003503ee0308077024e249c927858701f5049e08189270b1a162409b891e80c301842c58925027e0186030891f0206249c0938137829a2492093c127000e246a093c92700c2247c0818697077a049c49788030f4a59bca51892080c3001c093892f000e246c493924f124224a409b8925279216742a38060808b00040224103924e04f4003891b071e24641cd88f30206364448f83ed028a20a40a382070bf63edc3ea89210f4a05248ec89170b0a248c6d0858b1249052649383ed025213c4a51854d1249051e493813d000e246c1c78919073623cc6c8891f07da0c941cc891327e609a409485851256549c2668922828b1f3c622838b0bf504f600d839f11e604f4492813f8b2224742c2858f124638dc48f413d80360e7c2c588f28277001c00d413791e60e6c2c482a7123904d61f48284826700045f340458d760112093c0010325017e000805e824b000464f40e181c232a208fc0010e71013696f804c81ef49648cd878c81671b943cb87d329c60fac2f18452815f179431c8829105620b43e787d10dca5524ab184130cbd02ae05780ab0165038e34d86f481330d1c000831d12f90116166804480531aec03b401b92be03dc04c924f0052258c071895b0956255c68f801a81c7161c04cc9550132254c4ae83ef0052258c25380bb12bd026604c85890249026607b895512ba047c0148963172a16642c1895880530264014895512a625744af80e312ae0476b37940d1c3100a604c8953023a256c4ae808f12be259435385e51c32156c92787cd12ae1efc20180291fce18144a6822d122904964aa895712b6257cb8583008243256c4a9811d811e2594252924f0239038e4ae895507de1a5c70c87d50fa61e643d287c90242256c6f4880101c655bc5f988f68243023ca51896481ab0fbc2f2954901aa1f3c182411fa946256a08ec9571a3e13f2047c6bb011d046e252846129aa3862088c62728365522047c08f0089043e16e9259057d04361c084032de1041e0f889fe82070114003807680eb17742e880750ce1005e2ed85d1002d03e6366956b0b6903be5cd8af115ba083c58840e7800225f206fc63701bd034600180d1000227b40738b71052d0346001800101a22f9c0188365124a279c07786c30d66273434e80f913d2040c4f581c51282)))) (q (q (ReplayFast.packedGroup 6 0x1d5c39087a109e200d61f48856806700cc2c2888c806700cc00388ba806700cc2c088da806701fc03e95e480430f4423f8404803309c40814017a5c20bc48e4400fad3e0f22005c39d070d0016003801b001e002c01983350d8a1a2436493fb000a161c280858d0b02163c02884bf021616c40af840d00290016019800f27f60104019800f00160cd400280170b16050401040178066003c0058335000a4fec00b801900431d7c80640198b0a050200bc10b0b621d7c8af400f80160cd436286890d924fec91c8609007a003c00b859b0a0201442c7881302be1034392809f0cd6006200bc00f006a00f410686c90c12002c19a80050b16161c00b8043028208847f784231d01003e01a803d041a1b243048335001e00149fd92390042162c2c38017028208847fa402186ca029c4b98441004225ac2c6896c807b00f43644035808e1b22005c6c9006a002c023d2390c1225d41b28926806b002c01989f2801700cc01a923912f600d419a86c50d3a1b249fd92390c1201ec0238017060e043c031809f00b2002c07940638c122c2c04a8b0e808f4fec3648ce52472182403d8035001e17941f38335044203bc2fc87cd23461c94023809f07922c2c05192e70bba2c3a023d23927f61b2401a860900f6339419a822101de19ac05140358d920d9401a803d8c1203ea01ac31d001e17941f38033000a1b1434380350bf21f5c3ad83470a6200f414e80470c6627f49df8990807b0e740198948806b003c2f283e7067e286a019c00f00660f9c03793fb006600d401e8063153100f62c088a4806b00d49fd89ce806b003c54e882b0fa21eb401a86390d8a1a740608403007a558a01ac033006a018e2c38a38806b00cc1f3800f27f648e40378cd704be339a019c03524720014019800f04be018c673858b0b0e297c666839f0a861b62031c09d001d00d6019800f27f648e404e8cd68067003c072800f000a1b24362869d0d124fec019803500a226fc0318df100f3505c19f81d080c704140314051aaea0142031c5432b9d00d691c86c9001e0d94019800527f6162c2c38034807b0d5433f8514806b196c19a814101f64d8c01e8267006a100c2c48088806b3fec1aa8fc68067196c00793fb247200d431c8032806b4feca2780bf05ce00b2019c033006a45d48b184171e6100d601a9153083a3c4201ac41508463c72019c40d20e6103c01a803301b602040b0835520a641a420f9062806b103420780350489014626e8500801f4fec36286870d3a001409d800f00a23f9c031808b015601e40478dfa81573814606859d0a8e3db40394079a7f61b14343869d0276003c0288fe7000a018c045869b00f212ac09b89d080f33f9c12386c502761a7434393fb077a0e4403c80df09561194319808f1c064efc692408f8a8e0f7a045c2470d360ef46f98e2717f638c404583911312037c1d2849d1c5d022e40195e90f4a383cb378581137d018e1ce8063022e389a031c39d0d36021404540518276001491c8051010a33c41b28b6480a3003c09d869b27f6023c5ae8b5100a20e44afa4051811e1b1434e800f16ba2bb49fd8b51012a227c09d83350d0e0ef458f805100c502562ce93c1039a02c2047c00f02760cd400286c50d0e4fec91c808f118a33646788ce9173a083404a8cad00a233e40c08fd0812b0e44063408f86ca04ea028c051092e4d2c9df408b9bf638f42a3859d095652b42438da70b06385a03cc00f02764fec1cf839d145e30345f485910b0a151c2ce84ab097e16c48c04063925a2db406f8b64801f161c0074017a7820c1c2ee80170ce1010e3648609024601e40ee83c8801f270c2c5813b0086162c485800f0b1226ca021c13b27f637ec56484cb0a8643e2007c39f0085001600780050d8a1a2c094834d0702164400289b3001e0014362868b02520d341c0858b00c6270c09a89e6801f001400786c50d1604a41a686c90116182400d83651251022e09486c50d160d3400d81290d8a1a2428083e7000a161c2c0858d0b1e003c343869b121627744fc89e7136611dc5a386f7131a27dca698131092e2512031d3fb13a2001636480050c1202aa002d3fb000a022c362868b02520d34344808f0b0e160428083e700c60d041a191dd139d01ee03d80950791023e6e0809d1b75018e63e8c7718ea018a002c129000a1b14345808e800b02ac7f3808b001e1a6c18e8005019a16344df825f1bb2160c2f28dfd1b8d033600280ab1fce022c36281290d124fec25f80cd0b0214042d88ce508060c4c844916c819b26fc12f8d8b08823762002c34301563f9c09486c50b0e162c045868b069a1a74480800502ee53e2055c0fb02521b14007868b069a0d9400d408b81560334265808b0b161a64271800f0d8a1a2c094834d0d3a4fec18e812b06ca03ec7f38909000a04342f293a2819b022c2c593fb015604ac481408b89c6003c362868b02520d3434393fb2472022c066895b01ae2bec116915918ee0fb406e80f912c2044cb568f448227440c88a83f30b0616c206ecc7722b208b463981110c6618fc4b085830c560fcc8cd910281af4fec7f38c7d01aa31da066c08b27f603347f389cd139e275406ac3ed01ad033609f800e8117022c055800f09c604fc7f389eb0ebe0c02055c6c50d1604a4047c34d0035022e2eb825f13c9003e9fd9239019a) (q (ReplayFast.packedGroup 6 0xbe017800d00020b342b7402f801200f40038afc805b0024000802b023e003454b40278052009c00d80431335009e000802d004e028401a4027804e00aa016c029004e322c0508c82804f0014016855b0a7e26f401381e8805b2764002802d0aae26f400480fb04a227744f080d513b500b64e5802900362764016859d000a14fc004834301f6277405a89e1017a276c02f893e805b1674002853f001203ec4ee80b513c202f44ed8085127d00a6006800900c1009e0148009004e0034593839b142100a60038027804e0e7c00d402785da290c0208027157a2ad455b8029017a2aec19f94168053002450840278002296c1b38a42804b0114015400b81f6002601b80070002002401b824701e900260048025048e1832004c009004e0d54125800b048e00040148235207601c41a8801a8053002c00d804b0012009c1aa824f048e0004014833121f601c4823402780a2009c03690fb2e4e00940048369048e00041e382d9215200bc36180d100ce444c0848315053600b415d8f930076018a016c033004e009403690fb05b201440178001048e5c9c36180d100ce444c01690c102120b5487982d1062a0a6c2de86b30d160f1c85480eb00ba49f4b0f889d06fe4334439911b1dee11d40d8828280cf16f4359868b078e42a403385c30196483488d82d5071a15cc8ea40678b7a170caf6911a805f0144003802e80c706ac0e187270306421a028c02700da43ec0128247000202b2013c00b004e006a026ce092bd9009e02580271dd5012e0038036805f00241b689fb004a002c07080f11939009e0008159009647da012c037000e00241b6802b00120da44cf89a1006e0004096851d005e0134927899707da009c4d180c3031605140128146809b26844cc87030fb61f3c3cf8e192cde26542c68996805f00241b4802f0002091c35986c11332021c70885470b0e2672017c00906d2268411680370002000c05286c30d0e1acc4cc859d01f2024c4d1818b1fae00ba014c3b31aaa02da013c63f0221002e1b9800a801300a42de804d0012009c00d404d809a00a412380510b0e00044ba800712d223e41cd91e327e201541928067190e4854afd93e112f101462c58028809b001c0614037848e00da014c04d0052000403b858512ee25d447c839b0b060a9c4b5404d80121aec005800100a20134031924f01fa02a44bb4077800225a2031c051005201342cc800100ce018c71b8969099a00044ba896b08be1e7c3e185912cae23e2014c0090d76002c09d4009848e039c0148247001100a6003802880cf00044b640378052002c00d4009801200da031c54d12d9013600089728017018c03b806706ca0cd4123800112ee25d403d896d07da002c499830701ee01340a38bd1013d01ee000836512ea009c4bb924f12de11042c6896a80ef009c000836512f612ac074897680cf091c0924027848e04941b2800112e600141b280012946156c4b7896d004e25d2031c36501cd017e1ce869b20ee1174b38882f082605d2028c05f06ca04ec028405f800225c2028c00101a5011e2ad800480870004ae24041872e2a0a01ec00106e60d9c586403586ce3372015c03d137200ac02089ed008e27fc01a801b0d36010c4f18bbb00a20e7c2c7891080a346cc33d88c680871604015403d8b1a00ae01580350036010c488839f11ca1a6c028803d134e00d400d804312220e7c472804713fe1a6c4fa86cb0eb60264106892f05fe0afc13d92970c7e27ea028c20700a1010e02180470b2216140834043808e27fc021827b1392017c3f287cb29d227d202fc04713fe4eac4fa4043807a269c01580350036010c10389f5041a24bc17f82be808700f44d3802b1392011c4ff8035003627d42f3804305fe017c1cf8911298e26e41f782c1011a573202fc04713fe272401a801b0d361b2c545875b13720264a6388e4805700d401580350036017c03a831f008e27fc4a5869b28d1017e023894b006a006c1ce80410d36066447280518eaa0262023c9f5006a006c02f89b900a2011c5009671105255844fd405f808e00f44d380350036017c1ce839f0722252c4888127012e131202fc047140200d400d869b01662002023c035003627d4023894b073a017a023c9fb007a269c1838047137227d402089ed006a006c34d83eb1c32046c3e9808d1e8656fc03a4047808227b401e89a7006a006c023820700560c1c2c1957d104e16344f18075122227247c4806680bf0e1c4fd4047806a006c0238051873e16444884047808227b42c189e3000225f42c68047006a006c18e83470b222392023c75323463682020c589008215fc4f14043806a01da020c001006a006c4be86ab063a27ec4dc89f50a1613342c389c8807b036401ac00700bd00ce000803d006a00cc1b883751156003444a403d80660dac01ac035000e000401982cd11820d9c45940358066000401a88bd11620db40068896806b00cc0008367117900ce0198001109221441b18369015d00ce019858b006621f400380350036001429f857f106a3dbc4324035806621f4002855b10b500ce019886b10fa001c002853f00fe219401a885b0aae2184267859725ee1ed43d6923b10e900d600d808300fe001429f922327ae04ac41a8591006900ce0198007007a161441a403d8b02160c00d885b000a14fc03f807d0256) (ReplayFast.packedGroup 6 0x12ac0244047808e013a001c0030099010e001804280a7000c70440259fce0092027c0031aa901260018132808f48e4012403fa7f6009201dc6b3004900e60018d68806f000c4cc40338006265a017c00303cd00b600181de804f000c4cf402380062692010c0031339007e00189a08033000c6bc4017800625a200ac0031ad9004e2ad8024800b000c01280290016006c34d80130c1204f47f3800501a200ac49b853f13320e7483b4013800600a400d800100860044009836312ee00540068003004a00a4000801b00260d8c4bb804300220054022896f0806156c1a58132802b000400a896c8027000c0148043003600444d08013132e00561f680ba802700340018025134201144cc84030ab6007a008c003000200ba007c003132e003c1b18c6f18d60d64634400f99a6333c1ac8ccc8013528c0124007800600944cb80010052528c6cd400580660092001c025000e002c001800f000a0944008890f004a00440058003000e001412889f3004a001c00580050006094400889c7004a00a4003800f001600140018251002204bc00080090a7e0fb427887a30fa6539ca9f897b129227f418e807305fe0184402969f040e149a008c0250016000c0078009000a14fc009801507da00440aa839f120d005600b801513dd005e00580030956279200ac00f1212002434d839f0641004e0058003000e26fc255800f0012004c1cf80e91545004e0058003000e26fc25580090d360c844e1400f804a001c00a81db039a05fc00480050a7e164400c855d0a06009c00993f90b321f0c3e287c70f9202d43ca879f0f0e1b94071805b004a12ac002853f000e55bc00784271b0e35fc23087ed01da00ec048877b0041004e00a81db0b22004c0118313002d008e00a81db000e26fc2c883ed0271005e012801503b6001c4df8019002e00142ae802702d2164400980090a7e55bc3d187a50f2e1b94071901f135e25044f48461098a0a34046814f04d60b0200ec6a70d52274200cc0070026271c00a81db0b22073400989eb004e0094002853f27f21f0c3cf805f136d005e00a81db039a004c03a80090722005c4f389eb00f2279200bc02500121a6c002853f246a16441894015802a0f242c58025000e002c1358168802b0f2400a82ff0015005601283c905b2004c003801502020c542c5826f02d1005600580190026164400184bf02fe00a400383f3002a050c08a831300b6005c784803f21b500660098591000605fc003803907e600540009341002f001c1f98003097e091c1de831300b63c2485584932099005625f8009000e0c4c02d900b0686436a009c00b004a001c002800304a1004601284ab000a14fc1f693f50f8605c2007c5c7037e10b2003c025000a13e40128013000e55d42c78047001d001e009800b000e0094023860923dd001e01280130016182401a80050b1e001c02380450a7e0054204944f081e1cac2c6862923d60004039831300360b3c008869b247a27944f5894113d2083c4b986ab0db5005606280148027005c1e4802500160c340238045006a163406284bf0025005e1e380250b1e011c8c8800b2a76003c684401580220052009c01106264612008c5a300210036012800d0d9100462cc89cc801b00942c785870b1a011400280130d8a1a2435a8501001600343048011097e103405f80491aaa4722009c025002600dc012858d26a213fc362868b069a5aac2c780050e461ad400b8d552aed005e0128587000a163436286b50d160d3400d831300861a6ca0082e90a4a0062009c025002e13fc12b8012802f0094a03801c80270094002858f0b0e00d42c6804507ce13dc9a880130d8a1a2c35a8017040e08943048313003600b4011869b00860e7c02e91dd0312523a00bc0250d8a1ad42c684f7002601142c783e7000a161c01a81b5002e466c00c801b05d21a6c005860900a9008e01280050765007e4cc899d134a0d2c4cf401d808a161c2c785010b1a002c00f8025001a1b2400e939b04da09bc162401f804a3f9c25f401d82b602fa009c5870b1a008c02280130a020124206804e8027009402c8053058a0ba427f80350b1e161c00e801f0b1a008c362802507ce0114002868b0d6a004c00d869b024a3f9c02ac313008600b41cf9400809f008c02b8055009e02fc16284bf0cd601a2028c1cb00a1018617f828b04260afa02fc3e90a9a55ba02ec28d0862584c0648cb30b1a313a022d24f0049000e012858b001a011cb6c8003000a156402e8045059e017ca2489c7282e270a02ec00d0036011cb6c8003000a1564022833f00ba017e4f989ef07a60d2202ec20f129207444a2405ba4c21512001c609000501462b385ba804f1614013404b8afe009a022c06b0009010e00080ce80831824012403daaba009201bc609001500d62c080268027004c0c24031870253ec0978343282d00be4ba8363133d00b648184cf11f2240c484890b063a1ac421b402b8062006a013c02d1336276c01a8027005600bc0058251000900d601580050aae00da017c035005e0fac4f080bb13b900d60138035005d00de4e5802f004e27644ee844113b500d625284a71c25009e005802b004e45f4002855b0ab200bc003893f003626f44e5839d00b500ce359955d001500be0138591135900b60218009801202ba015c02b000200b401782cd19b9))) (q (ReplayFast.packedGroup 3 0x3c00884cb07da04644bb8363003d0036029840e800b002c0008025009e003400280530171003601f800c802b00ac00f400d8002127c0068025005200542f0804b00a6014200ac01d003200b400d80150c7200bcab0882b0fa218042f289e4805b0064255802d0806151c2ce80530006019200cc01b00320d8c67484ab19f5006600c84ab00710036006800100a500be2098403008d001e023802f07da001a00acced06c60052023c9d1005a01bc017c03719ae0d8c63b402d806e013466d400d807e00340de8047005d00360de858b081e003402a802d01fe28e405f4055804a026c998404d86c631f2021c0430036) (q (ReplayFast.packedGroup 2 0xd8c006c01712ea25b41cb8d5a80130014003855d000700a400d80450016001c02480090082005401580370b3a100c006800322ed002600280290036001c024853f0086011400e86f10069001e2c58005002616f4014800b01a2001c00d80410061001e2de800b01a201040028013001214fc01480070036) (ReplayFast.packedGroup 1 0x400180050a7e00a400d800d000e0d8c01940078016002401d803d000e003c00f8021004e0354011400f8052006c002853f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39579 : (runProg 6 (evenMask 217) (s39579,get4 s39579 0) p39579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h94 h95 h100 h110 h114 h115 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3839,Z7121,(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R Z4901 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1768 36),Z5296,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2634 u52 52),(R Z5805 u114 114),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4058,Z7324,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z4982,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5390,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6734,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4741 u12 12) u76 76),Z7607,(R u71 Z366 71)⟩,⟨Z1220,(R Z5082 u114 114),Z1220,Z1220⟩,⟨(R Z2186 u122 122),Z5510,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3385,Z6835,Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R Z4815 u12 12) u76 76),Z7843,Z653⟩,⟨(R (R Z1469 u31 31) u61 61),Z5200,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5650,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3649,Z6942,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3878,Z7164,(R u65 Z22 65)⟩,⟨(R Z912 u114 114),Z4923,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1831 36),Z5320,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2757,(R Z5830 u115 115),Z2757,Z2757⟩⟩,⟨⟨Z292,Z4176,Z7403,Z292⟩,⟨Z1079,(R Z5015 u114 114),Z1079,Z1079⟩,⟨(R u36 Z2035 36),(R Z5409 u115 115),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z3020 57),Z6761,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4759 u12 12) u76 76),(R Z7641 u52 52),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5111,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z5548,Z2223,Z2223⟩,⟨Z3454,Z6870,Z3454,Z3454⟩⟩,⟨⟨Z689,(R (R (R Z4833 u12 12) u76 76) u115 115),Z689,Z689⟩,⟨(R u62 Z1520 62),Z5219,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2411 63),(R Z5733 u115 115),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3710,Z6988,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3986 u12 12) u76 76),Z7222,(R u1 Z39 1)⟩,⟨(R Z967 u115 115),Z4943,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1909,Z5342,Z1909,Z1909⟩,⟨Z2838,(R Z5857 u114 114),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z317 7),(R Z4347 u114 114),Z7490,(R u7 Z317 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5037 u115 115),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2078 u100 100),(R Z5458 u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3105,Z6789,Z3105,Z3105⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4777 u12 12) u76 76),(R Z7725 u52 52),(R Z489 u76 76)⟩,⟨(R u28 Z1300 28),Z5150,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2243,Z5600,Z2243,Z2243⟩,⟨Z3519,Z6888,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u28 Z1618 28),(R Z5242 u115 115),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2461,Z5758,Z2461,Z2461⟩,⟨Z3758,(R Z7032 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4015 u12 12) u76 76),(R Z7285 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,(R Z4961 u115 115),Z999,Z999⟩,⟨(R (R Z1950 u46 46) u54 54),Z5371,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6713,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,(R Z4656 u115 115),Z7545,Z334⟩,⟨(R u71 Z1171 71),Z5060,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2131,Z5484,Z2131,Z2131⟩,⟨Z3328,Z6811,Z3328,Z3328⟩⟩,⟨⟨Z545,(R (R Z4795 u12 12) u76 76),(R Z7813 u52 52),Z545⟩,⟨(R Z1391 u92 92),Z5175,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5626 u114 114),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3583,Z6913,Z3583,Z3583⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4880 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1703 65),Z5273,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u128 128),(R Z5781 u115 115),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3801,Z7074,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3859,Z7146,(R u1 Z7 1)⟩,⟨Z875,Z4907,Z875,Z875⟩,⟨(R Z1813 u100 100),(R Z5301 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2710,Z5811,Z2710,Z2710⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4107,Z7349,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R Z4986 u115 115),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z5394,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6743,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4745 u12 12) u76 76) u114 114),Z7614,(R u71 Z370 71)⟩,⟨Z1224,Z5091,Z1224,Z1224⟩,⟨Z2198,(R Z5516 u115 115),Z2198,Z2198⟩,⟨Z3413,Z6858,Z3413,Z3413⟩⟩,⟨⟨Z660,(R (R Z4819 u12 12) u76 76),(R Z7848 u52 52),Z660⟩,⟨(R u95 Z1485 95),Z5204,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5713,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3656,Z6956,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R Z7168 u52 52),(R u65 Z27 65)⟩,⟨(R Z916 u114 114),Z4929,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5325,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5839 u114 114),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z296,Z4244,(R Z7421 u52 52),Z296⟩,⟨Z1087,Z5019,Z1087,Z1087⟩,⟨Z2044,Z5415,Z2044,Z2044⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6766,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z440,(R (R (R Z4763 u12 12) u76 76) u115 115),Z7668,Z440⟩,⟨(R u121 Z1271 121),(R Z5121 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,Z5564,Z2230,Z2230⟩,⟨Z3471,(R Z6876 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4849 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 Z1584 95),Z5225,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2432,(R Z5739 u114 114),Z2432,Z2432⟩,⟨Z3716,Z7011,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3991 u12 12) u76 76),Z7265,(R u65 Z63 65)⟩,⟨Z971,(R Z4947 u115 115),Z971,Z971⟩,⟨Z1920,(R Z5346 u114 114),Z1920,Z1920⟩,⟨Z2848,(R Z5866 u115 115),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z321 71),Z4412,(R Z7499 u52 52),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R (R Z5042 u114 114) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5464,Z2083,Z2083⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6795,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z493,(R (R Z4781 u12 12) u76 76),Z7731,Z493⟩,⟨Z1322,Z5155,Z1322,Z1322⟩,⟨Z2248,Z5606,Z2248,Z2248⟩,⟨Z3534,Z6894,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4866 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5258,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5766,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3762,Z7049,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4022 u12 12) u76 76),Z7289,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1008,Z4966,Z1008,Z1008⟩,⟨(R u110 Z1955 110),(R Z5376 u114 114),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2914,Z6717,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z338 7),(R Z4696 u115 115),Z7554,(R u7 Z338 7)⟩,⟨Z1182,Z5066,Z1182,Z1182⟩,⟨(R Z2157 u46 46),(R Z5489 u115 115),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3341,Z6815,Z3341,Z3341⟩⟩,⟨⟨Z620,(R (R Z4800 u12 12) u76 76),(R Z7821 u52 52),Z620⟩,⟨(R u28 Z1399 28),(R Z5180 u114 114),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2310,(R Z5633 u115 115),Z2310,Z2310⟩,⟨Z3591,Z6924,Z3591,Z3591⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4885 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1723 36),(R Z5280 u115 115),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2515 57),(R Z5791 u115 115),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3808,Z7079,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R Z7150 u52 52),(R u1 Z14 1)⟩,⟨Z884,Z4913,Z884,Z884⟩,⟨(R Z1817 u115 115),Z5307,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2717 u100 100) u115 115),Z5819,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩⟩,⟨⟨Z268,Z4128,Z7388,Z268⟩,⟨Z1070,Z5002,Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z5399,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z6749,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4749 u12 12) u76 76),Z7624,(R u1 Z392 1)⟩,⟨Z1228,(R Z5096 u114 114),Z1228,Z1228⟩,⟨Z2212,Z5532,Z2212,Z2212⟩,⟨Z3425,Z6862,Z3425,Z3425⟩⟩,⟨⟨Z669,(R (R Z4823 u12 12) u76 76),(R Z7852 u52 52),Z669⟩,⟨(R u62 Z1507 62),Z5209,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5721,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3665,Z6966,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3895 u12 12) u76 76),Z7176,(R u65 Z31 65)⟩,⟨Z938,Z4933,Z938,Z938⟩,⟨Z1879,Z5332,Z1879,Z1879⟩,⟨(R Z2771 u125 125),(R Z5844 u115 115),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4263,(R Z7466 u52 52),(R u7 Z305 7)⟩,⟨(R Z1101 u54 54),Z5025,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2058,Z5432,Z2058,Z2058⟩,⟨(R u57 Z3034 57),Z6774,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4768 u12 12) u76 76),(R Z7687 u52 52),(R Z464 u12 12)⟩,⟨(R u121 Z1279 121),Z5139,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z5570,Z2235,Z2235⟩,⟨Z3498,Z6880,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1600 95),Z5231,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R Z2448 u127 127),Z5747,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3733,Z7017,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3999 u12 12) u76 76),(R Z7270 u52 52),(R u65 Z67 65)⟩,⟨Z976,Z4952,Z976,Z976⟩,⟨Z1924,Z5350,Z1924,Z1924⟩,⟨(R (R Z2873 u115 115) u127 127),Z6041,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4554,(R Z7510 u52 52),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5047 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z5469,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6801,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4786 u12 12) u76 76),(R Z7801 u52 52),(R Z518 u12 12)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5160 u115 115),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2256 36),(R Z5611 u114 114),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3550,Z6898,Z3550,Z3550⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4871 u12 12) u76 76) u115 115),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5263 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u110 Z2484 110),Z5771,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3778,Z7056,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4028 u12 12) u76 76) u114 114),Z7295,(R Z188 u76 76)⟩,⟨(R Z1017 u92 92),Z4972,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u110 Z1965 110),Z5380,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6723,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4722,Z7565,(R u7 Z342 7)⟩,⟨Z1205,Z5073,Z1205,Z1205⟩,⟨(R Z2162 u46 46),(R (R Z5494 u114 114) u115 115),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3357,Z6821,Z3357,Z3357⟩⟩,⟨⟨Z635,(R (R Z4805 u12 12) u76 76),Z7827,Z635⟩,⟨(R u28 Z1407 28),Z5188,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5638 u114 114) u115 115),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3613,Z6928,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,(R Z5287 u115 115),Z1743,Z1743⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z5796 u114 114),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3827,Z7088,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7155,(R u1 Z18 1)⟩,⟨Z901,Z4918,Z901,Z901⟩,⟨(R u36 Z1823 36),Z5316,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5824 u114 114),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z285,Z4154,Z7394,Z285⟩,⟨Z1075,Z5008,Z1075,Z1075⟩,⟨(R u71 Z2021 71),(R Z5404 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6757,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4754 u12 12) u76 76),Z7629,(R u65 Z421 65)⟩,⟨Z1233,Z5107,Z1233,Z1233⟩,⟨Z2217,Z5540,Z2217,Z2217⟩,⟨Z3445,Z6866,Z3445,Z3445⟩⟩,⟨⟨Z679,(R (R Z4829 u12 12) u76 76),Z679,Z679⟩,⟨(R u62 Z1515 62),Z5215,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2404 63),(R Z5727 u115 115),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3677,Z6977,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3978 u12 12) u76 76),Z7212,Z35⟩,⟨Z945,Z4938,Z945,Z945⟩,⟨Z1897,Z5336,Z1897,Z1897⟩,⟨(R u63 Z2830 63),Z5850,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z312 7),Z4304,Z7483,(R u7 Z312 7)⟩,⟨Z1108,Z5032,Z1108,Z1108⟩,⟨Z2071,Z5439,Z2071,Z2071⟩,⟨(R (R Z3069 u115 115) u127 127),Z6780,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨Z485,(R (R Z4773 u12 12) u76 76),Z7713,Z485⟩,⟨(R u28 Z1290 28),Z5144,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2239,(R Z5575 u114 114),Z2239,Z2239⟩,⟨Z3505,Z6884,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4857 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u95 Z1604 95) u127 127),Z5237,(R (R u95 Z1604 95) u127 127),(R (R u95 Z1604 95) u127 127)⟩,⟨(R Z2452 u127 127),Z5754,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3739,Z7026,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4010 u12 12) u76 76),Z7275,(R u65 Z71 65)⟩,⟨(R u28 Z984 28),Z4957,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1937,(R Z5367 u114 114),Z1937,Z1937⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z6341 u52 52),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4582,Z7539,(R u71 Z330 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5054,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 Z2123 121),(R Z5476 u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,Z6805,Z3318,Z3318⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4791 u12 12) u76 76),Z7809,(R Z540 u76 76)⟩,⟨(R u95 Z1379 95),Z5168,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2274,Z5618,Z2274,Z2274⟩,⟨Z3569,Z6909,Z3569,Z3569⟩⟩,⟨⟨Z798,(R (R Z4876 u12 12) u76 76),Z798,Z798⟩,⟨(R u65 Z1695 65),Z5269,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u110 Z2491 110),(R Z5776 u114 114),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3784,Z7065,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4038 u12 12) u76 76),Z7304,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1022 u92 92),Z4976,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1984 7),(R Z5385 u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z6727,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4736 u12 12) u76 76),Z7585,(R u71 Z362 71)⟩,⟨Z1212,Z5078,Z1212,Z1212⟩,⟨(R u110 Z2173 110),(R Z5499 u115 115),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3376,Z6828,Z3376,Z3376⟩⟩,⟨⟨Z649,(R (R Z4809 u12 12) u76 76),Z7831,Z649⟩,⟨(R u28 Z1416 28),Z5195,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2332,(R Z5644 u115 115),Z2332,Z2332⟩,⟨Z3642,Z6934,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4895 u12 12) u76 76) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5292 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2585 u54 54),Z5800,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3831,Z7099,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3840,Z7123,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z4904,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1773 36),(R (R Z5298 u114 114) u115 115),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2635 u52 52),(R Z5807 u115 115),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4060,Z7326,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,Z4983,Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z5391 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6737,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4742 u12 12) u76 76),Z7608,(R u71 Z367 71)⟩,⟨Z1221,(R Z5083 u115 115),Z1221,Z1221⟩,⟨Z2189,Z5511,Z2189,Z2189⟩,⟨Z3386,(R Z6837 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z654,(R (R Z4816 u12 12) u76 76),(R Z7844 u52 52),Z654⟩,⟨(R (R Z1470 u31 31) u61 61),Z5201,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5710,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3651,Z6951,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3879,(R Z7165 u52 52),(R u65 Z23 65)⟩,⟨(R Z913 u114 114),Z4924,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1833 36),(R Z5321 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2758,Z5832,Z2758,Z2758⟩⟩,⟨⟨Z293,Z4192,Z7408,Z293⟩,⟨Z1081,(R Z5016 u115 115),Z1081,Z1081⟩,⟨Z2038,(R Z5410 u115 115),Z2038,Z2038⟩,⟨(R u57 Z3021 57),(R Z6762 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4760 u12 12) u76 76),Z7662,(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),Z5116,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z5549,Z2224,Z2224⟩,⟨Z3458,(R Z6872 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z4834 u12 12) u76 76),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u95 Z1580 95),Z5220,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u63 Z2413 63),Z5734,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3712,(R Z6990 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3987 u12 12) u76 76),Z7226,(R u1 Z40 1)⟩,⟨(R Z968 u115 115),Z4944,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1911,Z5343,Z1911,Z1911⟩,⟨(R u63 Z2840 63),(R Z5858 u114 114),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4350 u115 115),Z7493,(R u71 Z318 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5038,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2079 u100 100),(R Z5459 u115 115),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z6791 u52 52),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4778 u12 12) u76 76) u114 114),Z7727,(R Z490 u76 76)⟩,⟨(R u28 Z1302 28),(R Z5151 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2244 36),Z5601,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3521,Z6889,Z3521,Z3521⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R (R Z4863 u12 12) u76 76) u115 115),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u28 Z1623 28),Z5243,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2463,Z5759,Z2463,Z2463⟩,⟨Z3759,Z7033,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4018 u12 12) u76 76),Z7286,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1000,Z4962,Z1000,Z1000⟩,⟨Z1951,Z5373,Z1951,Z1951⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6714,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4674 u114 114) u115 115),Z7547,(R u7 Z335 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5063,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2136,Z5485,Z2136,Z2136⟩,⟨Z3331,Z6812,Z3331,Z3331⟩⟩,⟨⟨Z599,(R (R Z4796 u12 12) u76 76),Z7814,Z599⟩,⟨(R u28 Z1395 28),Z5176,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5628,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3585,Z6918,Z3585,Z3585⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4881 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1704 65),Z5274,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z5783,Z2507,Z2507⟩,⟨Z3803,Z7075,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,Z7147,(R u1 Z11 1)⟩,⟨Z877,Z4908,Z877,Z877⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5303 u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z5812,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4112,(R Z7375 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,Z4987,Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z5395,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z6745,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z386,(R (R (R Z4746 u12 12) u76 76) u115 115),Z7615,Z386⟩,⟨Z1225,Z5093,Z1225,Z1225⟩,⟨Z2204,Z5517,Z2204,Z2204⟩,⟨Z3415,Z6859,Z3415,Z3415⟩⟩,⟨⟨Z663,(R (R (R Z4820 u12 12) u76 76) u114 114),(R Z7849 u52 52),Z663⟩,⟨(R u95 Z1487 95),Z5205,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5714,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3658,(R Z6957 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,Z7169,(R u65 Z28 65)⟩,⟨Z917,Z4930,Z917,Z917⟩,⟨(R (R u36 Z1843 36) u52 52),Z5327,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5840 u114 114),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z297,Z4255,Z7463,Z297⟩,⟨Z1088,Z5021,Z1088,Z1088⟩,⟨(R u36 Z2047 36),Z5418,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6767,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z459,(R (R Z4764 u12 12) u76 76),(R Z7671 u52 52),Z459⟩,⟨(R u121 Z1274 121),(R Z5122 u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2232,(R Z5566 u114 114),Z2232,Z2232⟩,⟨Z3472,Z6877,Z3472,Z3472⟩⟩,⟨⟨Z705,(R (R Z4850 u12 12) u76 76),Z705,Z705⟩,⟨(R u95 Z1585 95),Z5228,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2434,(R Z5740 u114 114),Z2434,Z2434⟩,⟨Z3718,Z7012,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3993 u12 12) u76 76),Z7266,(R u65 Z64 65)⟩,⟨(R u28 Z972 28),Z4948,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1921,(R Z5347 u115 115),Z1921,Z1921⟩,⟨Z2854,Z5869,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z322 71),Z4514,Z7504,(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5043 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5466,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6798,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4782 u12 12) u76 76),Z7798,(R Z514 u12 12)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5157,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2250 36),Z5608,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3545,Z6895,Z3545,Z3545⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4868 u12 12) u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1659,Z5259,Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5768 u114 114),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3763,Z7050,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4023 u12 12) u76 76),Z7291,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1009,Z4968,Z1009,Z1009⟩,⟨(R u110 Z1959 110),(R Z5377 u115 115),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2923,Z6718,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z339 7),(R Z4700 u115 115),Z7557,(R u7 Z339 7)⟩,⟨Z1193,(R Z5067 u114 114),Z1193,Z1193⟩,⟨(R Z2159 u46 46),Z5490,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,(R Z6816 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z621,(R (R Z4802 u12 12) u76 76),Z7823,Z621⟩,⟨(R u28 Z1401 28),(R Z5181 u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5634,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3594,Z6925,Z3594,Z3594⟩⟩,⟨⟨Z811,(R (R Z4886 u12 12) u76 76),Z811,Z811⟩,⟨(R u36 Z1724 36),Z5281,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2518 57),Z5792,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3823,Z7081,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,Z7151,(R u1 Z15 1)⟩,⟨Z891,Z4914,Z891,Z891⟩,⟨(R u36 Z1819 36),Z5308,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z5820,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨Z269,Z4130,(R Z7390 u52 52),Z269⟩,⟨Z1072,Z5004,Z1072,Z1072⟩,⟨(R u71 Z2016 71),Z5400,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6751,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4751 u12 12) u76 76),(R Z7625 u52 52),(R u1 Z398 1)⟩,⟨Z1229,Z5098,Z1229,Z1229⟩,⟨Z2213,Z5535,Z2213,Z2213⟩,⟨Z3427,Z6863,Z3427,Z3427⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4824 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1509 62),Z5212,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u110 Z2396 110),Z5723,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3670,(R Z6969 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3974 u12 12) u76 76),Z7189,(R u65 Z32 65)⟩,⟨Z940,Z4934,Z940,Z940⟩,⟨Z1893,Z5333,Z1893,Z1893⟩,⟨Z2825,(R Z5845 u115 115),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R Z4291 u114 114),Z7467,(R u7 Z306 7)⟩,⟨(R Z1102 u54 54),Z5029,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2059,Z5435,Z2059,Z2059⟩,⟨(R u121 Z3047 121),Z6775,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z472,(R (R Z4769 u12 12) u76 76),Z7705,Z472⟩,⟨(R u121 Z1280 121),Z5140,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,(R (R Z5572 u114 114) u115 115),Z2236,Z2236⟩,⟨Z3500,(R Z6881 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4854 u12 12) u76 76) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u95 Z1601 95) u127 127),Z5232,(R (R u95 Z1601 95) u127 127),(R (R u95 Z1601 95) u127 127)⟩,⟨Z2449,Z5748,Z2449,Z2449⟩,⟨Z3735,(R Z7020 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4000 u12 12) u76 76),Z7271,(R u65 Z68 65)⟩,⟨(R u28 Z978 28),Z4953,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1925,Z5363,Z1925,Z1925⟩,⟨(R Z2874 u115 115),Z6057,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4566 u114 114),Z7514,(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5049 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z5470,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6802,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4788 u12 12) u76 76),Z7802,Z519⟩,⟨Z1341,Z5163,Z1341,Z1341⟩,⟨(R u36 Z2259 36),(R Z5612 u115 115),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3563,(R Z6899 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4872 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1689 65),Z5264,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z5772,Z2485,Z2485⟩,⟨Z3780,Z7060,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4030 u12 12) u76 76) u115 115),Z7299,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1018 u92 92),(R Z4973 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z1973 u118 118),Z5382,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2929 u128 128),Z6724,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4733 u12 12) u76 76),(R Z7576 u52 52),(R u7 Z343 7)⟩,⟨Z1207,Z5074,Z1207,Z1207⟩,⟨(R u110 Z2163 110),(R Z5495 u114 114),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3372,Z6822,Z3372,Z3372⟩⟩,⟨⟨Z644,(R (R Z4806 u12 12) u76 76),(R Z7828 u52 52),Z644⟩,⟨(R u28 Z1409 28),Z5190,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u110 Z2325 110),(R Z5639 u114 114),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3615,Z6929,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5288,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2570,(R Z5797 u115 115),Z2570,Z2570⟩,⟨Z3828,Z7090,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7156 u52 52),(R u65 Z19 65)⟩,⟨Z902,Z4919,Z902,Z902⟩,⟨(R u36 Z1825 36),Z5317,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5825 u114 114),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R Z4168 u114 114),(R Z7395 u52 52),Z287⟩,⟨Z1076,Z5010,Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z5405 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6758,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4755 u12 12) u76 76),(R Z7630 u52 52),(R u65 Z422 65)⟩,⟨Z1235,Z5108,Z1235,Z1235⟩,⟨Z2219,Z5544,Z2219,Z2219⟩,⟨Z3446,(R Z6867 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u110 Z682 110),(R (R Z4830 u12 12) u76 76),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u62 Z1516 62),(R Z5216 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2405,Z5728,Z2405,Z2405⟩,⟨Z3696,Z6978,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3980 u12 12) u76 76),(R Z7213 u52 52),(R u1 Z36 1)⟩,⟨Z948,Z4939,Z948,Z948⟩,⟨Z1898,Z5337,Z1898,Z1898⟩,⟨(R u63 Z2833 63),(R (R Z5853 u114 114) u115 115),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4307,(R Z7484 u52 52),(R u7 Z314 7)⟩,⟨Z1114,Z5033,Z1114,Z1114⟩,⟨Z2072,Z5440,Z2072,Z2072⟩,⟨Z3071,Z6785,Z3071,Z3071⟩⟩,⟨⟨Z486,(R (R Z4774 u12 12) u76 76),Z7714,Z486⟩,⟨(R u28 Z1291 28),Z5145,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2240,(R Z5577 u115 115),Z2240,Z2240⟩,⟨Z3506,Z6885,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4859 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u95 Z1605 95) u127 127),Z5239,(R (R u95 Z1605 95) u127 127),(R (R u95 Z1605 95) u127 127)⟩,⟨(R Z2453 u127 127),(R Z5755 u114 114),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3741,(R Z7029 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4011 u12 12) u76 76),Z7278,Z87⟩,⟨(R u28 Z987 28),Z4958,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5368 u115 115),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2878,Z6357,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z331 71),Z4583,Z7541,(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z5057,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z5478,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,Z6806,Z3321,Z3321⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4792 u12 12) u76 76),(R Z7810 u52 52),(R Z541 u76 76)⟩,⟨(R u95 Z1384 95),(R Z5172 u114 114),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2280,(R Z5620 u115 115),Z2280,Z2280⟩,⟨Z3570,Z6910,Z3570,Z3570⟩⟩,⟨⟨Z800,(R (R (R Z4877 u12 12) u76 76) u114 114),Z800,Z800⟩,⟨(R u65 Z1698 65),Z5270,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u110 Z2493 110),(R Z5777 u114 114),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3786,Z7068,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4042 u12 12) u76 76),(R Z7305 u52 52),(R (R Z193 u76 76) u100 100)⟩,⟨Z1023,Z4977,Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z5386,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z6729 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4737 u12 12) u76 76),(R Z7586 u52 52),(R u71 Z363 71)⟩,⟨Z1213,Z5079,Z1213,Z1213⟩,⟨(R u110 Z2175 110),(R Z5500 u115 115),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3378,Z6831,Z3378,Z3378⟩⟩,⟨⟨Z650,(R (R Z4810 u12 12) u76 76),(R Z7832 u52 52),Z650⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5197,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2336,(R Z5645 u115 115),Z2336,Z2336⟩,⟨Z3644,Z6938,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4896 u12 12) u76 76) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u114 114),(R Z5293 u115 115),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z5802 u114 114) u115 115),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3833,Z7100,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z7124,(R u1 Z5 1)⟩,⟨Z859,Z4905,Z859,Z859⟩,⟨Z1791,(R Z5299 u114 114),Z1791,Z1791⟩,⟨(R Z2637 u52 52),(R Z5808 u115 115),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4067,Z7327,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z4984,Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R Z5392 u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6740,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4743 u12 12) u76 76),(R Z7610 u52 52),(R u71 Z368 71)⟩,⟨Z1222,Z5084,Z1222,Z1222⟩,⟨Z2194,Z5514,Z2194,Z2194⟩,⟨Z3388,Z6856,Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R Z4817 u12 12) u76 76),(R Z7846 u52 52),Z657⟩,⟨(R Z1472 u61 61),(R Z5202 u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z5711 u114 114),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3653,Z6952,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,Z7166,(R u65 Z25 65)⟩,⟨(R Z914 u114 114),Z4926,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1836 36),(R Z5322 u115 115),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2761,Z5833,Z2761,Z2761⟩⟩,⟨⟨Z294,Z4200,Z7415,Z294⟩,⟨Z1082,Z5017,Z1082,Z1082⟩,⟨(R u36 Z2041 36),Z5412,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3022 57),Z6763,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4761 u12 12) u76 76),Z7663,(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),Z5117,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,(R Z5554 u115 115),Z2225,Z2225⟩,⟨Z3469,Z6874,Z3469,Z3469⟩⟩,⟨⟨(R u110 Z693 110),(R (R Z4835 u12 12) u76 76),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u95 Z1581 95),Z5222,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u63 Z2420 63),Z5736,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3713,Z7009,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3988 u12 12) u76 76),Z7244,(R u1 Z42 1)⟩,⟨(R Z969 u115 115),Z4945,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1914,Z5344,Z1914,Z1914⟩,⟨(R u63 Z2842 63),(R Z5860 u114 114),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4352 u115 115),Z7496,(R u71 Z319 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5039,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2081 u100 100),Z5460,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6793,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z491,(R (R (R Z4779 u12 12) u76 76) u115 115),(R Z7728 u52 52),Z491⟩,⟨Z1305,(R Z5152 u115 115),Z1305,Z1305⟩,⟨Z2245,(R Z5602 u114 114),Z2245,Z2245⟩,⟨Z3524,Z6890,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4864 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5244,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2472,Z5764,Z2472,Z2472⟩,⟨Z3760,(R Z7034 u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4019 u12 12) u76 76),Z7287,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1003,Z4963,Z1003,Z1003⟩,⟨(R u110 Z1952 110),Z5374,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2910,Z6715,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z336 7),(R Z4683 u114 114),Z7548,(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5064,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,Z5486,Z2145,Z2145⟩,⟨Z3335,Z6813,Z3335,Z3335⟩⟩,⟨⟨Z609,(R (R Z4797 u12 12) u76 76),Z7816,Z609⟩,⟨(R u28 Z1396 28),(R (R Z5178 u114 114) u115 115),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5630,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3586,Z6919,Z3586,Z3586⟩⟩,⟨⟨Z808,(R (R (R Z4883 u12 12) u76 76) u114 114),Z808,Z808⟩,⟨Z1706,Z5275,Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z5784,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3805,Z7077,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,Z7148,(R u1 Z12 1)⟩,⟨Z879,Z4910,Z879,Z879⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5304 u115 115),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),(R Z5817 u114 114),(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩⟩,⟨⟨Z247,Z4115,Z7379,Z247⟩,⟨Z1058,Z4988,Z1058,Z1058⟩,⟨(R u71 Z2010 71),(R Z5397 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),(R Z6746 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R (R Z4747 u12 12) u76 76),(R Z7621 u52 52),Z387⟩,⟨Z1226,Z5094,Z1226,Z1226⟩,⟨Z2207,Z5518,Z2207,Z2207⟩,⟨Z3422,Z6860,Z3422,Z3422⟩⟩,⟨⟨Z664,(R (R (R Z4821 u12 12) u76 76) u115 115),Z7850,Z664⟩,⟨(R (R Z1498 u94 94) u125 125),Z5206,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5715,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3661,Z6963,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,Z7171,(R u65 Z29 65)⟩,⟨Z926,(R Z4931 u114 114),Z926,Z926⟩,⟨(R (R u36 Z1844 36) u52 52),Z5329,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5841 u114 114),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z298,Z4260,Z7464,Z298⟩,⟨Z1093,Z5022,Z1093,Z1093⟩,⟨(R u36 Z2048 36),(R Z5426 u115 115),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3032 57),Z6772,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z460,(R (R Z4765 u12 12) u76 76),Z7672,Z460⟩,⟨(R u121 Z1276 121),Z5125,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z5568,Z2233,Z2233⟩,⟨Z3473,Z6878,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4851 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1590 95),(R Z5229 u114 114),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2438,(R Z5741 u114 114),Z2438,Z2438⟩,⟨Z3719,(R Z7014 u52 52),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3995 u12 12) u76 76),Z7267,(R u65 Z65 65)⟩,⟨Z973,Z4949,Z973,Z973⟩,⟨Z1922,Z5348,Z1922,Z1922⟩,⟨Z2855,(R Z6021 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z324 71),(R Z4530 u114 114),Z7508,(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5044 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5467 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z3228 63),Z6799,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4784 u12 12) u76 76),Z7799,(R Z515 u12 12)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5158,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2253 36),Z5609,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3546,Z6896,Z3546,Z3546⟩⟩,⟨⟨Z758,(R (R Z4869 u12 12) u76 76),Z758,Z758⟩,⟨(R u1 Z1663 1),Z5260,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5769 u115 115),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3775,Z7054,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4024 u12 12) u76 76),Z7293,Z141⟩,⟨Z1012,Z4969,Z1012,Z1012⟩,⟨(R u110 Z1961 110),Z5378,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6719,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4702 u115 115),Z7558,(R u7 Z340 7)⟩,⟨Z1197,(R Z5068 u115 115),Z1197,Z1197⟩,⟨Z2160,Z5491,Z2160,Z2160⟩,⟨Z3353,Z6817,Z3353,Z3353⟩⟩,⟨⟨Z625,(R (R Z4803 u12 12) u76 76),Z7824,Z625⟩,⟨(R u28 Z1403 28),(R Z5183 u115 115),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5635,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3595,Z6926,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4887 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1726 36),Z5282,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2550 121),Z5793,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3824,Z7084,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,Z7153,(R u1 Z16 1)⟩,⟨Z892,(R Z4915 u114 114),Z892,Z892⟩,⟨(R u36 Z1820 36),Z5310,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2719,Z5821,Z2719,Z2719⟩⟩,⟨⟨Z270,Z4131,Z7392,Z270⟩,⟨Z1073,(R Z5006 u114 114),Z1073,Z1073⟩,⟨(R u71 Z2018 71),Z5401,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6752,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4752 u12 12) u76 76),Z7627,(R u65 Z415 65)⟩,⟨Z1231,Z5102,Z1231,Z1231⟩,⟨Z2215,(R Z5536 u114 114),Z2215,Z2215⟩,⟨Z3428,Z6864,Z3428,Z3428⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4827 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1510 62),Z5213,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2401,Z5725,Z2401,Z2401⟩,⟨Z3672,Z6974,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3975 u12 12) u76 76),Z7199,(R u65 Z33 65)⟩,⟨Z942,Z4935,Z942,Z942⟩,⟨Z1894,(R Z5334 u114 114),Z1894,Z1894⟩,⟨Z2826,Z5847,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z308 7),(R Z4292 u114 114),(R Z7472 u52 52),(R u7 Z308 7)⟩,⟨Z1103,(R Z5030 u114 114),Z1103,Z1103⟩,⟨Z2064,(R Z5437 u114 114),Z2064,Z2064⟩,⟨(R u121 Z3048 121),(R Z6777 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z476,(R (R Z4770 u12 12) u76 76),Z7707,Z476⟩,⟨Z1288,Z5141,Z1288,Z1288⟩,⟨Z2237,(R Z5573 u114 114),Z2237,Z2237⟩,⟨Z3501,Z6882,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4855 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u95 Z1602 95) u127 127),Z5233,(R (R u95 Z1602 95) u127 127),(R (R u95 Z1602 95) u127 127)⟩,⟨(R Z2450 u127 127),Z5750,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3737,Z7022,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4006 u12 12) u76 76),Z7273,(R u65 Z69 65)⟩,⟨(R u28 Z981 28),Z4955,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1928,Z5365,Z1928,Z1928⟩,⟨(R Z2875 u127 127),(R Z6093 u52 52),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4570 u115 115),Z7518,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z5051,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z5471,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6803,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4789 u12 12) u76 76),(R Z7806 u52 52),Z535⟩,⟨(R u28 Z1349 28),Z5165,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2269,Z5613,Z2269,Z2269⟩,⟨Z3566,Z6900,Z3566,Z3566⟩⟩,⟨⟨Z787,(R (R Z4873 u12 12) u76 76),Z787,Z787⟩,⟨(R u65 Z1692 65),Z5266,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,(R (R Z5774 u114 114) u115 115),Z2487,Z2487⟩,⟨Z3782,Z7061,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4031 u12 12) u76 76) u115 115),Z7300,(R Z190 u100 100)⟩,⟨(R Z1020 u92 92),(R Z4974 u115 115),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1977,Z5383,Z1977,Z1977⟩,⟨(R (R Z2930 u118 118) u128 128),Z6725,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4734 u12 12) u76 76),Z7580,(R u7 Z344 7)⟩,⟨Z1209,Z5075,Z1209,Z1209⟩,⟨Z2166,(R Z5496 u114 114),Z2166,Z2166⟩,⟨Z3373,Z6824,Z3373,Z3373⟩⟩,⟨⟨Z646,(R (R (R Z4807 u12 12) u76 76) u114 114),Z7829,Z646⟩,⟨(R u28 Z1412 28),Z5193,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u110 Z2326 110),(R Z5641 u114 114),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3619,Z6932,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),Z5289,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2581 u52 52) u54 54),Z5798,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3829,Z7091,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,Z7158,(R u65 Z20 65)⟩,⟨Z904,Z4921,Z904,Z904⟩,⟨(R u36 Z1827 36),Z5318,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5826 u114 114),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z289,(R Z4170 u115 115),Z7396,Z289⟩,⟨Z1077,Z5013,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z5406 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z6759,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4757 u12 12) u76 76),(R Z7632 u52 52),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5109 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,(R Z5545 u114 114),Z2220,Z2220⟩,⟨Z3449,Z6868,Z3449,Z3449⟩⟩,⟨⟨Z683,(R (R Z4831 u12 12) u76 76),Z683,Z683⟩,⟨(R u62 Z1518 62),(R Z5217 u115 115),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2407 63),Z5730,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3707,(R Z6980 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3982 u12 12) u76 76),Z7215,(R u1 Z37 1)⟩,⟨Z964,Z4941,Z964,Z964⟩,⟨Z1900,Z5338,Z1900,Z1900⟩,⟨(R u63 Z2834 63),(R (R Z5854 u114 114) u115 115),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4319,(R Z7486 u52 52),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),Z5034,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2076,Z5454,Z2076,Z2076⟩,⟨(R u28 Z3081 28),Z6786,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4775 u12 12) u76 76),Z7723,(R Z487 u76 76)⟩,⟨Z1293,Z5148,Z1293,Z1293⟩,⟨Z2241,Z5582,Z2241,Z2241⟩,⟨Z3515,Z6886,Z3515,Z3515⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4860 u12 12) u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1606,Z5240,Z1606,Z1606⟩,⟨Z2454,(R Z5756 u115 115),Z2454,Z2454⟩,⟨Z3756,Z7030,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4012 u12 12) u76 76),Z7283,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z993 u52 52),Z4959,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5369,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2888,Z6489,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z332 71),Z4590,Z7542,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z5058,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z5482 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z6807,Z3322,Z3322⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4793 u12 12) u76 76) u114 114),Z7811,(R Z543 u76 76)⟩,⟨(R u95 Z1385 95),(R Z5173 u115 115),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5621,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3581,Z6911,Z3581,Z3581⟩⟩,⟨⟨Z804,(R (R (R Z4878 u12 12) u76 76) u115 115),Z804,Z804⟩,⟨(R u65 Z1700 65),(R Z5271 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u110 Z2495 110),(R Z5779 u115 115),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3787,Z7069,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4043 u12 12) u76 76),Z7312,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z4980,Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z5387,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z6732,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4738 u12 12) u76 76),Z7605,(R u71 Z364 71)⟩,⟨Z1217,Z5080,Z1217,Z1217⟩,⟨Z2177,Z5503,Z2177,Z2177⟩,⟨Z3382,Z6832,Z3382,Z3382⟩⟩,⟨⟨Z651,(R (R Z4811 u12 12) u76 76),Z7834,Z651⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5198,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R Z2347 u125 125),Z5647,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3645,Z6939,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4898 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5294,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2626,(R Z5803 u114 114),Z2626,Z2626⟩,⟨Z3835,Z7110,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,Z7145,(R u1 Z6 1)⟩,⟨Z864,Z4906,Z864,Z864⟩,⟨Z1802,(R Z5300 u114 114),Z1802,Z1802⟩,⟨(R Z2638 u52 52),(R Z5809 u115 115),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4070,(R Z7330 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z4985 u114 114),Z1051,Z1051⟩,⟨(R u7 Z1996 7),Z5393,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6741,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4744 u12 12) u76 76),Z7613,(R u71 Z369 71)⟩,⟨Z1223,Z5085,Z1223,Z1223⟩,⟨Z2196,(R Z5515 u114 114),Z2196,Z2196⟩,⟨Z3390,Z6857,Z3390,Z3390⟩⟩,⟨⟨Z658,(R (R Z4818 u12 12) u76 76),Z7847,Z658⟩,⟨(R u95 Z1484 95),(R Z5203 u115 115),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z5712 u115 115),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3654,Z6955,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,Z7167,(R u65 Z26 65)⟩,⟨(R Z915 u114 114),Z4927,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5324,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2764,(R (R Z5838 u114 114) u115 115),Z2764,Z2764⟩⟩,⟨⟨Z295,Z4240,Z7418,Z295⟩,⟨Z1084,Z5018,Z1084,Z1084⟩,⟨(R u36 Z2042 36),Z5413,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6764,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z436,(R (R (R Z4762 u12 12) u76 76) u114 114),(R Z7665 u52 52),Z436⟩,⟨(R u121 Z1270 121),Z5119,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,Z5562,Z2226,Z2226⟩,⟨Z3470,Z6875,Z3470,Z3470⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z4836 u12 12) u76 76),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u95 Z1582 95),Z5224,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2423,(R (R Z5738 u114 114) u115 115),Z2423,Z2423⟩,⟨Z3715,Z7010,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3990 u12 12) u76 76),(R Z7246 u52 52),(R u65 Z62 65)⟩,⟨Z970,(R Z4946 u114 114),Z970,Z970⟩,⟨Z1919,Z5345,Z1919,Z1919⟩,⟨(R u63 Z2843 63),(R Z5864 u115 115),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4407,Z7498,(R u71 Z320 71)⟩,⟨Z1129,Z5040,Z1129,Z1129⟩,⟨(R Z2082 u100 100),Z5461,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z3121 u92 92) u122 122),Z6794,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4780 u12 12) u76 76),(R Z7730 u52 52),(R Z492 u76 76)⟩,⟨Z1313,Z5153,Z1313,Z1313⟩,⟨(R u36 Z2247 36),Z5604,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3531,Z6893,Z3531,Z3531⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4865 u12 12) u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 Z1640 95),Z5245,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5765,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3761,Z7046,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4021 u12 12) u76 76),(R Z7288 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1006,Z4964,Z1006,Z1006⟩,⟨Z1954,Z5375,Z1954,Z1954⟩,⟨Z2911,Z6716,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z337 7),(R Z4686 u114 114),Z7549,(R u7 Z337 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5065,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2151,(R Z5488 u114 114),Z2151,Z2151⟩,⟨Z3337,Z6814,Z3337,Z3337⟩⟩,⟨⟨Z615,(R (R Z4799 u12 12) u76 76),(R Z7817 u52 52),Z615⟩,⟨(R u28 Z1398 28),(R Z5179 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2295,(R Z5632 u114 114),Z2295,Z2295⟩,⟨Z3589,Z6920,Z3589,Z3589⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4884 u12 12) u76 76) u115 115),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1712,Z5277,Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z5790 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3806,Z7078,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,Z7149,(R u1 Z13 1)⟩,⟨Z882,Z4911,Z882,Z882⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5305 u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z5818 u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩⟩,⟨⟨Z267,Z4127,(R Z7381 u52 52),Z267⟩,⟨Z1067,Z4989,Z1067,Z1067⟩,⟨(R u71 Z2012 71),(R Z5398 u115 115),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z6748,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4748 u12 12) u76 76),Z7623,(R u1 Z389 1)⟩,⟨Z1227,Z5095,Z1227,Z1227⟩,⟨Z2210,Z5519,Z2210,Z2210⟩,⟨Z3424,(R Z6861 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z666,(R (R Z4822 u12 12) u76 76),(R Z7851 u52 52),Z666⟩,⟨(R u62 Z1504 62),Z5208,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5719 u114 114),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3663,Z6964,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,Z7175,(R u65 Z30 65)⟩,⟨Z935,(R Z4932 u115 115),Z935,Z935⟩,⟨Z1871,Z5330,Z1871,Z1871⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5843 u115 115),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4262,Z7465,(R u7 Z304 7)⟩,⟨(R Z1098 u54 54),(R Z5023 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2054,Z5428,Z2054,Z2054⟩,⟨(R u57 Z3033 57),Z6773,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4766 u12 12) u76 76),(R Z7683 u52 52),(R Z461 u12 12)⟩,⟨(R u121 Z1277 121),Z5138,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2234,Z5569,Z2234,Z2234⟩,⟨Z3475,(R Z6879 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4852 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1591 95),(R Z5230 u115 115),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2440,(R Z5745 u115 115),Z2440,Z2440⟩,⟨Z3722,Z7015,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3998 u12 12) u76 76),Z7268,(R u65 Z66 65)⟩,⟨(R u28 Z975 28),Z4950,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1923,Z5349,Z1923,Z1923⟩,⟨(R (R Z2872 u115 115) u127 127),Z6029,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4548,Z7509,(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5045 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R Z5468 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6800,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4785 u12 12) u76 76),Z7800,(R Z517 u12 12)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5159 u114 114),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2254,Z5610,Z2254,Z2254⟩,⟨Z3547,Z6897,Z3547,Z3547⟩⟩,⟨⟨Z774,(R (R (R Z4870 u12 12) u76 76) u114 114),Z774,Z774⟩,⟨(R u1 Z1666 1),(R Z5262 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u110 Z2481 110),Z5770,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3776,Z7055,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4026 u12 12) u76 76) u114 114),Z7294,(R Z162 u12 12)⟩,⟨Z1015,Z4971,Z1015,Z1015⟩,⟨Z1963,Z5379,Z1963,Z1963⟩,⟨(R (R Z2926 u118 118) u128 128),Z6720,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4712,(R Z7562 u52 52),(R u7 Z341 7)⟩,⟨Z1203,Z5069,Z1203,Z1203⟩,⟨(R Z2161 u46 46),Z5492,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3355,Z6818,Z3355,Z3355⟩⟩,⟨⟨Z631,(R (R Z4804 u12 12) u76 76),(R Z7825 u52 52),Z631⟩,⟨(R u28 Z1405 28),(R Z5185 u115 115),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5636,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3596,Z6927,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5286 u114 114),Z1729,Z1729⟩,⟨(R u121 Z2551 121),Z5794,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3826,Z7087,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,Z7154,(R u1 Z17 1)⟩,⟨Z895,Z4917,Z895,Z895⟩,⟨(R u36 Z1822 36),Z5313,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2735,(R (R Z5823 u114 114) u115 115),Z2735,Z2735⟩⟩,⟨⟨Z271,Z4139,(R Z7393 u52 52),Z271⟩,⟨Z1074,(R Z5007 u115 115),Z1074,Z1074⟩,⟨(R u71 Z2019 71),(R (R Z5403 u114 114) u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6756,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4753 u12 12) u76 76),(R Z7628 u52 52),(R u65 Z418 65)⟩,⟨Z1232,Z5105,Z1232,Z1232⟩,⟨Z2216,Z5539,Z2216,Z2216⟩,⟨Z3443,Z6865,Z3443,Z3443⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4828 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1513 62),Z5214,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2402,(R Z5726 u114 114),Z2402,Z2402⟩,⟨Z3675,Z6976,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3976 u12 12) u76 76),Z7207,(R u65 Z34 65)⟩,⟨Z943,Z4937,Z943,Z943⟩,⟨Z1895,(R Z5335 u115 115),Z1895,Z1895⟩,⟨(R u63 Z2827 63),Z5848,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4299,Z7480,(R u7 Z309 7)⟩,⟨Z1105,(R Z5031 u115 115),Z1105,Z1105⟩,⟨Z2070,(R Z5438 u115 115),Z2070,Z2070⟩,⟨(R u121 Z3060 121),Z6779,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z483,(R (R Z4771 u12 12) u76 76),Z7708,Z483⟩,⟨(R u28 Z1289 28),(R Z5142 u114 114),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2238,(R Z5574 u114 114),Z2238,Z2238⟩,⟨Z3503,(R Z6883 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4856 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u95 Z1603 95) u127 127),Z5236,(R (R u95 Z1603 95) u127 127),(R (R u95 Z1603 95) u127 127)⟩,⟨(R Z2451 u127 127),Z5753,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3738,Z7023,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4007 u12 12) u76 76),Z7274,(R u65 Z70 65)⟩,⟨Z982,Z4956,Z982,Z982⟩,⟨Z1931,Z5366,Z1931,Z1931⟩,⟨(R (R Z2876 u115 115) u127 127),Z6329,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4575,(R Z7520 u52 52),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z5052,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),(R Z5475 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z6804 u52 52),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨Z538,(R (R Z4790 u12 12) u76 76),Z7808,Z538⟩,⟨(R u95 Z1378 95),(R Z5166 u114 114),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2271,Z5615,Z2271,Z2271⟩,⟨Z3568,Z6902,Z3568,Z3568⟩⟩,⟨⟨Z794,(R (R Z4874 u12 12) u76 76),Z794,Z794⟩,⟨(R u65 Z1694 65),Z5268,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,(R Z5775 u114 114),Z2489,Z2489⟩,⟨Z3783,Z7064,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4036 u12 12) u76 76),Z7303,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1021 u92 92),Z4975,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1981 7),(R Z5384 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2933 57),Z6726,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4735 u12 12) u76 76),Z7584,(R u71 Z361 71)⟩,⟨Z1210,Z5077,Z1210,Z1210⟩,⟨(R u110 Z2167 110),(R Z5497 u114 114),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3375,(R Z6827 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z647,(R (R (R Z4808 u12 12) u76 76) u115 115),(R Z7830 u52 52),Z647⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5194,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u110 Z2330 110),(R Z5643 u115 115),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3620,Z6933,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4894 u12 12) u76 76) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5290,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2582 u52 52) u54 54),Z5799,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3830,Z7092,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,Z7163,(R u65 Z21 65)⟩,⟨Z907,Z4922,Z907,Z907⟩,⟨(R u36 Z1829 36),Z5319,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5828 u115 115),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R Z4172 u115 115),Z7398,Z290⟩,⟨Z1078,Z5014,Z1078,Z1078⟩,⟨Z2030,(R Z5408 u115 115),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6760,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4758 u12 12) u76 76),Z7639,(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5110 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,Z5547,Z2222,Z2222⟩,⟨Z3451,Z6869,Z3451,Z3451⟩⟩,⟨⟨(R u110 Z685 110),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u62 Z1519 62),Z5218,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2409 63),(R Z5732 u114 114),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3708,Z6987,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3985 u12 12) u76 76),Z7221,(R u1 Z38 1)⟩,⟨(R Z966 u115 115),Z4942,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1903,Z5341,Z1903,Z1903⟩,⟨(R u63 Z2836 63),(R (R Z5855 u114 114) u115 115),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4334,Z7487,(R u7 Z316 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5036 u114 114),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2077 u100 100),Z5455,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6788,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4776 u12 12) u76 76),Z7724,(R Z488 u76 76)⟩,⟨(R u28 Z1299 28),Z5149,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2242,Z5598,Z2242,Z2242⟩,⟨Z3517,Z6887,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4861 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u28 Z1617 28),(R Z5241 u114 114),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2459,Z5757,Z2459,Z2459⟩,⟨Z3757,Z7031,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4014 u12 12) u76 76),Z7284,(R u7 (R u1 Z99 1) 7)⟩,⟨Z997,(R Z4960 u114 114),Z997,Z997⟩,⟨(R (R Z1949 u46 46) u54 54),Z5370,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6709 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4632 u115 115),Z7543,(R u71 Z333 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5059,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 Z2128 121),(R Z5483 u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z6810,Z3326,Z3326⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4794 u12 12) u76 76) u115 115),Z7812,(R Z544 u76 76)⟩,⟨(R u95 Z1386 95),Z5174,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R Z2291 u76 76),Z5625,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3582,Z6912,Z3582,Z3582⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4879 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1701 65),(R Z5272 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,(R Z5780 u115 115),Z2498,Z2498⟩,⟨Z3789,Z7070,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4044 u12 12) u76 76),Z7317,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z4981,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5388,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6733,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4740 u12 12) u76 76),Z7606,(R u71 Z365 71)⟩,⟨Z1219,Z5081,Z1219,Z1219⟩,⟨(R u110 Z2180 110),Z5504,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3384,Z6834,Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R Z4813 u12 12) u76 76),Z7836,Z652⟩,⟨Z1447,Z5199,Z1447,Z1447⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5648,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3647,Z6941,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4899 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z5295,Z1765,Z1765⟩,⟨Z2632,(R Z5804 u114 114),Z2632,Z2632⟩,⟨Z3837,Z7120,Z3837,Z3837⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39579 ok39579)
