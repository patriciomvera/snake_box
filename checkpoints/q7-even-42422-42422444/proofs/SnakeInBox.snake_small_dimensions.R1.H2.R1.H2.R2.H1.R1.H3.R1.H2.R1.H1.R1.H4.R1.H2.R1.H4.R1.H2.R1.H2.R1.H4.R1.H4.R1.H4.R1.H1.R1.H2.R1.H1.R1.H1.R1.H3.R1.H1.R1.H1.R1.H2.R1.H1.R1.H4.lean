import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s16034 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1032304) (lf 155653) (lf 155653)) (node (lf 12148048020) (lf 972858889278324756) (lf 12148048020) (lf 12148048020)) (lf 1892455) (lf 1138814)) (node (node (lf 1695903) (lf 1008905281033994292) (lf 1695903) (lf 1695903)) (node (lf 1581246) (lf 7969885260326791331908) (lf 1581246) (lf 1581246)) (lf 2023635) (lf 8486204919017992585240)) (node (node (lf 10268876937) (lf 9150548947436481200212) (lf 10268876937) (lf 10268876937)) (lf 13893198023) (lf 3522845) (lf 98966515908636)) (node (node (lf 127005875364007) (lf 855758701360300040) (lf 127005875364007) (lf 127005875364007)) (lf 66526426882073) (lf 3252619) (lf 116560447045686))) (node (node (node (lf 2483101701) (lf 116553870164012) (lf 2483101701) (lf 2483101701)) (node (lf 8120705079) (lf 104458973855776) (lf 8120705079) (lf 8120705079)) (lf 9076870068535266394310) (lf 1008906381418037302)) (node (node (lf 1220755) (lf 864791192469504054) (lf 1220755) (lf 1220755)) (lf 6912925767) (lf 8523800631) (lf 136349643374616)) (node (node (lf 18143888187405) (lf 1035945570495938646) (lf 18143888187405) (lf 18143888187405)) (lf 6107603027) (lf 3178809) (lf 1116978477548273692)) (node (node (lf 26941055082509) (lf 8781623031379431981064) (lf 26941055082509) (lf 26941055082509)) (lf 123709622493337) (lf 3359103) (lf 12885524544))) (node (node (node (lf 9739988966106397196292) (lf 7822239241346715402292) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4094124061) (lf 7969849217236121141290) (lf 4094124061) (lf 4094124061)) (lf 1957999) (lf 1116998270033264704)) (node (node (lf 117108525670547) (lf 9150593966940080570422) (lf 117108525670547) (lf 117108525670547)) (lf 5436399625) (lf 16712007896) (lf 7822239225953552613400)) (node (node (lf 1302683) (lf 1117015860944175200) (lf 1302683) (lf 1302683)) (lf 118761551708356) (lf 3391829) (lf 7822284264148849655836)) (node (node (lf 16040468655) (lf 693631310576697356) (lf 16040468655) (lf 16040468655)) (lf 69825498701911) (lf 10469212171) (lf 117661971955796))) (node (node (node (lf 1155085) (lf 954862082686812212) (lf 1155085) (lf 1155085)) (node (lf 106115691372719) (lf 8560262124484747264048) (lf 106115691372719) (lf 106115691372719)) (lf 62129856913457) (lf 7516930055)) (node (node (lf 12282224793) (lf 8265096213702441074752) (lf 12282224793) (lf 12282224793)) (lf 113263322349706) (lf 3260681) (lf 83569997873176)) (node (node (lf 11476967587) (lf 630578716770140168) (lf 11476967587) (lf 11476967587)) (lf 122609976631495) (lf 3490145) (lf 100067638165556)) (node (node (lf 12886352016) (lf 972854491232206860) (lf 12886352016) (lf 12886352016)) (lf 15101313240) (lf 622603) (lf 917594)))) (node (node (node (node (lf 1138821) (lf 1008905279020367916) (lf 1138821) (lf 1138821)) (node (lf 7986405415) (lf 855768595756744730) (lf 7986405415) (lf 7986405415)) (lf 108203214782563847118798918) (lf 136348770959404)) (node (node (lf 1140957193) (lf 864791188308705334) (lf 1140957193) (lf 1140957193)) (node (lf 13624713411) (lf 8560262135479863541828) (lf 13624713411) (lf 13624713411)) (lf 1728691) (lf 98966247473176)) (node (node (lf 118757524668552) (lf 1008922872280514644) (lf 118757524668552) (lf 118757524668552)) (lf 16040845519) (lf 3211559) (lf 116558702215196)) (node (node (lf 126456052433063) (lf 7305793433487435923464) (lf 126456052433063) (lf 126456052433063)) (lf 5973385241) (lf 3449251) (lf 126456051843126))) (node (node (node (lf 11074084997) (lf 8456192044) (lf 11074084997) (lf 11074084997)) (node (lf 8120606745) (lf 107757508788256) (lf 8120606745) (lf 8120606745)) (lf 1908841) (lf 105562444922938)) (node (node (lf 1269907) (lf 100064014467126) (lf 1269907) (lf 1269907)) (lf 127008023109831) (lf 16712130791) (lf 963853888912719896)) (node (node (lf 10478020867438799912972) (lf 1117010363788755030) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 14295916691) (lf 3277119) (lf 8264952078723155656732)) (node (node (lf 3288719399) (lf 6124985642184786214924) (lf 3288719399) (lf 3288719399)) (lf 1008925627905638552) (lf 3473791) (lf 123158187999296))) (node (node (node (lf 9664798852) (lf 9150404814656219037748) (lf 9664798852) (lf 9664798852)) (node (lf 4094074925) (lf 1071950177185169450) (lf 4094074925) (lf 4094074925)) (lf 69826438324327) (lf 8456339467)) (node (node (lf 99516071190661) (lf 100064014762038) (lf 99516071190661) (lf 99516071190661)) (lf 5973352517) (lf 1007675) (lf 8486322012608304431128)) (node (node (lf 14966841503) (lf 1117019159479058534) (lf 14966841503) (lf 14966841503)) (lf 118761551593620) (lf 3408215) (lf 1116978477951549468)) (node (node (lf 12819226791) (lf 7305604284502109274124) (lf 12819226791) (lf 12819226791)) (lf 123710025162959) (lf 864776899690758172) (lf 14227996756))) (node (node (node (lf 79174300680324) (lf 8265096207105371308084) (lf 79174300680324) (lf 79174300680324)) (node (lf 105565935550622) (lf 7969876249829001691198) (lf 105565935550622) (lf 105565935550622)) (lf 1657386792662138928) (lf 1117015862219309152)) (node (node (lf 14429905043) (lf 963875881829974080) (lf 14429905043) (lf 14429905043)) (lf 1495239061920055308) (lf 3162383) (lf 8486457120597125791768)) (node (node (lf 12013854883) (lf 693629111553441800) (lf 12013854883) (lf 12013854883)) (lf 16577650887) (lf 3391851) (lf 116560312827956)) (node (node (lf 3959873587) (lf 8781695091172493295628) (lf 3959873587) (lf 3959873587)) (lf 7181492323) (lf 1138778) (lf 15033253984)))) (node (node (node (node (lf 1204363) (lf 98964502642732) (lf 1204363) (lf 1204363)) (node (lf 12819292327) (lf 972862187813208090) (lf 12819292327) (lf 12819292327)) (lf 135805324288199) (lf 98961147199499)) (node (node (lf 3288604689) (lf 1116992771199549494) (lf 3288604689) (lf 3288604689)) (node (lf 14161600707) (lf 8781650087062056714310) (lf 14161600707) (lf 14161600707)) (lf 958517) (lf 10201169944)) (node (node (lf 85232590957989897410068490) (lf 1117009264277127252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 7583965261) (lf 3195179) (lf 10469900316)) (node (node (lf 90068884478223274941366282) (lf 8560172030501967134728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8120901657) (lf 3219847) (lf 12214845494))) (node (node (node (lf 13221601413) (lf 1116998268757737516) (lf 13221601413) (lf 13221601413)) (node (lf 1405189058732671000) (lf 1071975465952673824) (lf 1405189058732671000) (lf 1405189058732671000)) (lf 16712016103) (lf 9329164346)) (node (node (lf 1220629) (lf 954863185017077814) (lf 1220629) (lf 1220629)) (lf 126458200178887) (lf 16577781943) (lf 83571339788312)) (node (node (lf 10537304204) (lf 126451354222682) (lf 10537304204) (lf 10537304204)) (lf 1744981) (lf 3408201) (lf 9150395794262824747036)) (node (node (lf 4228243499) (lf 7231790286609372577804) (lf 4228243499) (lf 4228243499)) (lf 52232909840411) (lf 10201686040) (lf 136352327729216))) (node (node (node (lf 106507) (lf 98963563167796) (lf 106507) (lf 106507)) (node (lf 35738356244535) (lf 855780691592855600) (lf 35738356244535) (lf 35738356244535)) (lf 110621361578709332299202606) (lf 1117009265149542484)) (node (node (lf 117110136348821) (lf 105561572507706) (lf 117110136348821) (lf 117110136348821)) (lf 5973254153) (lf 14093884496544902529086) (lf 819738703521300504)) (node (node (lf 53330676293657) (lf 136347898544234) (lf 53330676293657) (lf 53330676293657)) (lf 12618104419557713788998) (lf 3391835) (lf 12885426220)) (node (node (lf 62125695688749) (lf 891789696731185164) (lf 62125695688749) (lf 62125695688749)) (lf 122609909481630) (lf 1138732) (lf 123159664394326))) (node (node (node (lf 1187979) (lf 9150539922645040398388) (lf 1187979) (lf 1187979)) (node (lf 1581121) (lf 7969885257028256448574) (lf 1581121) (lf 1581121)) (lf 1007735) (lf 8456585227)) (node (node (lf 117659959230610) (lf 105561572900928) (lf 117659959230610) (lf 117659959230610)) (lf 6376005711) (lf 3293455) (lf 8486466127796380549144)) (node (node (lf 12148056227) (lf 74772159660040) (lf 12148056227) (lf 12148056227)) (lf 5973401685) (lf 3285391) (lf 126455917625396)) (node (node (lf 12282388643) (lf 7231817312605183361044) (lf 12282388643) (lf 12282388643)) (lf 15504007363) (lf 1138794) (lf 15435907174)))) (node (node (node (node (lf 1597587) (lf 100062672109612) (lf 1597587) (lf 1597587)) (node (lf 4362526773) (lf 8560262112390119358490) (lf 4362526773) (lf 4362526773)) (lf 127008828350631) (lf 98964502642699)) (node (node (lf 11879456909) (lf 8265006136212335362102) (lf 11879456909) (lf 11879456909)) (node (lf 5704884293) (lf 1044953867785797712) (lf 5704884293) (lf 5704884293)) (lf 8121147479) (lf 123155503644696)) (node (node (lf 1286173) (lf 8486511197877514797142) (lf 1286173) (lf 1286173)) (lf 7583965201) (lf 3211569) (lf 85765799641116)) (node (node (lf 11476942986) (lf 8560181037701221892104) (lf 11476942986) (lf 11476942986)) (lf 136904298930391) (lf 3441021) (lf 15033172026))) (node (node (node (lf 7231862348606289805445) (lf 123152416636972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 94905178115550791936065562) (lf 7969849215037097885734) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 13355992209000575549514) (lf 1008911876090232839)) (node (node (lf 46731190509573) (lf 1008906378532306998) (lf 46731190509573) (lf 46731190509573)) (lf 7047012421) (lf 13872496543863466164312) (lf 810731503327019032)) (node (node (lf 6375612447) (lf 8456634458) (lf 6375612447) (lf 6375612447)) (lf 119311307530437) (lf 3457357) (lf 819740901605031964)) (node (node (lf 7449600047) (lf 7969660049559096819724) (lf 7449600047) (lf 7449600047)) (lf 12765696388194831515674) (lf 1008889885857349643) (lf 15033172044))) (node (node (node (lf 1155211) (lf 8265006135112823734324) (lf 1155211) (lf 1155211)) (node (lf 69823350956087) (lf 882802289357127728) (lf 69823350956087) (lf 69823350956087)) (lf 16040706222) (lf 117654858416139)) (node (node (lf 7822230220957885309074) (lf 136347495776314) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 7047094281) (lf 3482023) (lf 954846689524023320)) (node (node (lf 2617548835) (lf 855780694075883568) (lf 2617548835) (lf 2617548835)) (lf 14967054551) (lf 3318163) (lf 868396)) (node (node (lf 11216124835161333678096) (lf 7969759128750899150860) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1585320401457315920) (lf 475147) (lf 14362329174))) (node (node (node (lf 1302667) (lf 1035926877187555380) (lf 1302667) (lf 1302667)) (node (lf 35738356162593) (lf 1044939574134571070) (lf 35738356162593) (lf 35738356162593)) (lf 1007699) (lf 702645109854011416)) (node (node (lf 2214797333) (lf 136347495825484) (lf 2214797333) (lf 2214797333)) (lf 7449731147) (lf 3293467) (lf 83570400641048)) (node (node (lf 10847144907794593103878) (lf 7305703361494888349704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 66526963769431) (lf 3457393) (lf 12080627764)) (node (node (lf 99517816152213) (lf 765693303332274196) (lf 99517816152213) (lf 99517816152213)) (lf 1908901) (lf 16643981323) (lf 917610))))) (node (node (node (node (node (lf 286725) (lf 16644030584) (lf 286725) (lf 286725)) (node (lf 1499191) (lf 1071938082556870676) (lf 1499191) (lf 1499191)) (lf 61029942616135) (lf 105562444922924)) (node (node (lf 1695919) (lf 1116991671688364084) (lf 1695919) (lf 1695919)) (node (lf 12953567408) (lf 8560181070686570725444) (lf 12953567408) (lf 12953567408)) (lf 2023603) (lf 9150287705672744402968)) (node (node (lf 14563877013) (lf 1035944469373599828) (lf 14563877013) (lf 14563877013)) (lf 16040714443) (lf 3178785) (lf 100066027552796)) (node (node (lf 100067236438178) (lf 7969849198544423469064) (lf 100067236438178) (lf 100067236438178)) (lf 6510288981) (lf 3375481) (lf 117659958689846))) (node (node (node (lf 4630585349) (lf 7114014764) (lf 4630585349) (lf 4630585349)) (node (lf 8120623129) (lf 972881979022753824) (lf 8120623129) (lf 8120623129)) (lf 9076870068535266394278) (lf 100064014286855)) (node (node (lf 10403094675) (lf 100061598548022) (lf 10403094675) (lf 10403094675)) (lf 98531217821735768159698950) (lf 7986798679) (lf 10201579544)) (node (node (lf 10478020867438799962132) (lf 1117010363385987158) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 6107619411) (lf 3277113) (lf 810733698726395932)) (node (node (lf 11068316686594672508940) (lf 5682263784414951669772) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 136903762026649) (lf 3383707) (lf 116561118134336))) (node (node (node (lf 84122371432581) (lf 7896026217641687826484) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362575925) (lf 8560145027595900534826) (lf 4362575925) (lf 4362575925)) (lf 62129856929895) (lf 105562445430848)) (node (node (lf 117110136283283) (lf 1008906380545622070) (lf 117110136283283) (lf 117110136283283)) (lf 7047159879) (lf 1040507) (lf 7896026202248525037592)) (node (node (lf 12819095707) (lf 123153758945376) (lf 12819095707) (lf 12819095707)) (lf 118761551708308) (lf 3424597) (lf 9150449837458353291292)) (node (node (lf 11745452199) (lf 6272586616372495335436) (lf 11745452199) (lf 11745452199)) (lf 69825498701903) (lf 10470121500) (lf 14227816532))) (node (node (node (lf 42334217805837) (lf 98963563315252) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115691372703) (lf 8781695110963702595632) (lf 106115691372703) (lf 106115691372703)) (lf 62129856716849) (lf 136348770959450)) (node (node (lf 14429708441) (lf 9150539929242110165056) (lf 14429708441) (lf 14429708441)) (lf 44535388921925) (lf 3293449) (lf 83571340050456)) (node (node (lf 12013838499) (lf 5682263782215928414216) (lf 12013838499) (lf 12013838499)) (lf 14430134471) (lf 3514795) (lf 12080070708)) (node (node (lf 1466419) (lf 1044912086343876620) (lf 1466419) (lf 1466419)) (lf 1843422) (lf 14227767307) (lf 16643981402)))) (node (node (node (node (lf 1204357) (lf 1035926877187244076) (lf 1204357) (lf 1204357)) (node (lf 105015642841255) (lf 882790193923620890) (lf 105015642841255) (lf 105015642841255)) (lf 128108608643271) (lf 8456077323)) (node (node (lf 3288473613) (lf 1008906378532044854) (lf 3288473613) (lf 3288473613)) (node (lf 14161584323) (lf 972886377069412422) (lf 14161584323) (lf 14161584323)) (lf 135255098540210) (lf 100065759117336)) (node (node (lf 1269787) (lf 9150593983432754987092) (lf 1269787) (lf 1269787)) (lf 6510223439) (lf 3227943) (lf 117658213859356)) (node (node (lf 1035927981531652258) (lf 7453367386077380771848) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 66526426865689) (lf 3473785) (lf 12214681654))) (node (node (node (lf 13221568645) (lf 954868679756480556) (lf 13221568645) (lf 13221568645)) (node (lf 8120705049) (lf 108857020432416) (lf 8120705049) (lf 8120705049)) (lf 7584161895) (lf 123154631229498)) (node (node (lf 1466515) (lf 954863182601158710) (lf 1466515) (lf 1466515)) (lf 117661570228418) (lf 16712130775) (lf 83568923869208)) (node (node (lf 86321998758028) (lf 1035951066443415642) (lf 86321998758028) (lf 86321998758028)) (lf 14430134467) (lf 3309887) (lf 8486313007608072929308)) (node (node (lf 4228259887) (lf 6272559594774731063308) (lf 4228259887) (lf 4228259887)) (lf 1117012018962530456) (lf 3506559) (lf 126456722931776))) (node (node (node (lf 10201669764) (lf 819754096684089396) (lf 10201669764) (lf 10201669764)) (node (lf 4094074909) (lf 8191327239711350259754) (lf 4094074909) (lf 4094074909)) (lf 69826438324303) (lf 963886877818667092)) (node (node (lf 117110136316053) (lf 1116992771602710582) (lf 117110136316053) (lf 117110136316053)) (lf 7047094341) (lf 208915397509180) (lf 819738702179123224)) (node (node (lf 35736342732825) (lf 1117019159881777254) (lf 35736342732825) (lf 35736342732825)) (lf 1761367) (lf 3424599) (lf 12080021548)) (node (node (lf 16040452263) (lf 7969687071156861091852) (lf 16040452263) (lf 16040452263)) (lf 123710025162911) (lf 1008892087766876188) (lf 136353669906516))) (node (node (node (lf 85771571798154) (lf 8486457135990288580660) (lf 85771571798154) (lf 85771571798154)) (node (lf 105565935485086) (lf 8191237178713918963774) (lf 105565935485086) (lf 105565935485086)) (lf 1657386792259289136) (lf 123154631475296)) (node (node (lf 14429905055) (lf 105561572720704) (lf 14429905055) (lf 14429905055)) (lf 1695823) (lf 3211535) (lf 9150539907251877609496)) (node (node (lf 15235080355) (lf 855758700152094728) (lf 15235080355) (lf 15235080355)) (lf 9076798002144061571270) (lf 3457387) (lf 117659824472116)) (node (node (lf 12282405043) (lf 693635708623208468) (lf 12282405043) (lf 12282405043)) (lf 1892579) (lf 15033171979) (lf 15033303136)))) (node (node (node (node (lf 1335435) (lf 100059450884140) (lf 1335435) (lf 1335435)) (node (lf 16577454263) (lf 999883785980084250) (lf 16577454263) (lf 16577454263)) (lf 128108608413863) (lf 98963160465419)) (node (node (lf 5436088337) (lf 864791189114060854) (lf 5436088337) (lf 5436088337)) (node (lf 15235342531) (lf 972888576092667978) (lf 15235342531) (lf 15235342531)) (lf 2023543) (lf 116558433779736)) (node (node (lf 711654513434574986) (lf 1035945568885227606) (lf 711654513434574986) (lf 711654513434574986)) (lf 62128917192781) (lf 3309867) (lf 136349911810076)) (node (node (lf 90068884532267569981440010) (lf 8781532959386884407304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 123709622509781) (lf 3375485) (lf 12885426234))) (node (node (node (lf 11074183301) (lf 105561572507692) (lf 11074183301) (lf 11074183301)) (node (lf 34638576050203) (lf 7969759141945038684196) (lf 34638576050203) (lf 34638576050203)) (lf 16644907238) (lf 105562445021248)) (node (node (lf 29139004497941) (lf 963870381855916086) (lf 29139004497941) (lf 29139004497941)) (lf 1035945575865442498) (lf 16577650871) (lf 810731500911099928)) (node (node (lf 1302559) (lf 126452293746778) (lf 1302559) (lf 1302559)) (lf 12544308436063486623812) (lf 3375437) (lf 810733703289798684)) (node (node (lf 7449468971) (lf 7305577262904345001996) (lf 7449468971) (lf 7449468971)) (lf 12765696389844703002698) (lf 810731505138958360) (lf 12885934144))) (node (node (node (lf 221195) (lf 1116991671687921716) (lf 221195) (lf 221195)) (node (lf 35738356244527) (lf 7969849220534656024624) (lf 35738356244527) (lf 35738356244527)) (lf 16040902862) (lf 116557561708628)) (node (node (lf 117110136283269) (lf 1117009263874179130) (lf 117110136283269) (lf 117110136283269)) (lf 7046995977) (lf 14093884496544902398014) (lf 7822284261949826400280)) (node (node (lf 87045020344130017658339344) (lf 136347898544240) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 119311441748167) (lf 3473755) (lf 14362001452)) (node (node (lf 62126769446957) (lf 972854491231813644) (lf 62126769446957) (lf 62126769446957)) (lf 53332690018385) (lf 12080734260) (lf 126458199326806))) (node (node (node (lf 1302673) (lf 954862085505450036) (lf 1302673) (lf 1302673)) (node (lf 4362592317) (lf 8560181067388035842110) (lf 4362592317) (lf 4362592317)) (lf 974947) (lf 136348770959472)) (node (node (lf 117659959279768) (lf 1116998269160849472) (lf 117659959279768) (lf 117659959279768)) (lf 7449747535) (lf 3326223) (lf 9150548914451132366872)) (node (node (lf 12148056197) (lf 7231889363602151653384) (lf 12148056197) (lf 12148056197)) (lf 66526426882133) (lf 3309935) (lf 12080463924)) (node (node (lf 12282388627) (lf 7305604288900155785236) (lf 12282388627) (lf 12282388627)) (lf 15504007331) (lf 917511) (lf 15435956326)))) (node (node (node (node (lf 1597603) (lf 100063074762796) (lf 1597603) (lf 1597603)) (node (lf 3691421721) (lf 855780690384781344) (lf 3691421721) (lf 3691421721)) (lf 135805726941383) (lf 864791193341919286)) (node (node (lf 11879456905) (lf 8486367065097252634678) (lf 11879456905) (lf 11879456905)) (node (lf 14295802051) (lf 1071975465952673872) (lf 14295802051) (lf 14295802051)) (lf 8121147447) (lf 126454038577176)) (node (node (lf 18143888236565) (lf 1008923971792142422) (lf 18143888236565) (lf 18143888236565)) (lf 101553901350691461298487312) (lf 3244337) (lf 864776894657429532)) (node (node (lf 26941055131685) (lf 972852292208951304) (lf 26941055131685) (lf 26941055131685)) (lf 123709622509721) (lf 3473789) (lf 917562))) (node (node (node (lf 73735) (lf 819754092120686644) (lf 73735) (lf 73735)) (node (lf 4362575931) (lf 972868784883367974) (lf 4362575931) (lf 4362575931)) (lf 13355992209000575549482) (lf 1008911876090232843)) (node (node (lf 46732801187861) (lf 100062672404534) (lf 46732801187861) (lf 46732801187861)) (lf 4765294601) (lf 16712122600) (lf 9150395792063801491480)) (node (node (lf 4228112411) (lf 136347898544218) (lf 4228112411) (lf 4228112411)) (lf 119311307530389) (lf 3490125) (lf 864776894657544220)) (node (node (lf 11879702699) (lf 8191020978444014092300) (lf 11879702699) (lf 11879702699)) (lf 1826911) (lf 1008889888743620632) (lf 868428))) (node (node (node (lf 1269899) (lf 8486367063997741006900) (lf 1269899) (lf 1269899)) (node (lf 69823216705591) (lf 7969876242132420296752) (lf 69823216705591) (lf 69823216705591)) (lf 131407076245678) (lf 1117010364661170262)) (node (node (lf 7822230218758660702340) (lf 136347495825466) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7047159817) (lf 3514795) (lf 963853888912982040)) (node (node (lf 2885984291) (lf 999917872384557144) (lf 2885984291) (lf 2885984291)) (lf 135804250415303) (lf 3375457) (lf 917548)) (node (node (lf 105564995960976) (lf 7969786150348663422988) (lf 105564995960976) (lf 105564995960976)) (lf 1585320401457315872) (lf 1138746) (lf 15033172058))) (node (node (node (lf 1433739) (lf 98963563429940) (lf 1433739) (lf 1433739)) (node (lf 4362477601) (lf 8191327250706466537534) (lf 4362477601) (lf 4362477601)) (lf 811091) (lf 7822122132363240767512)) (node (node (lf 1677893641) (lf 963886874530332756) (lf 1677893641) (lf 1677893641)) (lf 6375989319) (lf 3375389) (lf 9150593950447406153752)) (node (node (lf 10847144912193109417990) (lf 792708306576998408) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 53332287348761) (lf 3482023) (lf 12214288438)) (node (node (lf 12148162724) (lf 855765297221861396) (lf 12148162724) (lf 12148162724)) (lf 15637979301) (lf 16644137080) (lf 16643981418))))) (node (node (node (node (node (lf 286739) (lf 819754091852234796) (lf 286739) (lf 286739)) (node (lf 4228309043) (lf 8560262109091584475156) (lf 4228309043) (lf 4228309043)) (lf 61029942616103) (lf 5100634123)) (node (node (lf 927837191354318986) (lf 98964503134260) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1581232) (lf 972885277557784644) (lf 1581232) (lf 1581232)) (lf 1859795) (lf 702645113209454616)) (node (node (lf 14563877001) (lf 116555749474388) (lf 14563877001) (lf 14563877001)) (lf 14966972615) (lf 3277089) (lf 105563585773596)) (node (node (lf 126455515504802) (lf 8560145008904202862600) (lf 126455515504802) (lf 126455515504802)) (lf 66526963769429) (lf 3408249) (lf 12214550582))) (node (node (node (lf 9463472261) (lf 7516667948) (lf 9463472261) (lf 9463472261)) (node (lf 4362510361) (lf 1071961172301299744) (lf 4362510361) (lf 4362510361)) (lf 9076843046387410583718) (lf 100064014286859)) (node (node (lf 12013707411) (lf 1008906378532192310) (lf 12013707411) (lf 12013707411)) (lf 127007486173379) (lf 7986798647) (lf 83567984345112)) (node (node (lf 10478020867438799962124) (lf 117656200757334) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 14430150867) (lf 3359035) (lf 7084360458003596869660)) (node (node (lf 1433647) (lf 666609712812425228) (lf 1433647) (lf 1433647)) (lf 136904298930329) (lf 3408255) (lf 117660629778496))) (node (node (node (lf 83572548509828) (lf 8264961099116549947444) (lf 83572548509828) (lf 83572548509828)) (node (lf 4362575917) (lf 972870983906623530) (lf 4362575917) (lf 4362575917)) (lf 69826572574827) (lf 7114162187)) (node (node (lf 99516339658901) (lf 100063075188790) (lf 99516339658901) (lf 99516339658901)) (lf 5973270537) (lf 1007723) (lf 819738701105381400)) (node (node (lf 1564831) (lf 1117015861346893920) (lf 1564831) (lf 1564831)) (lf 972894631594852500) (lf 3490133) (lf 8486457122796149047324)) (node (node (lf 12819226795) (lf 7010456379322219577356) (lf 12819226795) (lf 12819226795)) (lf 69825364451415) (lf 810733704162213916) (lf 123159530176596))) (node (node (node (lf 80999653353768227677749252) (lf 98964502839348) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 864796144030826654) (lf 7305793463174249873470) (lf 864796144030826654) (lf 864796144030826654)) (lf 62129454063665) (lf 9329164378)) (node (node (lf 14429905049) (lf 8486466149786613104704) (lf 14429905049) (lf 14429905049)) (lf 44535388921869) (lf 3260685) (lf 7896161310237346398232)) (node (node (lf 15235063971) (lf 666607513789169672) (lf 15235063971) (lf 15235063971)) (lf 135804653068487) (lf 3359079) (lf 105565196386356)) (node (node (lf 3691421747) (lf 8560262104693537964044) (lf 3691421747) (lf 3691421747)) (lf 15101313240) (lf 14228217940) (lf 1032282)))) (node (node (node (node (lf 1335429) (lf 98963563118636) (lf 1335429) (lf 1335429)) (node (lf 12819292339) (lf 891797393312579610) (lf 12819292339) (lf 12819292339)) (lf 131407277777095) (lf 819754097556504628)) (node (node (lf 2214731785) (lf 100062672142390) (lf 2214731785) (lf 2214731785)) (node (lf 15235326147) (lf 1044943972181082182) (lf 15235326147) (lf 15235326147)) (lf 991349) (lf 10201022488)) (node (node (lf 50031738724379) (lf 1008922873220038740) (lf 50031738724379) (lf 50031738724379)) (lf 62128917192783) (lf 3260711) (lf 10469720092)) (node (node (lf 58827831877675) (lf 882780299124572168) (lf 58827831877675) (lf 58827831877675)) (lf 8120967257) (lf 3506553) (lf 12214730806))) (node (node (node (lf 10000375941) (lf 1008911876090232876) (lf 10000375941) (lf 10000375941)) (node (lf 1405158271735988248) (lf 118753162035232) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 8121032807) (lf 9329000506)) (node (node (lf 1728659) (lf 8265096208204882935862) (lf 1728659) (lf 1728659)) (lf 126457663250626) (lf 16712130743) (lf 1035911484024389656)) (node (node (lf 10537353364) (lf 123152819290202) (lf 10537353364) (lf 10537353364)) (lf 14430134419) (lf 3547567) (lf 810733701947621404)) (node (node (lf 7449485359) (lf 6493920523659648335884) (lf 7449485359) (lf 7449485359)) (lf 1117015867454570648) (lf 100064886702087) (lf 12885770304))) (node (node (node (lf 10201727113) (lf 864790088797077556) (lf 10201727113) (lf 10201727113)) (node (lf 4094009373) (lf 8560262121186212380714) (lf 4094009373) (lf 4094009373)) (lf 69826438291503) (lf 1008922874092453972)) (node (node (lf 99516339626117) (lf 954868679756480570) (lf 99516339626117) (lf 99516339626117)) (lf 5436383241) (lf 69826438225983) (lf 819738702581776408)) (node (node (lf 53328528777241) (lf 136347495825514) (lf 53328528777241) (lf 53328528777241)) (lf 103367511432038939215151174) (lf 3490135) (lf 12214255660)) (node (node (lf 16040583343) (lf 765688905285763084) (lf 16040583343) (lf 16040583343)) (lf 123160269340878) (lf 1116978478823964700) (lf 14228111444))) (node (node (node (lf 85771370446980) (lf 954862084163272756) (lf 85771370446980) (lf 85771370446980)) (node (lf 864796144030826654) (lf 8781532989073698357310) (lf 864796144030826654) (lf 864796144030826654)) (lf 958563) (lf 136347495776267)) (node (node (lf 100066162573458) (lf 9150593972437638709312) (lf 100066162573458) (lf 100066162573458)) (lf 5436465227) (lf 3244303) (lf 963853889181499416)) (node (node (lf 8338730055520019054755) (lf 882780298318970888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1777753) (lf 3506539) (lf 12080332852)) (node (node (lf 12148170915) (lf 6272586620770541846548) (lf 12148170915) (lf 12148170915)) (lf 1859779) (lf 15033524320) (lf 136354475212896)))) (node (node (node (node (lf 1597579) (lf 864791188308672556) (lf 1597579) (lf 1597579)) (node (lf 16577388711) (lf 7969849208440028119066) (lf 16577388711) (lf 16577388711)) (lf 131407143526599) (lf 98963563118603)) (node (node (lf 5436219409) (lf 7822284278442500816950) (lf 5436219409) (lf 5436219409)) (node (lf 14161633475) (lf 1044946171204337738) (lf 14161633475) (lf 14161633475)) (lf 8523817079) (lf 117657945423896)) (node (node (lf 86871888846986) (lf 117655261102166) (lf 86871888846986) (lf 86871888846986)) (lf 7584096337) (lf 3457325) (lf 10470015004)) (node (node (lf 95668988559498) (lf 891787498379329544) (lf 95668988559498) (lf 95668988559498)) (lf 136903762043093) (lf 3391869) (lf 14227767354))) (node (node (node (lf 13221666949) (lf 116555346772012) (lf 13221666949) (lf 13221666949)) (node (lf 94905178124558541550665770) (lf 7969786163542802956324) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 61030076801099) (lf 954868683447631936)) (node (node (lf 46731190542357) (lf 9150548930943806783542) (lf 46731190542357) (lf 46731190542357)) (lf 5436399685) (lf 2039929) (lf 7896017195049270280216)) (node (node (lf 2214846491) (lf 136347495776346) (lf 2214846491) (lf 2214846491)) (lf 12544308436063486623764) (lf 3391821) (lf 7084369465202851627036)) (node (node (lf 4228243495) (lf 7453151215494289850380) (lf 4228243495) (lf 4228243495)) (lf 12765696389844703002650) (lf 864774700667502616) (lf 14227767372))) (node (node (node (lf 352267) (lf 98964502691892) (lf 352267) (lf 352267)) (node (lf 35738356244511) (lf 8560145030894435418160) (lf 35738356244511) (lf 35738356244511)) (lf 16040902830) (lf 1008923973604081750)) (node (node (lf 6641530511650192507012) (lf 1117010363385823290) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7047159889) (lf 3318163) (lf 7896071238244798824472)) (node (node (lf 87046201075363972919787536) (lf 7852392480) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 14564384979) (lf 3490139) (lf 737324)) (node (node (lf 62125695672337) (lf 7969732107153134878732) (lf 62125695672337) (lf 62125695672337)) (lf 53332689952801) (lf 12214255627) (lf 14362214486))) (node (node (node (lf 1433745) (lf 963869282344288308) (lf 1433745) (lf 1433745)) (node (lf 4362592305) (lf 8781541996272953114686) (lf 4362592305) (lf 4362592305)) (lf 974931) (lf 136348771008632)) (node (node (lf 117659959279762) (lf 117656200593484) (lf 117659959279762) (lf 117659959279762)) (lf 5302214727) (lf 3195163) (lf 1008889885857890328)) (node (node (lf 98967120789636) (lf 7010555456314998652936) (lf 98967120789636) (lf 98967120789636)) (lf 48934106603545) (lf 3375473) (lf 12080513076)) (node (node (lf 1482805) (lf 7969687075554907602964) (lf 1482805) (lf 1482805)) (lf 15638225093) (lf 917515) (lf 136354877866086)))) (node (node (node (node (lf 873787397950750852) (lf 100064014286892) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 8120623157) (lf 972874282441244704) (lf 8120623157) (lf 8120623157)) (lf 135805726941351) (lf 954863185889493046)) (node (node (lf 96766755176584) (lf 864791191529979958) (lf 96766755176584) (lf 96766755176584)) (node (lf 14295801989) (lf 1071984262045827152) (lf 14295801989) (lf 14295801989)) (lf 8523800679) (lf 10201415704)) (node (node (lf 18143888236557) (lf 9150593984532266614870) (lf 18143888236557) (lf 18143888236557)) (lf 1728595) (lf 3309873) (lf 954848888547016732)) (node (node (lf 26941055131661) (lf 1044909887320621064) (lf 26941055131661) (lf 26941055131661)) (lf 136903762043033) (lf 3506557) (lf 16643981370))) (node (node (node (lf 319495) (lf 7084369478396991160372) (lf 319495) (lf 319495)) (node (lf 4094124085) (lf 8560262118987189125158) (lf 4094124085) (lf 4094124085)) (lf 13355992209000575352874) (lf 1008911878976176192)) (node (node (lf 99516071190675) (lf 100063075057718) (lf 99516071190675) (lf 99516071190675)) (lf 5973352519) (lf 16712122584) (lf 810731504266543128)) (node (node (lf 6375596059) (lf 1035951068054077536) (lf 6375596059) (lf 6375596059)) (lf 117112149942421) (lf 3342673) (lf 85769020981276)) (node (node (lf 11879702695) (lf 8559955859918876213260) (lf 11879702695) (lf 11879702695)) (lf 53332690034775) (lf 83569997447179) (lf 917580))) (node (node (node (lf 1400971) (lf 9150449850652492824628) (lf 1400971) (lf 1400971)) (node (lf 96111964126363120197550110) (lf 891809488611885104) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 131407076245678) (lf 123154631229530)) (node (node (lf 7822230220957683957892) (lf 136347898544186) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12101532535098593296452) (lf 3178761) (lf 83568924131352)) (node (node (lf 2886000675) (lf 5460866824533992112136) (lf 2886000675) (lf 2886000675)) (lf 14564384967) (lf 3408225) (lf 16643981356)) (node (node (lf 12886352046) (lf 7969849200743446724620) (lf 12886352046) (lf 12886352046)) (lf 1585320401054597152) (lf 12885426187) (lf 15435874394))) (node (node (node (lf 1695883) (lf 98964502954036) (lf 1695883) (lf 1695883)) (node (lf 12953567408) (lf 8560262132181328658494) (lf 12953567408) (lf 12953567408)) (lf 111830139851395718072385586) (lf 7895909108658213191704)) (node (node (lf 2214797321) (lf 8265105231896812109908) (lf 2214797321) (lf 2214797321)) (lf 7449731143) (lf 3473693) (lf 1116976278928293912)) (node (node (lf 88859811120685952352403462) (lf 7231979435594699227144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8120901719) (lf 3506545) (lf 105565330604086)) (node (node (lf 12148162708) (lf 882786895388737556) (lf 12148162708) (lf 12148162708)) (lf 1613989) (lf 1032199) (lf 1032298))))) (node (node (node (node (node (lf 548899) (lf 98959939239980) (lf 548899) (lf 548899)) (node (lf 4228309031) (lf 765696601867157530) (lf 4228309031) (lf 4228309031)) (lf 61029808136231) (lf 6040158219)) (node (node (lf 1187857) (lf 1116991672091082804) (lf 1187857) (lf 1187857)) (node (lf 13356277955) (lf 1044942872669454404) (lf 13356277955) (lf 13356277955)) (lf 1859763) (lf 10200907800)) (node (node (lf 119307280490633) (lf 1008922871877861460) (lf 119307280490633) (lf 119307280490633)) (lf 16040714439) (lf 3162407) (lf 10469605404)) (node (node (lf 126456052375714) (lf 8781505937789120135176) (lf 126456052375714) (lf 126456052375714)) (lf 8120901717) (lf 3424633) (lf 123157516910646))) (node (node (node (lf 10000343173) (lf 136347495383084) (lf 10000343173) (lf 10000343173)) (node (lf 8120705077) (lf 891820483057057824) (lf 8120705077) (lf 8120705077)) (lf 9076870067985174806694) (lf 100064887291958)) (node (node (lf 14161191059) (lf 100062672289846) (lf 14161191059) (lf 14161191059)) (lf 127008023044291) (lf 7986667575) (lf 954846689523761176)) (node (node (lf 10478020865789331144716) (lf 117656200806486) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 14295916739) (lf 3522875) (lf 810733700873879580)) (node (node (lf 3288719403) (lf 6051198665889813790732) (lf 3288719403) (lf 3288719403)) (lf 1117015867454570708) (lf 3441023) (lf 12885639232))) (node (node (node (lf 83572548509828) (lf 819754095744565300) (lf 83572548509828) (lf 83572548509828)) (node (lf 4362575901) (lf 1044928579018293290) (lf 4362575901) (lf 4362575901)) (lf 69826572574823) (lf 7516815371)) (node (node (lf 117108525703317) (lf 100064014712886) (lf 117108525703317) (lf 117108525703317)) (lf 7047012361) (lf 1007707) (lf 8264961083723387158552)) (node (node (lf 1826975) (lf 1117019159479009382) (lf 1826975) (lf 1826975)) (lf 117112082825364) (lf 3359063) (lf 9150539909450900865052)) (node (node (lf 16040452267) (lf 7231817308207136849932) (lf 16040452267) (lf 16040452267)) (lf 105785658228184424395685918) (lf 819740903416971292) (lf 126458065109076))) (node (node (node (lf 702640716170477700) (lf 954862083089530932) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105565935550638) (lf 882809985938522174) (lf 105565935550638) (lf 105565935550638)) (lf 1657386792662138960) (lf 123152416636939)) (node (node (lf 12282224787) (lf 9150548936441364922432) (lf 12282224787) (lf 12282224787)) (lf 1495239061920104460) (lf 3293453) (lf 954846689926742040)) (node (node (lf 11476983971) (lf 7010429355525432049672) (lf 11476983971) (lf 11476983971)) (lf 14967038151) (lf 3359083) (lf 12080218164)) (node (node (lf 3959857203) (lf 8781623033578455236620) (lf 3959857203) (lf 3959857203)) (lf 1843416) (lf 14362435670) (lf 126458870415456)))) (node (node (node (node (lf 1597573) (lf 1116991671687872556) (lf 1597573) (lf 1597573)) (node (lf 12282388647) (lf 909811792090497050) (lf 12282388647) (lf 12282388647)) (lf 131407277777063) (lf 864790093830291508)) (node (node (lf 3288473609) (lf 100063074795574) (lf 3288473609) (lf 3288473609)) (node (lf 13624729795) (lf 8560262136579375169606) (lf 13624729795) (lf 13624729795)) (lf 958549) (lf 105563317338136)) (node (node (lf 85231410240267290920763402) (lf 1117009263874359380) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 6510223437) (lf 3309863) (lf 10469851164)) (node (node (lf 90067113590792198824411146) (lf 7969876220142187741192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6510288921) (lf 3187075) (lf 136351656640566))) (node (node (node (lf 11074117765) (lf 1035933474257109036) (lf 11074117765) (lf 11074117765)) (node (lf 11511308769138041061400) (lf 1044953867785797664) (lf 11511308769138041061400) (lf 11511308769138041061400)) (lf 8121098345) (lf 136348770959418)) (node (node (lf 12013756563) (lf 9150539923744552026166) (lf 12013756563) (lf 12013756563)) (lf 126458200121538) (lf 16577781975) (lf 1116976278525018136)) (node (node (lf 10537353356) (lf 1117015860944044122) (lf 10537353356) (lf 10537353356)) (lf 963886882651390098) (lf 3227975) (lf 810733702350274588)) (node (node (lf 3154468903) (lf 7010429357724455305228) (lf 3154468903) (lf 3154468903)) (lf 1117015867454554264) (lf 10200743947) (lf 12885819456))) (node (node (node (lf 1138699) (lf 98963160514612) (lf 1138699) (lf 1138699)) (node (lf 1564735) (lf 7231979457584931782704) (lf 1564735) (lf 1564735)) (lf 110621361578709332567638062) (lf 116555346771979)) (node (node (lf 117108525670533) (lf 1116998268757737530) (lf 117108525670533) (lf 117108525670533)) (lf 7047159877) (lf 14093884496544902529118) (lf 9150404799263056248856)) (node (node (lf 53330676293661) (lf 8456634474) (lf 53330676293661) (lf 53330676293661)) (lf 12618104422856315822162) (lf 3359067) (lf 475180)) (node (node (lf 1450033) (lf 882782497342226444) (lf 1450033) (lf 1450033)) (lf 123160269340830) (lf 360459) (lf 14362034262))) (node (node (node (lf 81605370723245044590002182) (lf 954862084565925940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015575691422) (lf 891817185193279550) (lf 105015575691422) (lf 105015575691422)) (lf 958547) (lf 136348770959466)) (node (node (lf 117658348617874) (lf 1116998268758130752) (lf 117658348617874) (lf 117658348617874)) (lf 5436465223) (lf 3260687) (lf 8265105198911463276568)) (node (node (lf 1351717) (lf 891787497707929608) (lf 1351717) (lf 1351717)) (lf 53332287348821) (lf 3260783) (lf 123157382692916)) (node (node (lf 12148170899) (lf 7010456383720266088468) (lf 12148170899) (lf 12148170899)) (lf 1859747) (lf 15436177510) (lf 15033417824)))) (node (node (node (node (lf 1335443) (lf 1008906378532012076) (lf 1335443) (lf 1335443)) (node (lf 1107989974220161190) (lf 8191327230915257237530) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 131407143526567) (lf 1116991672963498036)) (node (node (lf 9731940489) (lf 7896071254737473241142) (lf 9731940489) (lf 9731940489)) (node (lf 1613893) (lf 999917870841004112) (lf 1613893) (lf 1613893)) (lf 8121147495) (lf 10201284632)) (node (node (lf 86871821664394) (lf 1117010363385856086) (lf 86871821664394) (lf 86871821664394)) (lf 6510223377) (lf 3178801) (lf 819740897712635932)) (node (node (lf 11678343306) (lf 7969885227341442498568) (lf 11678343306) (lf 11678343306)) (lf 119311441764505) (lf 3416479) (lf 737338))) (node (node (node (lf 13221798021) (lf 117653784674348) (lf 13221798021) (lf 13221798021)) (node (lf 94905178124558541550665754) (lf 7969849213937586257956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 61030076604459) (lf 105562445135936)) (node (node (lf 46732801155093) (lf 963870384271835190) (lf 46732801155093) (lf 46732801155093)) (lf 5973270597) (lf 8121147497) (lf 8486313005409049673752)) (node (node (lf 4228128799) (lf 8456585306) (lf 4228128799) (lf 4228128799)) (lf 12544308436063486509076) (lf 3440973) (lf 8264961085922410414108)) (node (node (lf 7449468967) (lf 666609716033650700) (lf 7449468967) (lf 7449468967)) (lf 12765696389844702937114) (lf 1008889885857349639) (lf 737356))) (node (node (node (lf 614411) (lf 7822284277342989189172) (lf 614411) (lf 614411)) (node (lf 69823350956091) (lf 7305793455477668479024) (lf 69823350956091) (lf 69823350956091)) (lf 131407076245678) (lf 1035945571368353878)) (node (node (lf 7822122132367603810436) (lf 1117015860944044090) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 5973352457) (lf 3350935) (lf 9150449835259330035736)) (node (node (lf 1335331) (lf 127551201411104) (lf 1335331) (lf 1335331)) (lf 122610110881991) (lf 3277151) (lf 15033172012)) (node (node (lf 11215908654132681342992) (lf 7453250294686092181516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 53332287299617) (lf 12214951990) (lf 136353804124246))) (node (node (node (lf 1695889) (lf 9150548929844295155764) (lf 1695889) (lf 1695889)) (node (lf 4362592289) (lf 972881979022901310) (lf 4362592289) (lf 4362592289)) (lf 974899) (lf 85772107743256)) (node (node (lf 1253401) (lf 1117015860944044108) (lf 1253401) (lf 1253401)) (lf 6375989323) (lf 3277083) (lf 83569997987864)) (node (node (lf 10846928735012479320070) (lf 7231916385199915925512) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 6510288983) (lf 3408241) (lf 136351522422836)) (node (node (lf 93091568025196665124454420) (lf 8781343814799604269076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15235326117) (lf 1138800) (lf 15436071014)))) (node (node (node (node (lf 872488965) (lf 105557411708972) (lf 872488965) (lf 872488965)) (node (lf 4362526745) (lf 882809985133166624) (lf 4362526745) (lf 4362526745)) (lf 131407143297191) (lf 100064886997046)) (node (node (lf 1204243) (lf 9150449851752004452406) (lf 1204243) (lf 1204243)) (node (lf 116561454579844) (lf 8781695132953935151192) (lf 116561454579844) (lf 116561454579844)) (lf 8523800663) (lf 10201464856)) (node (node (lf 15944730714125) (lf 1008923972731666518) (lf 15944730714125) (lf 15944730714125)) (lf 5839167571) (lf 3424565) (lf 1008892084880769052)) (node (node (lf 24741897609229) (lf 8560262102494514708488) (lf 24741897609229) (lf 24741897609229)) (lf 136904298930389) (lf 3539325) (lf 1032250))) (node (node (node (lf 581639) (lf 819754093328646196) (lf 581639) (lf 581639)) (node (lf 4094124077) (lf 7969786166841337839658) (lf 4094124077) (lf 4094124077)) (lf 13355992207350703931434) (lf 105562445267008)) (node (node (lf 99516339626131) (lf 100064014581814) (lf 99516339626131) (lf 99516339626131)) (lf 7047094343) (lf 136905708339416) (lf 819738700165857304)) (node (node (lf 6375858207) (lf 123153758896224) (lf 6375858207) (lf 6375858207)) (lf 119311307415701) (lf 3375445) (lf 85769423634460)) (node (node (lf 12819243183) (lf 8781316788803793485836) (lf 12819243183) (lf 12819243183)) (lf 69825498701915) (lf 1116976279800709144) (lf 16643981388))) (node (node (node (lf 1663115) (lf 864790092957876276) (lf 1663115) (lf 1663115)) (node (lf 96114251522628260181950494) (lf 7969885249331675054128) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 62129856913489) (lf 7114276875)) (node (node (lf 7822230220957885309060) (lf 7896161332227578953792) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 58829979623499) (lf 3227913) (lf 1035911484024651800)) (node (node (lf 11208532131) (lf 5682227753418909384712) (lf 11208532131) (lf 11208532131)) (lf 16577667287) (lf 3440993) (lf 1032236)) (node (node (lf 11879694480) (lf 8560145011103226118156) (lf 11879694480) (lf 11879694480)) (lf 15101313240) (lf 12886040640) (lf 868442))) (node (node (node (lf 1433759) (lf 9150593965840568942644) (lf 1433759) (lf 1433759)) (node (lf 12953567408) (lf 891820483728162884) (lf 12953567408) (lf 12953567408)) (lf 2023651) (lf 702645110793535512)) (node (node (lf 5972959257) (lf 963886875604074580) (lf 5972959257) (lf 5972959257)) (lf 7449862223) (lf 3490077) (lf 10469343260)) (node (node (lf 127005875298467) (lf 7305766411889671651336) (lf 127005875298467) (lf 127005875298467)) (lf 5973401625) (lf 3359091) (lf 12214435894)) (node (node (lf 99517749035156) (lf 891794094777696276) (lf 99517749035156) (lf 99517749035156)) (lf 127558517031076) (lf 1032203) (lf 16643981424))))))
set_option maxRecDepth 524288 in
private def p16034 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeda5c1c54306692e060e2826a96e70fbc5b94b7f8ace164a5bec1d303452c9e59384b88473079c11c4b7b80ae014418982e6828707140a14a5f80ae0be42744175801605d212fc23304bd296e52d8a5f05a2295a52dc2bb058a296a08ac14102292de603b807508b12dde057811296eb026c57e4b7387da007220dc09b0099105620a841b09150a4e149829109152dc6146829e96df0c941a04b6d860e0ab25b5c1eb03f52da60a380ec82ef06bc0ae8055007a13b4285817696cf07040ef4b07840e2c1a5b2c0d701be02940fd4b63814203d25b0c40105592d7e005804496af2d5c11a4b5d850e0aaa5adc213041a122a57dcafb160d2d661b382aa96af14942c94b1f850e0a7a58ec1cd08b505de0bb820304c92c2605080ec95f71434291822c95870734136428d851a0a2c2454ac19636133a2d1c59d0b3f15841ec4597805201122cac0ef0966085a2c7c03d161105ee01e817a8b13130c58f418f80aa063a28ec1ab0a39160601f85808af7130c58e457388522b0a2b8c4c315f5158e16b8ac0808300ec020443d898a10f221fc4c5087d10ee262843a8873131421c43b7898e0eda1d9c4c70765043e029810e82ef00f40bb419180aa0642088c053022101960288064854700fc151417d807a05f20bcc03d02f107de24881f6866f123c19b4335891e0cd20c9c0550325133e26184ce846b132411a43b9898e0ee21dac4c7076908e62648238846f132411b4333891e0cca268c4c309a1152e2c4854a8a6b165c2ca452d8b2e14d2274c58f09d1149e29685268a0314b428045618ac615822aac5630aa915362b1854c8a8b158c2a2453b8ac614ea27fc56309fd15ae2bd856a8a7315ec29c45678b46159a2b2c5a30ac915662ac85728aaf15c42ab45238ae2148a282c5710a09132e2cf84ca8b3b167426545958b2a132a2cdc59b09950976119813b03620972583c03d160d2cbe2638b2e89a7130c2694af589562bd2563c05d158d01b602c806c80d30164034419580ba06520cbc05d032d019e02c806680d70164035411380b6044a55fc28f157d14562bd851496ab0064156452b8ab214aa283c1bf0a0d20de1e08836808f009c0234b5380522ada5a8cb4b03092d3e00782ac969b104c0c24b45807a2d12277c42b15a101be277806e969700340244b49850e0d74155417b82f601ba583c1af160d2d1e02e81bb01092d16103817c9687026404242e180be0b825a0c7f30ff211244004b3f837a021221ac43508f913a6274806e967b01bc274858f0a2e09ec0ec4b09961205e259dc2570ef52ce601d80210081147613c81d882f714740bd45298ae214a2587c06f161e0552289c5590a2505860b08198966f051c1ac80ee95a70174569419980ba066259ac0331667057c0ba4b3180e6076a0c7c233031d2cbe19183bd07692cb602a818e965709a405181308b2310c425d44e78a261564273453d80b202642c844d789ae14f2569c16715a52ca60de8182964f132c2c285970b292c961278280962f01cc58b44db89b61512591c1bd16012c862d285518b2e15422c3c5890b0d13c6278806e8a83165c2a04af1818a07f2269c49f0782134a0a1c14304dd045e0a081168b27164c26545a18b4616845784af7839e0a12279c0270095025e04b84f2955f00a40254025804a2bda2c0c15d080e05f2285c5810a15137e2c084de8a4b168c292457f810209ba23ec47d09962abc2bf4b1f9636134a58ec48d15e22c6e2658aaf0b4116662cc84ca8b2300bc03345118b22144228ec51d0a1513ce02c802500cd135e03784d709e513b6276806e8a5f16042974b198052012258bc027008914762c084ec89ab135428e4b15886e1f7a581c04100de2c0c26e44f78ae213da283c14504dd075e13d81d689eb163c28344eb80de13d42c884ea96270244588c15300de2c3e5818502808f0404023411580b60452586c26704de06fc1424b0b828609a2287c4d50a1d15a62d285970ad12c26287806f09aa13c208bc05b022d2c1e0ae8176822f02a408b4b0580de145c581c58f09d12c060af818295ff057c0c2457988d2136626c857895fb00ac0244afb892a1344554caa909712be6007801b02e92bde04b804884d3016c08b426784d201fc1334af5872a12f22c6c16902d6122a26dc4db0b192bce0a683da95e3125456e4aef818a2baa576c4a305420d32575c1eb03f92ba60f8801c95cf12b425e416382c60072572c4ab073a12f2571c5410b2e1572570c0c702592b7e1928397018e0d0a56ec4c309a52b6e06581fc8a8716242a14ad9895212ea2a7c5a30a9d2b5e1a68ad58a7e151e2d185468a3f162428f4ad383860652568c4c3099e119c2d085a30ae92b3e1ec85870b12157a566c48f06e20c7c1994acb8016006414f4ac980ba0584563c1c503292b1602f8301051e0b82561cac313360afc4cb4ac395822674161899495830b5415e89988817102c208848a82cb01f400e416382c605942454abf86020aaa55ec0a7065d2aee25484be9573028406b4ab78136012255ac1c108b50f3e14382ac879b0f3c04083cc956705cc0b8801c95630ecc265854f155f168c2c94aad899614542bd859a9557131c16f83b89553160c553c5a30b410ca6193832900392a9626481e904a208ec11a4aa38f0e0de43c14aa184421e3225cc48d097123de188831511ed) (ReplayFast.packedGroup 6 0x18440298057034610f41dd82e7076e197a141c24f050514ce18983d885cf068c30285530a722dec33382e707cd10f630881a30c0a10f43338b7b0a6614e42a784910a76092429b453b80a6015c3058b850c0d14de2cd84c30ce110f630883e105cf068c302843d0c9e0db402b805106220a6417385370a860cdc56680b70cb20e6c2de443d83460e7c1d0866d045216f20d1c6050346015c02880550c162e242b6853b06220b9a0d1c4c50922015c02a8249087a015c0288055155a068c231859b0a720b9a302c49100ae015432286470c0a13141248b7f17121922308c61100ae014430a831105ce14cc2b386130c2a015c02a8b890c3106260de8188830f057c0c34a1180522cca4e9c0f316c604220bec15d02f925c64b889d314212f5e2518499093e252a514c2c112dd25a625883eb084115ce4b485728ac725a44ce8563133d25a6514896887e70fcc00e4aa9892a2aa426746fd8da21af410e86fc97ab10345b64bb7836a081c0bd445581fa0234020445388a6020c22a44e5880e1392541c3210665283e0ac8a0e93972edc1ee49718242046c4e5496d92da0eb24b7c96f059a0b4c546496f94fe0b64541496d864a0d1a4b2c96d12e20ad44b744d7857e259218dc4d706350b0e16182cf13112a3e5478a8105b62a0a547c2d105a62a3a5e9c2bb058e0b145444a29858a0b041638a98944f05742c74a0d93320adc4c849d1856e25e24e4ca27058228a24b4c96905ae0b64547496995160b6c5464965857226324b1c01f160525864b08a0d023e27424b0c121023627224afc95f12ca257408e896292bf257c4b0811f12d1257e090811b12bd2b8e571833697a30c7c5764bcf816e0cda5e4c31f06652d5e56e859f8b3e16aa595c4ad09752c6e1f5842496230c7c57683d90a8e156a509c00d0305283e0d4858e89f31214244816c89cf0564272c1b702f1063e015804a82a70594156410f88262bfa032c13704ee2c42002c50302a5000e2c68182800308cc0ce8003021e000400284e6800713e427b851309ca063c0018064941309d40ec411187620442273c1a709cd281e052800d03da03520bec1af02f927e6112877693df2cac09749ed8ad6154a2b4c18500260212239c325087312cc24543b3877e0ecc23d8475087215a426743b3877e11cc1d949eb892a12e24e6c24d00c627062cd853905d10ece1df83b28ccb09fc0e784688ca70e8c25e463180b2016c09545c5898618c2252c0b50b8911f625283e908f9190e247863d83d2096c05c46358622119a313c6270cba0f143354627877a0f04332462183be0a1230fcbb707b518761cc8b928c372a9c26845e987262e3212ac18d00ba09542f4811d023e27e22f4c25500b201744d5811b1399171e19083348b8b0c7c1ba8334809f013c008807901da03d457285fa8b5b166c26c846684cb15e42cd425580b2017402d89c3140e04844f6425387d6122a091cb1b09a102e6264823f16ad013e5e585db002201e407680f500f6016402d81230736040c2f4855504ca013c05c8bcf021a18d205cc05b0b8e186c310810d029e2822027c5550bd2004403c80ed0246041408180f5072e0e6c1ac8bcb0bb603dc02f8059009e016c5e485c50b8e16b430e861b021a053c129825513d627045078a1312d202e417b8089160517162ed85550442187a2aac07900f609bc14041238bd201e400880f502462e345e585db00f6016c2aa82650b8a171c30e861b021a189c12b8387142917162e282510c3f096c32145c5979e043402c805b0c69155603c801101ea048c5c68bcb0bb603b403d826f0c3e1714086863d0aa917162e281088c7b016402d810d070e194c12d863593de282230fc5c70c3a04341c3855580b2016c2aa89f48b8b08742e282010c1b2d4c1424555942204844e5412380f201ec137801100f203b4140812301961832091c61f016212345e585db099218d42e3861d0c36090408683210b3a13fc2aa8123076a053c1dd83e10c4118d65e7848d09920904110863506422f4431e8b8297a30f8432183bb04b615ea30fc61f044218da5e7c2210b912f3650a8a23023a277231ec635070a18f25e5c05900b604ba306cbcb0c36089c3064bcb844208743074bc98c7a094431044db89b60cd25c1cb830b312f1e5ca833293df27bc09089c493a7047c4e94bc5837a2bfa5e1c03100d12f0626184490a6a16945de4b57831a2d5a5dfc055034e13c21e9c05705ee13a21e3c3d3078d2ef624e84d097770c1c15845a180322ec419480d685cb16842c142e385ca0b8c4d84bb988d2162e26c858a96432c841da44e7833a139a596c03301b5139e03284e716592ede2b0859c976b01740e28084815f02bc1344bb3806e00725d8c3f1175f12c42454b51810601dc5a84bad88c607625d5c141015203d25d4c357174f0c141584b9986022e62239c5550b56154c2b58445087211cc26741e1813201a20eec1e100ea077242ac1bf04dd20a642a824910512e961d284c097470c7c1b78334973b0c7c5ce4ba187b62e7e2b085aa973b0dbc26983350a86169a089c48303f9037e051811281b3037c00580d8973711142684b99851e0ab25cbc59b09b211aa5cac5450b392e4e25584bc887b164c2b3843c97230c941a24b8f8b3615ac21f4b8d864a0d0a5c5c1eb03fd2e26222843c970f15741ec4b85877e)) (q (ReplayFast.packedGroup 6 0x27564ea819d1465311612b823683b701c403d81da966301fc5984c27984e0a7a0bac01702e90a26144801c91bf237c1c68c449887310c3bc4c45870e1f12408c23f047a2042621c2290d4531061a38c2d891207f25fec217028a03ba21cc439185a2ff2590c073164118662488618987f07240c24c3d92021d9261dc8dd04a2232a21cc1eb087130e61c3878094bb08ac3514a5984421e424bdc97b14b20aec52e42b98572265a617cab3185630ba61bc4b117cf3094245491797ce245a61ac28718552fb63c8879f04a21eca59dcbed16761df2377c38d0ddd2f7e5ef87a493ef27dc3b44c3394a628dc0cd8a40986302b42454c2f817e07f2616c4b3065930ae0f681ef003930960f88c2495d303a4574847286bf0d7c1aa848a98530e9c613c2870ac530960f9801c97db096412d879297bf089c3b54917919e096c44f4911861e0f72485c3c1122d237e5f68bdf071e242a1c5c8df0edd0e061c0838a921b24441c3890c9847031410048c18912085a457c8c1115d244648883831289287613a82771439308635182250ef1307e1e083bf0f9d307601a829f01b607ac146451d8f6214743504c1b8a3a1a2260bc7b10f1e087c3504c0b84562fae110868a97cf096412b88908aa7200c2a98778814f2eb43b08765043e1a22052c0a5014e122a5f2c49518152f8e113842f0f5d272e3e583710fad19263bc86490f65028e051812e920308a45f148df93961ea236bc49712411b563698be70eed1b4e5f28bea87171b5c471438187020dcc1c0838b0da90e0646f83810da5239e4808389182d1b5e47383750dad1b961c383910dc923fe1c3837d11fd30662578422920324041bf86ea982f0dc43794c1584361a825b4cb6906d5304e24a8499124d304624184bc981f0a1c1574c0d863e1f3a5dcc445177227aa204c44308110ed61da85929817127c25088b495ef2bdc2344b2180ee0f421f9c3a509790fc6257848b07e20fca476c2b90699221e3d382210f09217e3bc821d0f2115b62b6821d044e2282419c83310bd21fe44388f30432232a30dc8ed10fd15d630d857495bb0e5425f4859893e0c8c1e28b2115b920b64168858916722cc10d86ec9813042c0964ba197422b725edc3bd069920de41b824917b5301e1df83c1122920de1df8836980b031c1d18342975b2eb411282190d15300e10c87a89803072c0014bff894e0d3a5fec32b156515f62be83d890db162c235486184ee1622333c86110ce21b416f8666876b153c1da4bfb8976130425583a88afb15842be4bf983a611a22b2c5650ae91ee618887b897ef0c445cb4bf585322b325f9c4c50a692fc61f583fe95570c845554bef801a006c14f4baf88ea14025bdc3eb175d21762628b7a8c23184442e8245101d2fb61c48bde97d71d841108764921b0e3448648c1870623025f4c21d0f0d2f9e3c782190f612f96113821d0ef92f8e113868e97bf1bec1c186ea91fb23f41c1838d17bd2f86217869e91fb23f41c38be097572eac09648fd91fa0df44854be186e224725efc37712012f760638b2f87460d0c24086528c272cbc1de861288770fa4221843a8d6b0e3c1bb86b497b70f041df887497b30c3c233485f90be09144084bd38eca09143a54bc78132077a5dec42f0ee91bbe1c8837d0ddd2eb6347821b0ef924d626384c512692e560dd8194905b090c4164b8f84521b2a5bfc21d16fd0ece16f83b28dfb08a437e4833848609244194abb88622aea141c1cf05052e26063813082a70fbc1f58152913323b410e822711312e1e0bf8b85884a108c18382aa918708744614b7f84521b1a5bdc4c3098e24da599c38d085e182a579c3c115e52c9e24a849b118d27b61df8588905f0924417482d849220b2476c9ed11d9019e016809900cd216e1e283bf1239202e42d824510152166404824510b115b62b6885e959f12345934aad87420f9a548c4af09152a3e56789ea94130c8418f891694070a6428046bd816a1af2267c3c1099d15ce2b0854d0a8a127c18f83c10ae527e61ce84ab097d14062478bc68253132c0318501025127de11387a293db086446049cb844e1fb248cc9f7140604744df4337972a0cda427c30f1395187e1e0861e909b08743c5473d8d7a088c425426d810209b2396c01905c1184e2a88b868c23090c11e88ce8aa7089c3d9446d89420964268443f8e5a21621dcc6110aa50b9e173846d08de10fc4f683b885cf164c309854f05cd199e433866710d91cbe21784b88e5b088442246678cce21ca32fc43107d6197a392c14f02511c8e18a89ca8cb30f1432c467188622b62336c49d088e133a333c86f076621a232fc4a9084119661508a908c9f1ebc10c878c8c9308643c84647817602dc342457386660d3415a83d8865b0cb424545638ae6158a322c3c5123108e611e823888130a842044619891a123c4384615888e2ef2309c4c5171d184611e824b0e79182e26185350b0a27aa303c72f048221422c0c581109a0904392460584521a2a2e2c23d0496090c39d45bd892a126c4254581848e08ec391456d8442212a2a9c84f04821cb2000c1ab000114ee0d58a088a7302545d643c785e20f1a0ebc09103ad097e0d8825e89af0b1c26b453797a62a3a1d9c4450765044609e81108a3b08ac4fc447b8122147221ec1b30b010ede26485c485cf11ec1dc41a38bea) (ReplayFast.packedGroup 6 0x26b44eb895d13ea06121b0c41708390d661e889ba835f26a40d789ab034a05ae00b819482d30c0c170401b86b205a40b583531372006c00682ad00ee0b5c634435980360aba116c03d06c104ce16089b281cf0c1c02081c113ae002455b409181ce04cc4de800f156e26b414789b500ae0a1c4d889b705da02440d8c2c91371024602589a501222ea41ac840d082626fc4d48463007a2cf2099c0e7050e26c416589b681d701040d281ad13ae26b2073c30516b101060208147137501060d8895d136e024c07389b3008226a4099808100e60bc411680f70b2e01144d3800f055a10040758a0f120108b64db89a507aa0bc40498041135200f40998145028226bc4d181b500a601bc282827702a906c64db80e71366020416b82cd13722d244d840eb80a605044d1409381262692073c9b718da0236160895c808301044ae874501c201cc0264041934a03f407389a5011a00ec0a389bb028a26bc099804109c2137c282852301d631444d581b105e226da075c9a5028e26ec0a289af0266080c07580e10d2a09dc118822d02aa07d41e08c4281cf01fc03c80210046269c4d8815f030a060c258820f01ce24623a2c07300fe1d12636c07315fa26c415a89b698d70b644db4c698092257262cc30705652ece0a280f496970ad44d94b3795a626aa0dcc9bf08c6020c15381b88b1f0bf417c858f13652b1609b8a27842226ba4fac41f13e9056e0ad81af02f1284e04d81b7836e25724fac9b3081e0b1c4de49d7813602124e6c9c1136d06c602a81b109d9270e5ae89c1859a26c24b8c9b701ca0bbc17689b3157e26d248cc28d17650d660998135134604141ac80a901dd245e4dc8105166d0d8610889a88057015c15f89bd056a26c45ba89ad0096269404982ef007e04e4274802a809706940d381a9035a26ac4d48c59137d00ae4d283d502720ad44d88b75135a00ac0498503009603dc13d81548337057c4d38b4b02cf003400d816b02d2245c03b809b135a059c4d5819b137226dc4d283d700360aac1b083e50ead245e1a982ab00ee0122480c41b13591d1650980488e670154513472b936e0b044ae8029057a012c35ec1051371065e0488139032d19de04889a48b1f2b144da4197880a163c02a89ab038a065a2c7c1a90b1e055c0ae8ac7135519564dd8139134915be4d18519826a2692228c1d904f62692079c1450a3203cc1ac84508a3306dc4ae810508a326e40ebc2bd136d06de16089b6832305740c884e5136506460ae81b71632269c0cd817908022e644da84370322144428c81d7134906e60dc82f305560ab41a5836706ba10044dd89b9099a04fc22883c70aae15ba2c6c24513810d961b2898f05822a121b2c2b50576266a1adc1fb15d600cc06b435386b60d4c245436186c20d942c6464d922e2402307c243049208f440f419f833e183c045871a8c9702ec33b40b78d021d1405b872a8c8f191c35e87328c7f096c5ab463789222732319c2c1056a2642316c2270ba518a61928a908c07034431845d188b225a202fc05f0c0517262e48373070a19522e4c64b06f219321eec31307b90cd618f83730669170e05d891884ab016402d812b0b86174412a85f080bf172431f86370c6618a40c6805f00b2017402d806313ae270c16f810d0c59183e4b889f48b6b12d428e45b38b6616d4114860e93e727cc21785f69877120c243842085d3018c174496f88520b1c4b749f38bf630ec21484bb095601e400880f492c325844f94c678be217440c685da8e8f093429a4731804a042229cc747016e1cc204ac0950a7131962138c630416122a631c1c90005318610b8145186211cc077406d805a01b256bc1ed03f510262158408941717a41c98035068128065e4831f15ad273e1848c5e938f111c24e8ad09183120446042e7898a0b9a25fc48f0a6904861cf84be8237048408f811b139d04864e38121141527ce4f989b293eb26e44fa811d140127ce4ff811d13e5317e0e6845898bb029406a4c5b82920f4262cc167081e061211bc1e9046d315e0a380f298ab0a6c00e4b05842209f229cc1ad160a14e2629c09b050931460b381c303052c5e0508b1701d92d7e07980f100e62d7a627c301051e0aca626c1eb006607f2625c2ff05e60f62624c0a101e1311e0a280f2987b30ac00e80bd03f930ee2148b2a985f03445754665849e15dc3324c1b8986048a5ebc32906812bde22284950502093c5cd85a909b22bda0d0c03703412ec620983ce8a6315042984a1d85762a1a26dc4db097114e60d6853884bf04ec12f45c5895628722c0c5c50b0128fe25683f28b43006c2d0447d898a11f251ac0351596035a50ec399097d24fe01a829e926f07bc0fe4907870e0e3448342e585ca27aa492c69304521da244cc07f0102116215cc537131e0ae44cf4641924a24fc1de89368b7f16fc32082250c2d16ce11582270b65022e50e8a5304f6288a000c08b000110fe44c843e8b770e341c885ba883b107424543e187760f82457cc39115d24be258832917cd036e01a80da9217216c485892e920330ec47946d797ae1b5a28ec9010a3928ce1e085a2920330f44808c1a93b705cc617439b87360f9a144c131025e02fc14449d983d62ec24eac38d0edd0cb6257832c8513016c00e41a180be0a220cfc1a1147e276c0cf8a34834327540cd81a113b1))) (q (q (ReplayFast.packedGroup 6 0xb344ae4091810a0054156406f936e1004037808d93660114046406f837a01144ae8087136d012e0378045936e026c0258045137a02444df89b7060e03ac156404b808a26f404889bf01ce26b44db89f3000e100420f89a90352012c28d850b02f2055c0ac89a700520074075c287059626c2025c091137e039c4d68045137a107c4d481a9136e11940254091808a26f40488401080a100c4d489b301e6269c57f807501d503ce02289bd0122100c4d9840513521004079807502ce0612079c045137a02442008403136610144d480eb80922d445a74091936e024404dc0f3136502460488045137a26dc22f809b135a1fcc03b804516a62bf45f8409b81220c044da8057134a0c144dd8139136e0f5402289bd08be024c1758077035a17cc18d8afd05c5024602289bd13e6010404889a901d626b404d8b3e81d702444d4819b134a03ac4d7813704f226dc1798045137a11844db85f50be60252075c045137a11844d281c9030626dc562822d05e617d413d8094812301144de89f301d6269404889bb027204144d78111135a19dc23080ff08f5044604889bb134a04e417f8045137a27cc075804101362d1c4d581b30e65041617f8045137a27cc4d28041032e26b40df89d681ff00f402289bd13e6001c28d85170a16297c0bc84e7136a055c4d3828f00520072056c35d01dd012e33b8450808b26dc4d280070082012c09a80448097012c4d68b75136202b407f835d036103fe02589ad16ea2d2c4d840ad800e01040778105137202b40eb89b2815b04144dc89a5012226ec09c89b7009626b45ba82c91361012e056804b039e26940498007008203cc4d9827b01fe03dc082809102aa26ec1f2850305e2044455f80f5136a0f4c116827d0c7104464d2827b01ee0554281804b039e03941b48363022213a401e86391352318c13e411180aa014c31d89ab1346050c13e40ff934a024c003804101de0d741b389b913760f9407f82f10b7216dc58740f3856a26c415e89b9020a063a056c9a5000e0f541eb8917137502a609f8a26810f021c04fc2d91379021e00d8b4c80572ea4015406f98d62572022c269134500fe4db82f1137500ae16b89b8800f00ac04f80190152268c0298007008a00fc4df81c1039a071c0e589ad135e26ac4d48677046600f40378087136606944dd8169136a044417b84ea810f001c01f89bf039626a40e689af038e26ac5838007007e26fc0e589a9007a02a44d181c1135a19dc022808300a600ac00c850b04ba13b2037c007007e26fc0e589a9038e26ac0e089ad0cee07344d780830152268c05680ab0802105412f89b2807f001c01f89ad037e06ec0de89af135626a40378509010e1004103817c810f01bc2848007007e26b40de89a9037e26bc0dd89ab010e26cc103843c810f001c0418b5480df02a44d18007007e26b40df89af037626ac11981bd13520574041802b003214440c9843704a500fe05489a3000e00fc4d481c9135e070c4d58233039e09d413e8792807f011400380830152268c029802b003200fc4dd82ff00de26cc5b086770e6626ac0e28bb7135d01be33b8407141e1cac4d3403f8b1e00f433b8045000e02a44d18053015a02ac015801909e2143c01f89af008a02a44d18053000e020c00c8b59042900fe0418075038a26ac0ae819109ca257401f89b2808b02a42b7403f98d60d9c4de840b0565001e00389b5008a1cb2003c041000e26bc01f80e904dd00fe07989b3027a26fc17c8011008201140428087000e26bc01f89a90152268c015801905661004037835881e704f44df803f1352101c079413d808a001c4d780ad0156006458e8401082a26cc12980f3802201040228085010e001c4d7803f135202a44d1802b05ea01bc4dd851900a605ec10180f280df014c09e817b040609ba022c16b135602a44d1804513660c141808307137626d44df83b1162901164db800b00ee0b0415e895d0d7a0112003c0a91346027c00b800700de13dc0ca83090606069c4dd4195800e06cc05489a3007e26a405680ab002e06bc20084151366065412fc13b00560064399825d85ea094e17089b4835f117400341a7936a04441198194834b0d9c62c406f800e06cc05489a3027600fc4d4803d00a602b4055802b003201bc0d289bb136e0bbc17689b3136a0d9c20a8c4e834b0bec4d9841516d9001e0d98006832b06544d54007937e02a44d1813b007e26a401e80530056069c0d784f100de13b428785570a5e06941a582531366101c15180071689094e1a580a9134604ec1b3835d137626e426683c7136d069605489a300a600ac09d803f135200f40d784f10a1e00640d28407055e26ca0d2c03f1352005c0ca89ab02fa080c0d242159366101c5db41af85fe0bf417c89bb136626d41b38c4e834f26fc20081a70962069605489a3007e26a40158017032a26ac10381a4834f02b40558252834b04ec01e8053046605f4446850d0a1614a4276844b04bd00fe05489a300a602b4055802b034e080c10889af027606bc4d9803f034a0d844df8ad305fa26ac0d984f10a56097413b89a48367024c4db41af834e02ac05682150916005c20c8184834f005c0c141a5802e0612015c1af005626fc0d98b36805706941838309060626dc4d989bb136a0b04015895c834b06bc0d28011002e01040ca89ab034e) (ReplayFast.packedGroup 6 0x112c20b807715fa1092225c3eb053a24ba212c93f0849061620e84b70309105e2148bf1096203941c5828707df25a458d818108b10e2e1f584b1170a0aac0c085d080530e340144185896a154c4fb838b082e2f7a01fc3ef030a00fa21fc14f122110f619c848a8877303c2b1443995660fb40ac440983d61022212c4b5074e04220bbc17102ed0bde27c82f68843090c4054413849602ec0d2413d827a104c120824d103d107620e8249047a1d3a20fc263050110763b1823f0e9510660a7870a882f130c1e0848d0b2616742a38545063e23b45e441cd801e073220ac1eb01de02840fe440781a6101a209c2470279083e258820f0832122a205c163068d1026074835a880f030c00e4091863e02421f8c261030209f40abc4b1037e07040ab41c983922ff2195c32b07e110162228bd888070e4c5b743e9850a0a0442a814907c50f5e063812d822e04b21e9c0cb17150f3e0658aea878f034461642a3890a1224151406b813201aa1dac0c502590ec60f5811086d30e941f34367898e2ac21b2c72f085e162c31a4361814203ba1acc3e908110d36238847909b50cde15d8a2a863703441a4430981a23102183c44308cd04ee09d899d143a2a32180c0cb06020a045758adb072e02aa181c487090612242128c0118750c060658aeb009e032c1008adb09120d1401b81ef0602315209dca2902762662180c1ed15b50bfe0e385528203133453b402992820e1c484401b8052057c00d8a11155e0404575414196420f9206fc14101bd0bf6086885885f701e413542f984421d3211cc49904710bde194834685eb1e0c3d282210fad0bc622187fc85df1c0c38982210e090a5614a89d885db1ffc3ae81d30f610bae19e8abc85c712b4329401b8036012216ec14505022cc2076c14501d904ae585812a811305ec04442bd86e22b3429882dc855f156c1ec42a38222109a147c31308d5047e22285ac8003047c00040b3851e14e405a80b310e10a3e375868301761aea13cc48f0922215a137c48f09221da2132c7af0d3e08943ba42278f42089c3b3425f8c0e08f4125873e84bb0e3442240ab81562eca129c323078a0d3211cc49b092a22da11bcbe5094e232a11ac90b127508b61b88572842b127c267413b857e18ca000c13b000107ce0808b16837712d40dd41d7864a282a0e6c0150b41072e5658c1c839307cc61841c7891a182a0e2c23b1889070e2d985be8377125436b416982d2239a0dcc21d1829054e1f6815282c700cc0b1404b80960d9416282bd056e2632025c04b03720b441648994837329fc16b89888097012c54041b7975e027a0d9c3c116ad06c62558adc835f164c292823682d7111c0b541a787d62c6c21081cb032905b60bf816c834b123c5c1419b818e04220cbc10d076906561848458832702c4604419184ea15e2048c48f0121062e126859883072b541a8404b80962a2a0bec431165505ee0bd8949089225320bdc445088e251a0bcc56d10fd02264a589530886254201dc051007602244b14177987a0324575416b8aea119a0b4c37d0dc9059e1f58a9082bb30440fd415b873e13020acc1eb0871055e01f84228287063411c413f86ee0ef42d1413d827a1c6c11d8718827b091411f873a8267123c19b411185260aaa087c00d002e035a05bc0b7021e02d405d86b6821f1ba4059886a820b04bc016812c81ff063421d40f383fa03ae0f780f081cf30ac24540ad887e186a054c90b1289027e1c28ace813b2dcc1ff409b87fe121c0ff4095989a2daa049c48d04c9024605a8b82811b0ef4493408792260f04495406f925a301c49c405780fe0612025c365059a265a022c397171901060c681e904b608fc11a403f890e11fc10b402b85e204fc274401b80ea060a003c01b0056001c022809c805700ac4d98a13000d00ae0038077008a25745ae89cc800f03ac4d9800700560c1432a402b803626dc07589b3008a270c4ae401b936e03ac4d9804501362572003c9b7008a25744e080eb13660a1c00389ab00ba26dc07589b30096010400d82ad176a021415589af038e06e200dc04512ba00ec0258677003626a40d480eb13660c044da830513760f4c28b89b7060e26fc23181d904e2001c4d5804100562e044d7402b8096006c4d481a90cee01144ae803b01d626cc18089b5060a26ec1e98517136e0c1c4df84630a75001e4db800701d626cc025801b135206a4022895d0cee00ec020805502ba1ccc5df84010a26156416689b1050e2e645b682ad136a26fc041843708c602540c9844f04e2095c0bb89ae800f03ac4d98007008200fc01580ee807f03ac4d98007008225c407a802b86ce00fa00dc04512ba26dc09989b70036020c022895d00562ec44e0402b936e011404f895c803726dc022895d013e02340258677008a257401d80070082104c087802b134e26ec01082f100de26fc00d81ad03160b5c05489b9173226d402b80e7160501be2098041060e0242025c04512ba26b402589bd01e626dc03789a9037a104c043406f80de269c4db804b137a01144ae83fb138101be4db89ad01e601bc020809309ba13d40ad84e7135626fc1838b46812701144ae8093000e010459c82d701ee02b44dc40f3936603ae02281b681cf03dc056409b85ae0d744dc406f80de26a42008b6703be26fc041840713660f3c4d889b7008a)) (q (ReplayFast.packedGroup 6 0x7ea17acb6b04e90a1e2188286856b02ac0fe4287850e0a0417a8274850f0a141fd8281037e077c0398077056a0a1c58642b58562012a0fbc977056a25e209dc1f70275105e4b98993086e262a01ac035006e0802083c15d020e080220ac53714190dfe1bf838f06ee1bca1bfc6fb06fe24721eec4f3155e0802199c08300ee1882046cb23165207ec503820080df023403742f584c61052173c42b0fe90b7e18788f880df246c4a183c500dd0236603808d00dd0af6041857e854715f4235429183f607f40198ab8850f040c5754275850a141c140423985320af20dbcb7315d1063624b849911c905e624c8379159d02b614380ad0f1504b613a8468815b04b41438041051605e40568287187104b6369812d03e102b605684c5050e07c402084b502860a2c369841704722b3c1be82f482f3071c14840ad850e12d405688af054602b414384c5008212342ce8acf0a8a11d40bc88ad114a06341994179850e02b415184c502f21dfc0c6c28705321e020bcc287008206dc3c040ad850e010415180ad019a05e41c68737114a205c45c888b05be04340c682e682f30a1c0f88041054602b406584c5159e05e41cb8b9105360a740fe85d7185505e624c84b505e902b625a80ad071a12d40e3817885470a1c151428b851610f2143c221050e1eb20d6c31317b20f74299846b189606b409c8b12850f08842468751050e07a405c825b052104b6062812c86130a7c56740cd8612180c14d80cc870b1e8c19a87a4860f0c5418342eb848e091438e428b848e091438b4157837a055a0cdc3a1033508de24c823684a7127c129420d85160baa010c02108a902ae10680aa836f0e140db413f898e04fa1adc1eb06b511462468b3286b3128c1ac40cd93b60332079cc4901e5112e1f58628878f0f1c415823f11990f1e122823b10410d0e06883c7068510f644482410e6910be415824d0e8110b62578487085a30aa19ec48b051a0cf449f4029896a00a217dc07b05f510b61538426884b293457d8a3c88470c9c20340a3814604c2210c421105e202a0bbc17710a208fc4064417819617a20cbc323078a065a205c28107ef05144e943f1814204221f7c70f0eb2018c3dd4087810e0efc322427f84fe0e2e12582490dfd0d8e381824d0e9909fe13f870086a30d245e18130860b204441442a9855208fc11e88048553204c124883a854b12240f78b68819b07ec10080cd18550a8e15182450476204a151c889047e205214fc60f17a50a4652c87b2850f08843c9427f849a0904403420f89861314463420b803230f2099c2990265069e59083e2808301042178031034d0106020842f00621e341118be0833f0a6c0f68406830b211c11486cc8083067c180819f085e00c4020814395be031c5d54041830a123412f85930a4a050c24681850b26149410e8773101a214402088848287231440d88470e72223c0a1810d117907de4b784d713120b2c4ca41f183e2302c111877c83e32fac34741d783ae0874111868883c730ac20381fc83af18143b0419f833e10bc3e441a795421eba0cfc42f00621d6c3c687f90f36190c400419987ee10f2012c0250261063e1938340830b130c262894e82ef092411e8824806305dc018818f033e27cc0cc81eb0309067e4f983250726075c0bb834107d60a6c61b418f82ee067c01884b5031e10a41f584b113e62dac0ac83ab07de0f7c18281a6831f12c40cf81eb006227cc2148b6b02e205cc5bd8c3d0522063a0e5cb9b168213420cfc177033306645de822917c1066621483eb177a2f8c1f882850502077c03b8b79096203945ad82110545063e0d383e2806300c40bb403f814203bc03f8145007d05de217842d0fe505be074801c806327cc018816f03d605dc0c2c18502e205cc1948b7a82ef00c40b78429096a05dc5b581eb075a2abc5bd83ef08522bac55e82a50ac505be0bb8031096a0eb41f584b113e610a40b7818515f22e140bf8b3508960d220c2c3eb096227cc2148bf1053a0a6c5c3892e82df05dc018842902de05d405783ee82df05dc01884b5075a10a45f8818f0ac610a45f88acb050e0e2c057c08101dd00c601883eb13e605645b54031896200c40ba8af9015e0c941fe89f3081502be0bb8031155e12d421483af0ac610740188af902ee05d45de848d13e621742cc851f06c62cb40b783eb186e2dec01781e3026207dc49282290c9500c61f589f308522fc4018829b0c5207c4225403182ee10a45f8818f096a0ebc2b182a907d610a40bb8bf1096212d446f82970062317c211820b16f60c7442e8925083a1402018c42917e20fac153829f00620aa40bb84b1039612d446f83af17de06641b18b7b041e306422c8899038202bc098827f033d05de25884b513e610a420b83fd01ca0fbc03b8b19030a07ac0b8817302ee2764149832911fa0e9c15c4185882e10a407283ef00ee2c6404181df07fa0fac2588af9170a2cd40c2834706920db442e841d09ae0c74212824f091a16642a5831d04fe12dc1a88bde884b12342cc854b096e10943ec87e517b61fba212c57b085e301c3f54185882e10a407283ef00ee12c41f58af9170a020c0ef84b511fa084413f818487df12c41c58af907620fba20bc4b508522fc420b807715fa0394212829b1851113e1d38562884b27cc2148bf1096203941f58b8502fe) (ReplayFast.packedGroup 6 0x6361908c0c82d71a541b9869282a70be43a8410782a609ec0834161873e2b9a0a9c97b031e07da08dc29b080d03b60188acf092e12640c6822b0de102be0578831015e03b2083c96513920b3419b40fb8236041a07cc0f912ce03f44fd40f981f603e44b5411d86da2dbc13e411b847e09144674083810609b2083c827047620c2037c06f003e110c30a8640804f130c560401f804e007a076c2470e41035e4c28a79058229ca069c3a502b9030e175842e815f093412287428153290c52a819d13bd0276244819f0681023650d8a2508c62882043ca090349012e2e486510cd20dbc32d4037888e048a01ac49d02d5009e0438933077a248200fc0871279003e48580a9046a0ef44944003804e000c13a8aeb017e007c5b5800f0871000e13a8003003e00d400cc39307cd003e17982848007007c00181eb001e2b9457a8290801f007c0018aeb012a003c00c803581ca041a00cc1eb08e6030c0a9400f8006007c00c80e515d610cc0074019803e000c25981eb012a00641808b710276000c1fc8b6a803310240f5844a8007000c00c801f095600b61fc84ba8033000c142801f04022b9416e8b08801f04ec0de856280070a14001800f040207f429e816103de00640af8ab5173200b200cc1610a7a057c00c81a1156a00b62198137015e278c5238a95011a2a7200cc4330275003e1428003086600dc00f800f006607e40168019017a0bcc5b983530139006606b801902be0ab2016c1f9006600b405e82f316e610cc1af8562805b0ebc51a804a801f10cc0fd8555090e0ffc01a8a35186a040c2b14003806e0a1400f84af000608040fe848903de07b4120800f060604241ae801e801f08040fe8489003e12bc0f781ed048214f459183fb02e60bcc2168441081a2d9c0398b7702120db408d811d0e061c1c388849b06c9000e142801f07d6000c01981f902e20bcc0d34003806e007c0fd800317e2078c49f4003803e12bc14281fb006e003c0648003054e15546154003850a007c01b84af03f61224001800f07d6109c0fd8489045e0a02007c1ed075e237c5b282a5001e00b40af8b9517aa0b8409b8a9b13c22914549808d886e0fba01bc0ed011a10cc142801f01a6030c1798b73038207e40cf803683830bcc19281fb15660a6c1a083530391023604680ed83fa0c040768280811b0a1400f808d03f2112a046c1fb03da007c04682a70aaa101a046c1fb090e007c2578301011a109c0e0815f08b1090600f83af16d20a9c0b98555003908be25789cf02060daa076c1ef01d9078e1538302839310cc559829b027506f619f8a34800706f4001415f810601dc0ef409d8ac62c7c0af809d05b60b3c16a898c82cb0ae429b82c3082900065308a19149a29f4502800113c90476389811b92c2257c15d811b000e059408e89f0834f0cb4195801c831f0b341608a5682cb27f415d89fe82bf02740af82d1059226720afc99105ae2a1a09bc137061e0c543de41378f721faa04dc09b0d420e3434c40ab850e1a7204dc391071e1fb200fc0ab0136007c06284f28137026c079c285050206fc0d381de8137007c04d80f3019a0ea2079c01f026e057c57380f282bf057c00f834302ca00d4613416582be007c1a1813707f62dac56580f082bf057c00f831b026e05a404e415f803e09d45b58aeb012a07ac0b880bf052610ca09bc0c502110276117809d05960b344cf409d93360b4c54c409b818a02aa01fc1cb1682111c3f840378136034c04e401f803e0c041ee82f507fa007c01b8c41018600fc1a08327026e15545594137868212041938485188207e406180d306020724140815f04c6059409b403f803e0c0401f80f2815f010417387fe807f0fe400f8c41067607e4061830116f600fc09d4037806e0bd201fc0af056100de15a801f068a00dc219843b0602090406981f902e200fc0c781e2807f00fc1a084810652318403d8afe868b0ad41fc84c0856b007c0b88173056a0cfc14d8aeb03c50ad601b833305620fe409d41e38aaa078a01bc285003e0bcc15a803702e20a6c0f142b5803e0bcc15a824101a605c45eb42f380e201ec0ef42938526012a15ac01f060219c41d642878d321a4434f869707661a8a13ec6ef06fd09066168344845f2a2454282d9131d06d6008835a81572bac0fe81ef0155065e1b68a5b13a2105a023c0470401009e3068026803f007c013860d003d050647f892306e2243a00fc01f0281055e5938ace826f0f441f2403b8482065a00fc2f5003e08bc1fc828708160fc4020817302e203dc25a827103ea23f44cf8a2f15320ad413e8a7d0a7a055c09b89e5178a114c51e8a9f036a0bcc01d42b584062b241088424850f0a1414081bf07ca2c840ef422f8502040c15a4213838e1f32055cbb30501007e055801f028303cc083c1eb0521007e00f8285050206fc15a81df0206050200fc60d020e0e9c47e841102e605c407b827103ea0fc400f827d15920fdc1098203160a10f458d87ff05ce109200fc3f102e605c407b827103ea14f41438203045e148c27081570112114c4f38a311342007c22a41578962055c21e81df16f225a2013c201004e314c024441187f20bd2149c41102230a4c0b28110887b07ac1d8829302c90a1e16e89d2820f041c1438b2b04e906860b881a0820f0f743068106850f0a1c055c2810156)))) (q (q (q (ReplayFast.packedGroup 6 0xe601484ad00722bd42c8825d04de0994147829f007e10ac143403f862a089c143403980520a7c12e827d04ca0c54161828f098612b425d842900720f0414940398546168c0e984910ec900a60be802907f22caa014c4ad00722b943298281049e0b3442e841d00de164c2b3802880732cac573803905020a1413081df0132106c21482cd049e21741d4836d083a00fc29a85930b320a5c2bb85a50ace150c0ab802901620b2c0d285c708ea072c3ef403f859a217420e80ab0a6a164c2cc85770ace150c01482cb15062f3c3b640398072107c142828104c2077c04c8131025e0304134403980722b9425686530502093c42e827f04de166c2c9856b154e00a4148803f024500e65958ae706660a041308263010a0a1420d809901d20ea406c803881d30a04131833315ce0e541308085050a026420d821101de0d8400b8ac7059203fa01cc0e904820fd401c8b728077124401d406f8522164c2c48123154e01ba014c75f00522002166c48f0922199a164cae716560fd416442cb8f921ed404f87c6859312b414e833905362f9a107c453041d073e25881ce841f0224531419f91ae067c46788d5041e2372161c6870e9608943a842c1883e0a0414289ef04c22f1a15cc85d0f861c243e0879500761f3215ac7a10d2208943b342ad8d2e1e9c112876c854b0a943b442a9820612f2153c4c304860642143c2870f550a963d182250d250a4e3b58695044a1e92148c49d093e1f4a147cc210f650a1e34d82250ee10a0e5fe8aff00fe03ba13ec6b504fa08941bb869484fb0e3c347425d8d321dbc11287a8821f043c02bc057187e073a02bc21700ae0d82120c35516b504b62bb85a5025908fe120880f047e214a120c249047a209a11bc31f082508be2618a3283f307e41834191893a111c2cd81910245089e26184470b5904b6223812c841f127c1e084c310c2187a0fcc56506b107de1c1831f07822bb2096c12d0c2907c647b82df128107861db83790c5619742e5803b0cd504160188104839f02845fe419b870e0a42012c0c7004a066a070c0e104d506de008807901dd06ce24a84990fb100a63fb80290f3d06b64268772832727ac2c18aa7092a2e6c1418bb8831f0d2c11b409186ea02420c2c2270f7d050e24f81b281ff0d1c01c82f6813f111c31a400b831e002c04f84b50a3a010407f837d01ca2f7a07fc29f01fd047631685de8233126424b8656822f039428e40ff896a0bfa014c0ff0ff9003613f85348017002c1b6800d096a0f9c04f80410052045c2dd86ef023a12cc5c6829d053603046128b73067900a625a8029120e2bdc48640cf81d2024a006c00b001a046425a809a81270a7414d81b6801b002c08c818f045e0a140e7809f0082039406784c3001a024c1c687ea8233002c1b683e6812711140494117818e1cc45c440cf871a0462006c38d0fd1002e25a8193030a002c14282f307ae045c04c8bc300d20034067896d0285045e08b812e830b002c556818f0082041662183e307762c94172400b850a073c0c78041001606140e381051885061642e8177060a2ee424a877304920a9a082c09f001621740208285039e12342cd8acf038e039426c81ac80170a1425a819307ce0f8c0c283ab079627bc0f0800b04d204120c2c28507c60eec04f885d031e0104140824f05ca0c140c241ad8932304c47a828f123d064e020818f04fe071c621885d013e0a140208185838e073c24680e5159e12646098bf711e9055e01c835501d22dcc5ad414386a2033c5eb411986fa247a04fc241031e01040a181f1013e055c154820f015a064c1148271023212342cd859d038e13642b0818483271dcc13e8846813f050c0f884b5115e12340a18241031e07c4154820f0b3a15842cd84d9008202b404f822904e204640e38185855a07e445486250c4606b204fc2a9041e211442085bd013d055e12e8aa315be0e345bf41438482063c02080ad050a0f9c0e7836d050e055c0a1818503ee0a4c5dc8b8e82af01040c78241050e083c1f3836d015a123415682b5054a0a4c15c824902ae071c2c9859d1162153c2a28192855b211c464881b0492071a143c0ad07ce0db414281cf0936088c10e828702861ae435984b9062221b2143c21d093602b41f3836d097216142a08551050e0ab213ec25d04f90ae64538af711510ad645d8af7117d09f613e883e85270a4c3b942a590322bdc40e42878ee60a941438af703262192156c87b10c621bc0c98772854f20d441c8823047a027a152c86f15ee21ca0c9caab0326171a143c87b15ee21f2120c24103e20a1c3c0427d84fa16f442584b90b161012149caf710950a1e0f8818f00821c0c3b0824b050d07c60f8818f0082087411a877315ee1de2148c37d0f810a1e1c3828684fb2fa43b742418482063c13e825593aa087412a427d808209f410e838b050f071c3c8427d831e1d2c0c780410e0209340e3877884db1d4c3a3870a84ab0e343c34241831e2ab40eb42358f1a08743ba422f871a08bc38f82490e5108be126824b101107e6461888083ef12d437e873c83e3063c369416d82fe05b446080e11701063e5b5818e83db29743d941e386f62bca0e4c693066a1a520e0c2550bb506f60088015065d069e38987bf00c61d720d0c1f1182d007605e80c90039067e46b88d306de23520c7c0030159) (ReplayFast.packedGroup 6 0x1ec22c80110012037402c805b0c2e19bc33985cd0cea194422285c2801b003c009817d00620fac258800500fa01ec00a8459001a18c455e828105563192006c00f002605f40028031009618641db89f3006618044f5800d0b0900ce30b865b0b9a08dc3284031800a0edc4f98059171200c424685e70c02126431381e1159e2aa412f8445077100c631786170cb6173433a803b0cc5004e00780e5000a003c1db89f3003628fc5e58aad00261804012811913e6066c25c85850c3214d2012c25f15ee0ee200ec4330092113a00dc01d0009004e008800901ba01f403d845d00b2016c30b86750ca205ec2e185cc801f001400a800f0036016400480130511006e002801b001e00940f581b7089606d2012c1eb000a01f403d807900e200442b482fb0b29003e00d8005038612b42c8800e80370014012817d0006006a012c003001f001400d800f000a187400ec07d00f6115c02e85f10bde17dc30085ed18ce112418a8a488037174c2d882290bf5003e0db8005800a003c5b5809502e200940ac400f80ae12c400281eb0066019401f8b7b003a032457780df019602f405881dd0b22044400d8b1b12d2060444c819510ba2b4c135813d02060f7c47e800f0062021a00ec3eb03d605c40b6401b885200fc00280570962019401980bd019607ac2c880c915de02c41f5801d02220a3414a801b042e109c127844100d612340d9819b0ae212e42c387150ebe21740c5406b815e272c035401b96d610a40658aef016207740c0840f15a6006c09e810301c2024c0d9819b011602ca049c13d10ba07741768087032e0502043c08b010e238a019c05709620fac00281eb00ca073c0bf809316d600cc04f84f316f60294088820d02c9024e00281eb00ae01940e7842902fe05f401f8b7b063a108c42e8169016202dc0d9809309b60f1a05bc0fb00d5027e002805703d601940e7817f02fa0eac61781cd080d003e42e88fd0126003a02bc09f000a015c5778b6b03d62bac05f8283095a30bc01f80b7070208ac0b540b796d62bbc0f58aeb017e0a0c0188493016230bc25c85850a8207241158384813f001402b8aef16d607ac57580bf050612b401f80b680d724d404387ca80af001403280b1000601ac02b848d006206ec0cd809f069a12e42c28541066a09b204fc0c30425015e03580050006015c0578935013d01ae002800300d601940b9817100ae032c194811b017607b41a0836d098604f407640bb800602de21981dd05da1ffc173820e813f272c04f40b3959e071c26488d0813f1efc3e587d7063e280a04dc85d027a024a00cc13d0f961ec43ff88030fea123c2158018801f0f34007895b1496285c53d8233033d024e0d98ace80af001403284ad00ae07ac154810e80af12b40f583cf15d6015c0b88b6a80d72dac002406595d6001201fc003000900de22c865e804b0fb40b7401989860642003c3c1062a03a2002c00501ca00640038031096a154c2618bdf06fa126418440198032001600385b5000e00141f3836d0209001e0038005004a187408b4025806e001c002803f147e18442a987d7098600940c286190f9616742a28bf4807f001c002851d051e0b0c25684bd097605841b6842908620a941328287007e0a4c1e282ac807f111c33685a70b52152c26c8bd117f21e9201bc005000e00dc0728007000a00dc51f87d70b022ab40c287cb063e154c261803985320dc428040378b02147414784ad09760584261842908620a9413284bf0aee0a1c04f82b4800f001400382850502107c13083e300720f245a189ee800f001c00cc0e50071001e00280390032036401b80b30eba0a140358006807303cc0024007800e1c4c03187be806f0b040028a3f02c22b9c1b6817d0c3a0a1416e815f156a0a0412782b104de217413f83d1007e0ae401c80370c8d00fe3ea88010fe62d0432c87e08073217415c818d034900de05b8291006d002e0678402800b00143f5800b00620e34002880113d61614261848d083a14d200fc377061e08ba005c005003e1ffa002c005003e1fb43b787570452092434c800b01ca1f42005c03106fa071c3f74005803e001414f803908a2154a002c039007e12cc002832500162be40ba816301260d1a002c85d006209c420e838d091a0c542288b970a6a16b439185a3159e310c3bc85ff0bfa1d7c3e681d103aa1574625813908ea03dc2748413000900fe01c8031071a0c5442e803f0ef21d7c3ec824902f100fe60f8a8e8073007c3bb875d04921244401831500721f5c49a80e509220c5404d85a3077e1f8a01cc377045e200a015c42b03f1007e00f87eb003e00e401f817d01ee2b943ea87c910021dd42f985f50fe600a61c183c1045a07dc58885ab0a92152c18b830b042a134c2a0855f089a2e8c1ed80bb00c9007e01c80f7005212d4101801f0fde05f401f882d00561f9a00fc03915ca00fc014817d003e0e0c1bb87c0803f030418a829f10ba09bc2cd87230b46136413d801f085611aa060c279018103be1e080e881830c54060883311d204fc475402b888e127421584c301de123c11380270246166c29a831909b204b423486390c7608c40d5802b0a4103be43488e109220a9a074c3d9173e19b2060c315098603a42158421018103a60748421106e271a074c4c3044e030600f85a280df111c277403f85c6)) (q (ReplayFast.packedGroup 6 0xa64571406780d61ffc0fe84830ca61f2424780010f1a07a400187af04a21d6c05c87f880c3000c3d780010f1a01ac3ff806101a207f410f8489180a1a7a030c0630fd6000c3d780010f1a1f24247838300ce1a7c57880c503de1e6c264823b04a21ef409b8299010e09ec3cd84c90f5e1d6c0ee858d14a20184095408780c61ef442787ea80cf000c033406b80d6000c3d74085843e1a7a03ec00110bd01ee1228b7c80f3000432440778002193a03ac0231105018e03a869f00c6019e3d7821f00cd01d61b487ff00c61ebc035c0011541018e031869f06d2000c034c0230ffd018e031806780021e32031c21b00c5019610f821b0f5e018e001877480bf00043c38c030edd01765a0805705e1016e222803a8027000c009405980060004004403d81ee00e600a8003004900c601c800100621e1a01cc039000600e4012803117f606c40008c47050100e601c80010f2100e602d8059000200e42478491007a2254066883c807b00f402d803902a2017a02dc0010efd00e601e805b02a200e4000805c80730164066803880b7016400a803d00b6018c1128039000206c40668842807300e400a4063802a00c4000889703622fea02dc059007a0dec1e083db0aba15040008bf500b62254066805c80b70dec1e0849f1742130c139861e80b300f402d8151002a01640d880010efe1e441b18783003e017e187895480b7005402c81b1007a000444987351142225c0a684c303c60dec1e0849f061e15742af852d0a9620543a382e908de23b44ab4059807a000402c8893112a1cd4450848f016a0534261805a80bb2eb441e405b8e6a0a2c094881480b300f400087810e061dfc3c883630e9a123c05a84c300c6167427f8724807b016400086bf000200f4260836d0da200c436381b10d860c3c01d86cb00021114366404d893e0f0418f836f0986123c2ce854d069d00f602c803997f600c60008039007a00c436785c50982056c25d84a90da21b0c1b686c109261b24150804d14020f14362404d85321afa018c0390062013401e8683097612a434085c50cfa0a84249815b0cf613041b686850cf20a6450083c50cfd013601c804d00b617140ad84bb09521b7c37186db0db2123c18f86a5049a1b845e0820508f9016e01c8059802a000c02c404d807a00e402686af0b8a13040ad84bb09521ac4354836d0d4e124c35682a1053228041e286aa809b0174261805b0099017601c86a280b700f401c848f0d42056c349404d849a00f401c859d0a8a1a842e2815b0d2a2fd4349403d896a005400184b500b200e601c85c5007a009600081d7004900f601c85c50006005201cc03d0072000402681d70f1d0136001805a807b00e402d821b0446000c3bb40398062000401c870302b600e456c84c106da00040268782807300c40ad805b000612ec24984c106da2b6410d87010ee200e401e876880b700c400a84c102b612ec254836d0926016c10f87050f4a1eac01e87a280b700043c18703009b1e243c08791094a0a8429f854704a61e1201ec31f094a0a840c14031806200f400a4031809a0a0414283e7179606fc1f18149010a275c04c81310146316c0018357006204ea02cc00103ae1aec0dc86ce809b01dc026805900b612ec25485c502762e9c1f1405980b612ec02c8281090601741fe81fa80bb0004053405b80020fa400a405980020af201ec5c50002003a002c0d7000a29bc16389808047000411a40218012099c0f98983144603f401080c5017e016c00a402184ce002401081f313050086133802f001228e401e805914a606a4047808b14461df43d985dd0412045450a81350042137427084e309d2141426a815503b20f0c1868b56804311540108023146e29a453b82d907f629f202cc2670012019c02c84b505de04545e6405980ce045402c8b9316622d8a02dcb9301e1016613382ef0c9a2f3202bc057168100be133802f00b2057402c802f00b631440048c330e961d3410c875080b30164017cc5104ce002402e8b2314a62c0403a8a4100be06744ee802f00d1017636a8c5104ce002402e8c3300bf054c3ae405d95ae2ca202dcabb0311016655d818680af111c22287f0809708643b440498942096c4f6403f80021de410d879080770f042cf821480731dac10d8694806f00043c140338fae08743b54031867e036a012c78f182a1dda00ec0010da9006e3b582190f0500663d8879d04ae200a00ac0010341004e00080ac80230c7c01c400f98ae0f8a006c40d1775002659d8bec800b0b6415f897e8003003c0728005001a07ac0008009037a2dea004c001001a0014008800f15de002451f89f30032066c04d400180220034002800f001228fc0ed82fb15de27cc02c805d00b60f4c06583a100be0d241fd800100260df42f3401393e6016402e86750c5e182412b80a8801300340f58013000a2dec258807d076206f40068005001201c4024801103b6003c57781eb07a6032c084805f0332041a009c00500fa01e4006801105f6003c0f5807b00e215a410b84ad00fa005415980710012007406581c08023000c006c00f001a004c0028ae50021004e006800f000a004c51f801080270034002807d00f6005400882ab006e006a008c11d0bf5003600780e5000a003c009800d17962ab40be89f30022179c3008025038e0dcc2f2401180fa) (ReplayFast.packedGroup 6 0x124411e80488047002400a8007004601840338315016a042c086803915c200f2011c009002a004c0038097000201ac01580230ede021401983770c7d008e000802b014a001c029849106460054009809700d6008c0134009802a004c02d87990126019418a8009007500ae00a83010071005600a8029800209d200ac069005a00540438029004e123c015807b002a028c5f985a508da00dc26284cb0a4e095c60d8477038a0434003402b888a01ea00ac001013200540fa80a7092200ac045807d00ee128460d8445004d00ae00a821900550056020802d005600c413380990476026c0ee8959015a042c1da8014806f000402a40338ede0c5403a401395ea004c022803880272bd401c803307fa004a019caf5064a02dc14e803303f600dc56f806d02ce02ac21980af0112114c05489e8806f028403780d4806702dc19f83e7016e0cfc000804f013a0a7414d80a116e600dc5848af5013e2b7c14b8032806f120c19280e300de00da05bcaf5002600e205ac3770c2502ce5568038806f039c62e403380f6130c01b8033006218dc043403b86ee00ea057c42b003d025e04b8061077a018a017c001005d0176200805c815b13240d7404d8f021e44026878680a7079c0f2805480130024029406b801201aa055c0090fe900660048018815300240d340a780121842052c009047d028e00480ae813f00240f8409b80120bb2044c00901110266004864c812f002442d4095801222d2049c00911a90246004891c811f002443b408b801223ba043c0090e250216004884880fb002444f407b8012200a03bc00911e5019e004895280cb002446e4063801224a2030c0091289016e00488da80ab0024448404180121e7201ec0090e9100de00487be806b00243eb403380121d72018c0090eed00b600487b0805700243c7402980121f2a013c7fb00130004004402389860d9c21a802680270e5c5b74011949e09ec50f400f80161e1c10f87a88013010400981ad002612d400e800900fa064c00f4009896a004c1be825500560e6c028400780221e9c016800f0f6e000c004800700a21f0c0118ae50ce21f3c3ee82a1085608e2007c003001e002401a800717ba0e54014402d805a00c43db4029805a002401a836d00521f92018c30f062224b2016c00906d2000c02840298dea1bb437c86dd0626016c37b401180221f940038037019a1f0c2478028802300443b640298eaa1e5c31e87de8023086401b40098fc6002401980030ed9002600088870fc5001e01b800904321e9c0008011000e1f8a008c033001301843b64007802200d400383a5073e0e643f288b30011004601a8007074a0e7c1cc87e5001200c400387e500aa004401a83a5073e0e6401680098986018402a87270d12219c0488874800f01840318ae50fb6001c43a887b0ce200a443c40078fb6018c57280f7007a001c33889150cc21f940048930800f1f9403187db15ca19c43e780070fb900f6572803d11f619c448280291205018e005800f00c3000c00080630fca01543f180610f0a1e9c2508259043e002c01f87c3091e306c22287de80c7000c000888680ab01543d382470e190156001870d04961db2029c8dd11b6111446c4051801e002a01fc6530196044a008c4c3002100f61d180348053001c3f24009801200a201bc0010f0900ce000821d0f0900c6373821b115500b6451821b0db900ae0198036801300042ea8009044200aa004c009005700ac2ee40098b9e00c4015805100aa000401e814f029617ac2d7800909fa145403d8084801317e41d28031048e00b4015805300a2049c058810904ce002404b8115138900f6018824700a6014409280550002175427d8525154a1762018c5c1005b17e40158031034608040fe8483005900c60d180d1018a02c400585cf0bc217fc2f185dd048a130c1c481328057000c0d1402595ca002a007c00f004a086c01e80f700ca00c43b586710ee200ac3b94031801e03dc0328315004a086c01e84ab097610a4338877100ce1de2007c025043600f43b7861d000203dc00740258062009400086710f1100c604380f700ee00fc24e80010ef608f42488031085201942238062804b03dc012408780021d8203bc00101ee029a037caf515be00e2035cbe5031e24a2033c4a1088e2b441df876c80c7130c60d85350cc900d65738274800f0ddc003400b801600d4344823d0d1900d600580030d1e08ec346400b80721a8c34884c300161a5401a80110d2500d6055801f093e0e7c188803500de1a6c2548431024100d61f080aa801702ac00f85b100c61a44351831100ce1a842e2842908621a6c01a868d04b6002c3454067896a00e2031c0390d26123c00f806306221a42031c0ab0b8a10c434d8429003e089c351401f80d2019457287d500c21dd401187110496018c3f584911002007c3de402380c21dd4000878d00d601843ba80670162018c3f580c70f92008c3ff807705022b9412787d5173a2002033c0010f1a021c03387fe80d3021c3ff406780ce01843ba821b165e1a7a033c06100ce01a2043c0610045021603080770ee901ae10d869e80cf1f2403387d500c601843ba84910fd62004261822d02ee1672033cae500cb1a7c00080650f190186000878d00061ebc042879b00c61fac030871100061ebc03380b101961f243de8383087e))) (q (q (ReplayFast.packedGroup 4 0x17a005c00b07820aba006c04b0f01002e2a383c117fd002608f801e800b0144001c001000e0014012800d000603dc007826700b2002400f8315144203f44c04005802e002402c8027004602041588005028e01fc0018b310022007c22d801d00420aec53a40058012009c02c8c0f00162d8c10083fb0009002e003808100fe009c6078009001600fc0018059001a007c598845b000a02341fd8c23040202c40818019002900460018059001a287c0088a6714d60f543d440278ce2001a005c0590015008e07a8b63126d00864c3897508c6260200cc01900422e7420c87a480431e8c0a7870880331ecc0a78714802f000c133400d80b2001c0018001002e187400c83a507e62e9424184a90012099c1fd8023001a07f400e8021130e0b4453640238046009c4bf82d114e1009e15b82bb1305008e534897d058a299200ec05700ba1fda00cc00104ce0004003861d0017002c6248b5f01f1005e00380170002187400c80eb03fd0066003801700021874624401781a6001a004c3dd00122c640234009800e2b9400440158f8a00841b887d08013010c0398071000203d400b820a800f001c004801c800f001c0668014800f002403d80410032001c00a8013006a0bf40434009802a02cc01580150026000400380090046023c0488063012a) (ReplayFast.packedGroup 3 0x43b08007005200241b8800300f20d2c0058005000200441d28671002a1e2400bc2a115150046121833100020132004c00b048600140148007091e000400180790f06130c4fc842900121e2a006c0010019002e0148007004e001400883a30f460e743d2831f06da000c00b800b003201e2005c0290002227400588f0803300a4000800b01de226a00bc007005200140088003074a017a008c0071576004200ac02917762e9c1588a9b152e020c08040118052004400080030f561df403c801f005e111c51d8a9b040e29dc0a28ac28023001c01480030022004c30e87a30706017a008c02900061e941bb800f87ce)) (q (ReplayFast.packedGroup 2 0x7c0028311000e1d9c10c877e800f00a43d040058052001c002800b0006002400683a3001e001c0148003001600240068013002200141d1807906ee050c13b8a2c8023000400d4009800e00145728029000e002c004800304321de412c800500021dac1b8814300be0e941f984a90ee2005400b40098006) (ReplayFast.packedGroup 0 0x10006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16034 : (runProg 6 (evenMask 217) (s16034,get4 s16034 0) p16034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h75 h80 h84 h93 h94 h100 h104 h109 h114 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u120 := (R u126 (R u118 (R u114 Z2809 114) 118) 126)
  have u102 := (R u126 (R u118 (R u114 Z2815 114) 118) 126)
  have u86 := (R u126 (R u118 (R u114 Z2816 114) 118) 126)
  have good : Claims4 f s16034 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5191 u20 20) u84 84) u120 120) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z7078 u80 80),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2613,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨(R u71 Z331 71),(R Z5402 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z7799,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,(R u121 Z2956 121),Z4746⟩,⟨⟨(R u75 Z574 75),Z5759,(R u75 Z574 75),(R u75 Z574 75)⟩,(R u71 Z2016 71),Z3458,(R (R Z4905 u20 20) u84 84)⟩,⟨⟨Z961,(R Z6851 u104 104),Z961,Z961⟩,Z2252,Z3854,(R (R Z5092 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5225 u86 86) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z1401 28),(R (R Z7456 u80 80) u104 104),(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2660,Z4344⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5442 u127 127),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,(R u36 Z1773 36),(R u57 Z3031 57),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨Z663,(R Z5810 u127 127),Z663,Z663⟩,(R u57 Z2089 57),Z3581,(R Z4935 u86 86)⟩,⟨⟨Z1088,Z6880,Z1088,Z1088⟩,Z2281,Z3880,(R (R (R Z5116 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5317,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u62 Z1510 62),Z7656,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2825,Z4464⟩,⟨⟨Z473,Z5492,Z473,Z473⟩,(R u36 Z1825 36),(R (R (R Z3123 u92 92) u122 122) u128 128),Z4803⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5850 u120 120),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,(R (R Z2183 u110 110) u122 122),Z3708,Z4981⟩,⟨⟨(R u71 Z1165 71),(R Z6917 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2407,(R (R Z4051 u20 20) u84 84),(R (R Z5148 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5363 u102 102),Z247,Z247⟩,⟨Z1584,Z7728,Z1584,Z1584⟩,Z2885,(R (R Z4637 u109 109) u120 120)⟩,⟨⟨(R u75 Z525 75),Z5610,(R u75 Z525 75),(R u75 Z525 75)⟩,(R (R Z1923 u109 109) u117 117),Z3355,(R (R Z4855 u102 102) u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z6716 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2226,Z3762,(R (R Z5073 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z7027 u104 104),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z4147 u20 20) u84 84) u102 102),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5201 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1350 28),(R Z7298 u80 80),(R u28 Z1350 28),(R u28 Z1350 28)⟩,Z2634,(R Z4248 u86 86)⟩,⟨⟨(R u7 Z335 7),(R Z5418 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1692 65),Z7813,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2963 121),(R (R Z4752 u20 20) u84 84)⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z5771 u120 120),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,(R u71 Z2023 71),Z3500,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6856,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u36 Z2257 36),Z3861,(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5234 u86 86) u93 93) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z1410 28),(R (R Z7463 u80 80) u104 104),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2666,(R Z4372 u93 93)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5463 u102 102) u127 127),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,Z1808,(R u121 Z3046 121),(R Z4775 u86 86)⟩,⟨⟨(R Z678 u46 46),(R Z5816 u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,(R u121 Z2119 121),Z3610,Z4945⟩,⟨⟨(R u7 Z1135 7),Z6888,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2290 u100 100),Z3884,(R (R Z5120 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z5325,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u62 Z1518 62),(R Z7681 u104 104),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2836,(R (R Z4551 u102 102) u127 127)⟩,⟨⟨Z480,(R (R Z5507 u120 120) u127 127),Z480,Z480⟩,(R u36 Z1829 36),(R u62 (R u57 Z3131 57) 62),Z4808⟩,⟨⟨(R u71 Z751 71),(R Z5866 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z2188 u110 110) u122 122),Z3718,(R Z5056 u127 127)⟩,⟨⟨(R u71 Z1172 71),Z6925,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2432,Z4072,(R (R (R Z5154 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),Z5375,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1602 u93 93) u127 127),Z7772,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R (R Z2900 u54 54) u64 64),Z4668⟩,⟨⟨(R u75 Z535 75),(R Z5624 u127 127),(R u75 Z535 75),(R u75 Z535 75)⟩,(R (R Z1950 u46 46) u54 54),Z3382,Z4863⟩,⟨⟨(R u65 Z851 65),(R Z6764 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u75 Z2235 75),Z3803,(R (R Z5078 u20 20) u84 84)⟩,⟨⟨(R u57 Z1248 57),Z7036,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2518 57),(R (R (R Z4160 u20 20) u84 84) u109 109),(R (R (R Z5174 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5207 u86 86) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u75 Z1384 75),(R Z7303 u80 80),(R u75 Z1384 75),(R u75 Z1384 75)⟩,Z2647,(R Z4271 u102 102)⟩,⟨⟨(R u7 Z342 7),(R Z5429 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1700 65),Z7831,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4757 u20 20) u84 84) u102 102)⟩,⟨⟨Z625,(R Z5788 u127 127),Z625,Z625⟩,(R u36 Z2042 36),Z3519,(R (R (R Z4918 u20 20) u84 84) u120 120)⟩,⟨⟨Z1046,Z6861,Z1046,Z1046⟩,(R u36 Z2262 36),Z3868,(R (R (R Z5101 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5245 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z7485 u80 80),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,(R u114 Z2694 114),(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z440,(R Z5472 u127 127),Z440,Z440⟩,(R (R Z1816 u67 67) u100 100),(R u121 Z3059 121),(R (R Z4783 u86 86) u127 127)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5829 u109 109) u120 120),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,Z2136,Z3653,Z4950⟩,⟨⟨(R u7 Z1143 7),Z6893,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2310,(R (R Z3980 u20 20) u84 84),(R (R Z5125 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5337 u93 93) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1554,(R Z7700 u104 104),Z1554,Z1554⟩,Z2850,Z4584⟩,⟨⟨Z485,(R (R Z5520 u93 93) u127 127),Z485,Z485⟩,(R u36 Z1833 36),(R Z3233 u64 64),(R Z4812 u127 127)⟩,⟨⟨Z777,(R (R Z5871 u117 117) u127 127),Z777,Z777⟩,(R Z2213 u11 11),Z3735,(R (R (R Z5060 u20 20) u84 84) u86 86)⟩,⟨⟨Z1186,(R Z6939 u80 80),Z1186,Z1186⟩,(R (R Z2453 u109 109) u127 127),(R (R (R Z4124 u20 20) u84 84) u86 86),(R (R Z5158 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5380,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1606,Z7778,Z1606,Z1606⟩,(R u57 Z2938 57),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R (R Z5651 u120 120) u127 127),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,(R u7 Z1986 7),Z3388,Z4871⟩,⟨⟨(R u114 Z899 114),(R (R Z6788 u80 80) u104 104),(R u114 Z899 114),(R u114 Z899 114)⟩,(R u36 Z2244 36),Z3823,(R (R Z5083 u20 20) u84 84)⟩,⟨⟨(R u121 Z1276 121),Z7060,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2547 121),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R (R Z5183 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5218 u86 86) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1395 28),Z7393,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2655,(R Z4311 u127 127)⟩,⟨⟨(R u71 Z363 71),Z5436,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u36 Z1723 36),(R Z7844 u104 104),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u57 Z3021 57),(R (R Z4761 u20 20) u84 84)⟩,⟨⟨Z652,Z5797,Z652,Z652⟩,(R u36 Z2049 36),Z3546,(R (R Z4923 u86 86) u93 93)⟩,⟨⟨(R (R (R Z1074 u86 86) u93 93) u117 117),Z6867,(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,Z2274,Z3876,(R (R (R Z5108 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨Z87,(R (R Z5294 u86 86) u117 117),Z87,Z87⟩,⟨Z1472,Z7601,Z1472,Z1472⟩,(R Z2740 u54 54),Z4441⟩,⟨⟨Z458,(R Z5481 u109 109),Z458,Z458⟩,(R u36 Z1821 36),(R Z3092 u64 64),(R Z4796 u120 120)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5836 u109 109) u120 120) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2164,Z3675,(R Z4963 u120 120)⟩,⟨⟨(R u7 Z1149 7),Z6897,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2320 u46 46),Z4023,(R (R (R Z5141 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5345,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1560,(R Z7707 u104 104),Z1560,Z1560⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4607 u117 117)⟩,⟨⟨Z489,(R (R Z5582 u93 93) u117 117),Z489,Z489⟩,(R u36 Z1837 36),Z3335,(R Z4849 u102 102)⟩,⟨⟨(R u1 Z814 1),Z6497,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u75 Z2222 75),Z3756,(R (R (R (R Z5069 u20 20) u84 84) u86 86) u117 117)⟩,⟨⟨(R Z1207 u20 20),Z6978,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2475 u46 46) u64 64),(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R (R Z5164 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5392 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1614,(R Z7789 u104 104),Z1614,Z1614⟩,(R u57 Z2943 57),(R Z4740 u102 102)⟩,⟨⟨(R u28 Z558 28),(R (R Z5750 u102 102) u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,(R u7 Z1993 7),Z3447,(R (R Z4880 u109 109) u120 120)⟩,⟨⟨(R Z940 u20 20),Z6832,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2248,Z3829,(R (R (R Z5087 u20 20) u84 84) u127 127)⟩,⟨⟨Z1322,(R Z7070 u80 80),Z1322,Z1322⟩,(R u118 (R u114 Z2599 114) 118),(R (R Z4183 u20 20) u84 84),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1341,(R Z7081 u80 80),Z1341,Z1341⟩,Z2619,(R Z4204 u86 86)⟩,⟨⟨(R u71 Z332 71),(R Z5415 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z7801,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u121 Z2957 121),Z4749⟩,⟨⟨(R u75 Z576 75),(R Z5763 u109 109),(R u75 Z576 75),(R u75 Z576 75)⟩,(R u71 Z2019 71),Z3469,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6852,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u36 Z2253 36),Z3858,(R (R Z5093 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5231 u86 86) u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1404 28),(R Z7457 u80 80),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2661,(R Z4365 u127 127)⟩,⟨⟨(R u65 Z418 65),(R (R Z5456 u102 102) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1791,(R u57 Z3032 57),(R (R (R Z4767 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z675 u46 46),(R Z5812 u117 117),(R Z675 u46 46),(R Z675 u46 46)⟩,(R u57 Z2095 57),Z3585,(R Z4938 u93 93)⟩,⟨⟨(R Z1100 u54 54),Z6885,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2284,Z3881,(R (R Z5117 u20 20) u84 84)⟩⟩,⟨⟨⟨Z178,Z5318,Z178,Z178⟩,⟨(R u62 Z1513 62),Z7658,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2826,(R Z4468 u127 127)⟩,⟨⟨Z476,(R Z5493 u127 127),Z476,Z476⟩,(R u36 Z1826 36),(R u62 (R u57 Z3125 57) 62),Z4804⟩,⟨⟨(R u71 Z745 71),(R (R Z5851 u120 120) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z2185 u110 110) u122 122),Z3710,Z4989⟩,⟨⟨(R u71 Z1167 71),Z6920,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2409,(R (R Z4052 u20 20) u84 84),(R (R (R Z5149 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨Z267,(R (R Z5370 u102 102) u120 120),Z267,Z267⟩,⟨Z1585,Z7732,Z1585,Z1585⟩,Z2888,(R Z4644 u109 109)⟩,⟨⟨(R u75 Z526 75),Z5615,(R u75 Z526 75),(R u75 Z526 75)⟩,Z1925,Z3357,(R (R Z4858 u102 102) u127 127)⟩,⟨⟨(R u65 Z845 65),Z6732,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u75 Z2230 75),Z3763,(R (R (R Z5074 u20 20) u84 84) u93 93)⟩,⟨⟨Z1235,(R Z7029 u104 104),Z1235,Z1235⟩,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R Z4151 u20 20) u84 84),(R (R (R Z5170 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5203 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1378,(R Z7299 u80 80),Z1378,Z1378⟩,Z2642,(R (R Z4251 u86 86) u127 127)⟩,⟨⟨(R u7 Z337 7),(R Z5424 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1694 65),(R Z7823 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4753 u20 20) u84 84)⟩,⟨⟨Z599,Z5772,Z599,Z599⟩,(R u36 Z2035 36),Z3501,(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R Z969 u67 67),Z6857,(R Z969 u67 67),(R Z969 u67 67)⟩,Z2258,Z3862,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5237 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z1413 28),(R (R Z7469 u80 80) u104 104),(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R u36 Z2672 36),(R Z4396 u93 93)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5465 u109 109),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,(R (R Z1813 u67 67) u100 100),(R u121 Z3047 121),(R (R Z4776 u86 86) u109 109)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5818 u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R u121 Z2123 121),Z3611,Z4947⟩,⟨⟨(R u7 Z1137 7),Z6889,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2292 u100 100),Z3885,(R (R Z5122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R Z5326 u127 127),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u62 Z1519 62),Z7682,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2839,Z4556⟩,⟨⟨Z482,(R Z5508 u127 127),Z482,Z482⟩,(R u36 Z1830 36),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z4809 u117 117)⟩,⟨⟨Z770,(R Z5868 u127 127),Z770,Z770⟩,Z2189,Z3719,(R (R (R Z5057 u20 20) u84 84) u86 86)⟩,⟨⟨(R u71 Z1174 71),Z6928,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2434,Z4096,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u86 86) u102 102),Z5377,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1603 u93 93) u127 127),Z7773,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R Z2904 u54 54) u64 64),(R Z4672 u127 127)⟩,⟨⟨(R u75 Z538 75),(R (R Z5631 u109 109) u127 127),(R u75 Z538 75),(R u75 Z538 75)⟩,Z1977,Z3384,Z4866⟩,⟨⟨(R u65 Z853 65),(R Z6784 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2236,Z3806,(R (R Z5079 u20 20) u84 84)⟩,⟨⟨(R u121 Z1265 121),(R Z7053 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 (R u114 Z2535 114) 121),(R (R Z4163 u20 20) u84 84),(R (R (R Z5175 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5208 u86 86) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u75 Z1386 75),(R Z7304 u80 80),(R u75 Z1386 75),(R u75 Z1386 75)⟩,Z2649,(R Z4299 u117 117)⟩,⟨⟨(R u7 Z343 7),(R Z5432 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1701 65),(R Z7833 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3018,(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R Z646 u93 93),(R Z5791 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,Z2044,Z3524,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z1049,Z6862,Z1049,Z1049⟩,Z2269,Z3873,(R (R (R Z5102 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5246 u86 86) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1461,Z7508,Z1461,Z1461⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z4428 u102 102)⟩,⟨⟨Z452,(R Z5473 u109 109),Z452,Z452⟩,(R Z1817 u67 67),(R u121 Z3060 121),(R Z4788 u102 102)⟩,⟨⟨Z705,(R (R Z5831 u109 109) u127 127),Z705,Z705⟩,(R Z2157 u46 46),Z3671,(R Z4951 u127 127)⟩,⟨⟨(R u7 Z1145 7),Z6894,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2316 u46 46),Z3988,(R (R (R Z5126 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5338 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1555,Z7701,Z1555,Z1555⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4588 u127 127)⟩,⟨⟨Z486,(R Z5549 u93 93),Z486,Z486⟩,(R u36 Z1834 36),(R Z3234 u64 64),Z4828⟩,⟨⟨Z779,(R (R Z5872 u120 120) u127 127),Z779,Z779⟩,Z2217,Z3738,(R (R (R Z5064 u20 20) u84 84) u86 86)⟩,⟨⟨Z1197,(R Z6942 u80 80),Z1197,Z1197⟩,Z2459,(R (R Z4128 u20 20) u84 84),(R (R Z5160 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5381 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1607 28),Z7780,(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R u57 Z2939 57),(R Z4724 u120 120)⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z5652 u127 127),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,(R u7 Z1987 7),Z3390,Z4874⟩,⟨⟨(R u114 Z910 114),Z6821,(R u114 Z910 114),(R u114 Z910 114)⟩,Z2245,Z3824,(R (R (R Z5084 u20 20) u84 84) u117 117)⟩,⟨⟨(R u121 Z1277 121),Z7061,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2548 121),(R (R (R Z4177 u20 20) u84 84) u120 120),(R (R (R Z5184 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5219 u86 86) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z1397 28),(R Z7435 u80 80),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2656,Z4320⟩,⟨⟨(R u71 Z366 71),Z5438,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u114 Z1746 114),(R Z7845 u104 104),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u57 Z3022 57),(R (R Z4763 u20 20) u84 84)⟩,⟨⟨Z653,(R Z5799 u120 120),Z653,Z653⟩,Z2054,Z3547,(R Z4924 u86 86)⟩,⟨⟨Z1077,(R Z6874 u104 104),Z1077,Z1077⟩,Z2275,Z3877,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5313 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u62 Z1504 62),(R Z7623 u104 104),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2741 u54 54),Z4443⟩,⟨⟨Z459,(R (R Z5484 u109 109) u117 117),Z459,Z459⟩,(R u36 Z1822 36),(R (R (R Z3119 u92 92) u122 122) u128 128),Z4797⟩,⟨⟨(R u7 Z719 7),(R (R Z5837 u109 109) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2166,Z3677,(R Z4966 u93 93)⟩,⟨⟨(R u71 Z1158 71),Z6898,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2401,Z4024,(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5347,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1566,Z7708,Z1566,Z1566⟩,(R (R Z2876 u120 120) u127 127),Z4616⟩,⟨⟨Z490,(R (R Z5584 u93 93) u120 120),Z490,Z490⟩,(R u36 Z1838 36),Z3337,(R Z4850 u102 102)⟩,⟨⟨(R u1 Z817 1),Z6689,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2223,Z3758,(R (R (R (R Z5070 u20 20) u84 84) u86 86) u120 120)⟩,⟨⟨(R (R Z1229 u84 84) u86 86),Z6988,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,(R (R Z2477 u46 46) u64 64),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z5165 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5394 u109 109) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1623 28),Z7791,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u57 Z2945 57),Z4741⟩,⟨⟨(R u28 Z560 28),(R Z5753 u109 109),(R u28 Z560 28),(R u28 Z560 28)⟩,(R u7 Z1995 7),Z3451,Z4887⟩,⟨⟨(R Z942 u20 20),(R Z6834 u104 104),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2249,Z3830,(R (R (R Z5088 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z7073 u80 80),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u114 Z2602 114),(R (R Z4184 u20 20) u84 84),(R (R (R Z5188 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5193 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z1342 28),Z7168,(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2620,(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5416 u120 120) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z7808 u104 104),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,(R u121 Z2961 121),(R Z4750 u127 127)⟩,⟨⟨(R u75 Z581 75),(R (R Z5765 u109 109) u120 120),(R u75 Z581 75),(R u75 Z581 75)⟩,(R u71 Z2021 71),Z3472,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6854,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2254,Z3859,(R (R (R Z5094 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5232 u86 86) u93 93) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z1406 28),(R Z7460 u80 80),(R u28 Z1406 28),(R u28 Z1406 28)⟩,Z2663,(R Z4367 u127 127)⟩,⟨⟨(R u65 Z421 65),(R Z5457 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1803,(R u57 Z3033 57),(R (R Z4773 u86 86) u102 102)⟩,⟨⟨(R Z676 u46 46),(R (R Z5813 u117 117) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,(R u121 Z2112 121),Z3589,Z4939⟩,⟨⟨Z1129,(R Z6886 u80 80),Z1129,Z1129⟩,Z2287,Z3882,(R (R Z5118 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z5320,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u62 Z1515 62),(R Z7678 u104 104),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2827,(R (R Z4539 u102 102) u117 117)⟩,⟨⟨Z478,(R (R Z5503 u117 117) u120 120),Z478,Z478⟩,(R u36 Z1827 36),(R u62 (R u57 Z3129 57) 62),(R Z4805 u109 109)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5852 u127 127),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,(R Z2186 u122 122),Z3713,Z5016⟩,⟨⟨(R u71 Z1169 71),Z6923,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2413,Z4060,(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5372 u102 102) u127 127),Z268,Z268⟩,⟨(R Z1600 u93 93),Z7769,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2897,(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u75 Z529 75),Z5620,(R u75 Z529 75),(R u75 Z529 75)⟩,Z1928,Z3376,Z4859⟩,⟨⟨(R u65 Z847 65),(R Z6733 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2232,Z3784,(R (R Z5075 u20 20) u84 84)⟩,⟨⟨(R u57 Z1239 57),Z7032,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z4152 u20 20) u84 84),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5205 u86 86) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u75 Z1379 75),(R Z7300 u80 80),(R u75 Z1379 75),(R u75 Z1379 75)⟩,Z2645,Z4256⟩,⟨⟨(R u7 Z339 7),(R (R Z5427 u93 93) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1695 65),(R Z7825 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4754 u20 20) u84 84) u93 93)⟩,⟨⟨Z609,(R Z5773 u127 127),Z609,Z609⟩,Z2038,Z3503,(R (R (R Z4913 u20 20) u84 84) u109 109)⟩,⟨⟨Z1032,(R Z6858 u104 104),Z1032,Z1032⟩,(R u36 Z2259 36),Z3863,(R (R (R Z5099 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5240 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R Z7479 u80 80) u104 104),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,(R u36 Z2674 36),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z5466,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,(R (R Z1814 u67 67) u100 100),(R u121 Z3048 121),(R Z4779 u86 86)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5820 u109 109) u120 120),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,(R u121 Z2125 121),Z3620,(R Z4948 u117 117)⟩,⟨⟨(R u7 Z1139 7),Z6890,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2293 u100 100),Z3914,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),(R Z5327 u93 93),(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨(R u62 Z1520 62),Z7683,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2843,Z4564⟩,⟨⟨Z483,(R Z5511 u93 93),Z483,Z483⟩,(R u36 Z1831 36),Z3231,(R Z4810 u120 120)⟩,⟨⟨Z771,(R (R Z5869 u117 117) u120 120),Z771,Z771⟩,Z2210,Z3722,(R (R (R Z5058 u20 20) u84 84) u86 86)⟩,⟨⟨(R u71 Z1175 71),(R Z6934 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2448 u109 109) u127 127),Z4116,(R (R (R Z5156 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R Z5378 u117 117),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1604 u127 127),Z7775,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u57 Z2935 57),(R Z4715 u117 117)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z5636,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,(R u7 Z1981 7),Z3385,(R Z4868 u109 109)⟩,⟨⟨Z859,(R Z6785 u80 80),Z859,Z859⟩,Z2242,Z3808,(R (R (R Z5080 u20 20) u84 84) u109 109)⟩,⟨⟨(R u121 Z1270 121),Z7056,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 (R u114 Z2541 114) 121),(R (R Z4164 u20 20) u84 84),(R (R Z5176 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5209 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u75 Z1387 75),Z7366,(R u75 Z1387 75),(R u75 Z1387 75)⟩,Z2651,(R Z4303 u120 120)⟩,⟨⟨(R u7 Z344 7),Z5433,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1703 65),(R Z7835 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3019 57),(R (R Z4759 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5793 u109 109) u120 120),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,(R u36 Z2047 36),Z3531,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R Z1072 u86 86) u117 117),(R Z6864 u104 104),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,Z2271,Z3874,(R (R (R Z5105 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5273 u86 86) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1469,Z7518,Z1469,Z1469⟩,Z2731,Z4432⟩,⟨⟨Z453,Z5479,Z453,Z453⟩,(R u36 Z1819 36),Z3071,Z4790⟩,⟨⟨(R u7 Z707 7),(R (R Z5833 u109 109) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z2159 u46 46),Z3672,Z4953⟩,⟨⟨(R u7 Z1146 7),Z6895,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2318 u46 46),Z4000,(R (R (R Z5138 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5339 u93 93) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1556,Z7703,Z1556,Z1556⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4596⟩,⟨⟨Z487,(R Z5557 u93 93),Z487,Z487⟩,(R u36 Z1835 36),Z3326,Z4829⟩,⟨⟨Z783,(R (R Z6329 u80 80) u104 104),Z783,Z783⟩,(R u75 Z2219 75),Z3739,(R (R (R (R Z5065 u20 20) u84 84) u86 86) u109 109)⟩,⟨⟨Z1198,Z6955,Z1198,Z1198⟩,Z2463,(R (R Z4131 u20 20) u84 84),(R (R (R Z5162 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5382 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1611 28),Z7781,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u57 Z2940 57),(R Z4732 u127 127)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z5724 u102 102) u127 127),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,(R u7 Z1990 7),Z3443,(R Z4876 u109 109)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z6830,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,Z2246,Z3826,(R (R (R Z5085 u20 20) u84 84) u120 120)⟩,⟨⟨Z1288,Z7064,Z1288,Z1288⟩,(R u114 Z2589 114),(R (R (R Z4179 u20 20) u84 84) u120 120),(R (R Z5185 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5221 u86 86) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u28 Z1398 28),(R Z7440 u80 80),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2657,Z4332⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5440 u120 120),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u114 Z1758 114),(R Z7848 u104 104),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u57 Z3029 57),(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨Z654,Z5800,Z654,Z654⟩,Z2083,Z3550,(R Z4927 u86 86)⟩,⟨⟨Z1079,(R Z6876 u104 104),Z1079,Z1079⟩,Z2278,Z3878,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5314,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 Z1507 62),Z7628,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2743 u54 54),Z4444⟩,⟨⟨Z469,(R (R Z5485 u109 109) u120 120),Z469,Z469⟩,(R u36 Z1823 36),(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z4798 u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5846 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2171,Z3696,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u71 Z1161 71),Z6899,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2402,(R Z4035 u117 117),(R (R (R (R Z5145 u20 20) u84 84) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5350,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1574,(R Z7713 u104 104),Z1574,Z1574⟩,(R (R Z2877 u117 117) u127 127),(R Z4624 u109 109)⟩,⟨⟨Z491,(R (R Z5586 u93 93) u127 127),Z491,Z491⟩,(R u36 Z1839 36),Z3351,(R (R Z4851 u102 102) u109 109)⟩,⟨⟨(R u1 Z823 1),Z6713,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u75 Z2224 75),Z3759,(R (R (R Z5071 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z7005,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4139 u20 20) u84 84),(R (R (R Z5167 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5396 u109 109) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z7792,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,(R u57 Z2948 57),Z4742⟩,⟨⟨(R u28 Z563 28),Z5754,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u7 Z1996 7),Z3455,(R Z4903 u127 127)⟩,⟨⟨Z943,Z6848,Z943,Z943⟩,(R u36 Z2250 36),Z3831,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z7074 u80 80),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u118 (R u114 Z2605 114) 118),(R (R (R Z4185 u20 20) u84 84) u127 127),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5194 u86 86) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z1346 28),(R Z7295 u80 80),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2632,(R (R Z4223 u86 86) u109 109)⟩,⟨⟨Z334,(R Z5417 u127 127),Z334,Z334⟩,⟨(R u65 Z1689 65),(R Z7810 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2962 121),(R (R (R Z4751 u20 20) u84 84) u86 86)⟩,⟨⟨Z587,(R Z5770 u117 117),Z587,Z587⟩,(R u71 Z2022 71),Z3498,(R (R (R Z4910 u20 20) u84 84) u102 102)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6855,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u36 Z2256 36),Z3860,(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5233 u86 86) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z1407 28),(R Z7461 u80 80),(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2665,(R Z4368 u127 127)⟩,⟨⟨(R u65 Z422 65),(R (R Z5460 u102 102) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1805,(R u57 Z3034 57),(R Z4774 u86 86)⟩,⟨⟨(R Z677 u46 46),(R (R Z5815 u120 120) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,(R u121 Z2117 121),Z3596,(R Z4944 u109 109)⟩,⟨⟨(R u7 Z1132 7),Z6887,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2289 u100 100),Z3883,(R (R (R Z5119 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z5324 u120 120),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u62 Z1516 62),(R Z7680 u104 104),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2830,(R (R Z4543 u102 102) u120 120)⟩,⟨⟨Z479,(R (R Z5505 u117 117) u127 127),Z479,Z479⟩,(R u36 Z1828 36),(R u62 (R u57 Z3130 57) 62),Z4806⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5864 u117 117),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,(R (R Z2187 u110 110) u122 122),Z3716,Z5019⟩,⟨⟨(R u71 Z1171 71),Z6924,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2426,Z4064,(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z5374 u109 109),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z7771 u104 104),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R Z2899 u54 54) u64 64),(R Z4659 u117 117)⟩,⟨⟨(R u75 Z531 75),Z5623,(R u75 Z531 75),(R u75 Z531 75)⟩,(R (R Z1948 u46 46) u54 54),Z3378,(R Z4860 u109 109)⟩,⟨⟨(R u65 Z849 65),Z6739,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u75 Z2233 75),Z3801,(R (R (R Z5077 u20 20) u84 84) u102 102)⟩,⟨⟨(R u57 Z1242 57),Z7033,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R Z4156 u20 20) u84 84),(R (R Z5173 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5206 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u75 Z1381 75),(R Z7301 u80 80),(R u75 Z1381 75),(R u75 Z1381 75)⟩,Z2646,Z4264⟩,⟨⟨(R u7 Z340 7),(R (R Z5428 u93 93) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1698 65),Z7828,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4755 u20 20) u84 84)⟩,⟨⟨Z620,(R Z5784 u117 117),Z620,Z620⟩,(R u36 Z2041 36),Z3505,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨Z1044,Z6859,Z1044,Z1044⟩,(R u36 Z2260 36),Z3866,(R (R Z5100 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5242 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z1417 28),(R Z7484 u80 80),(R u28 Z1417 28),(R u28 Z1417 28)⟩,(R u36 Z2683 36),(R Z4416 u93 93)⟩,⟨⟨(R u65 Z430 65),Z5471,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1815 u67 67) u100 100),(R u121 Z3058 121),(R Z4782 u86 86)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5821 u109 109),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,(R Z2131 u109 109),Z3645,(R Z4949 u120 120)⟩,⟨⟨(R u7 Z1141 7),Z6892,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2294 u100 100),(R (R Z3979 u20 20) u84 84),(R (R (R Z5124 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z5336 u93 93) u117 117),Z194,Z194⟩,⟨Z1553,Z7697,Z1553,Z1553⟩,Z2849,(R Z4575 u117 117)⟩,⟨⟨Z484,(R Z5519 u93 93),Z484,Z484⟩,(R u36 Z1832 36),(R Z3232 u64 64),Z4811⟩,⟨⟨Z774,(R (R (R Z5870 u117 117) u120 120) u127 127),Z774,Z774⟩,(R Z2212 u11 11),Z3733,(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93)⟩,⟨⟨Z1182,(R Z6938 u80 80),Z1182,Z1182⟩,(R (R Z2450 u109 109) u127 127),(R (R (R Z4123 u20 20) u84 84) u86 86),(R (R (R Z5157 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5379 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7777 u104 104),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u57 Z2936 57),(R Z4716 u117 117)⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R Z5650 u120 120),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,(R u7 Z1984 7),Z3386,Z4869⟩,⟨⟨Z864,(R Z6786 u80 80),Z864,Z864⟩,Z2243,Z3822,(R (R Z5081 u20 20) u84 84)⟩,⟨⟨(R u121 Z1271 121),Z7059,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 (R u114 Z2542 114) 121),(R (R Z4172 u20 20) u84 84),(R (R (R Z5177 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5215 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1389 u92 92),Z7392,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2652,Z4308⟩,⟨⟨(R u71 Z361 71),Z5434,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1712,(R Z7843 u104 104),Z1712,Z1712⟩,(R u57 Z3020 57),(R (R (R Z4760 u20 20) u84 84) u109 109)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5794 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,(R u36 Z2048 36),Z3545,(R Z4922 u86 86)⟩,⟨⟨(R (R (R Z1073 u86 86) u93 93) u117 117),Z6865,(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,Z2272,Z3875,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5277 u86 86) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1470,Z7535,Z1470,Z1470⟩,Z2735,(R Z4440 u109 109)⟩,⟨⟨Z456,(R Z5480 u127 127),Z456,Z456⟩,(R u36 Z1820 36),(R u28 Z3080 28),Z4794⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z2162 u46 46),Z3674,Z4959⟩,⟨⟨(R u7 Z1148 7),(R Z6896 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2319 u46 46),Z4021,(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5342,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1557,Z7705,Z1557,Z1557⟩,(R (R Z2874 u117 117) u120 120),Z4604⟩,⟨⟨Z488,(R Z5570 u93 93),Z488,Z488⟩,(R u36 Z1836 36),Z3328,Z4836⟩,⟨⟨Z811,(R Z6341 u80 80),Z811,Z811⟩,Z2220,Z3754,(R (R (R Z5066 u20 20) u84 84) u86 86)⟩,⟨⟨(R Z1203 u20 20),Z6976,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2472,(R (R Z4132 u20 20) u84 84),(R (R Z5163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5388,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1612 28),(R Z7787 u104 104),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u57 Z2941 57),(R (R Z4733 u20 20) u84 84)⟩,⟨⟨Z546,(R Z5736 u102 102),Z546,Z546⟩,(R u7 Z1992 7),Z3446,(R (R Z4879 u109 109) u117 117)⟩,⟨⟨(R Z938 u20 20),Z6831,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u36 Z2247 36),Z3827,(R (R Z5086 u20 20) u84 84)⟩,⟨⟨Z1313,Z7067,Z1313,Z1313⟩,(R u114 Z2596 114),(R (R (R Z4180 u20 20) u84 84) u120 120),(R (R (R Z5186 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5222 u86 86) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z1400 28),(R Z7453 u80 80),(R u28 Z1400 28),(R u28 Z1400 28)⟩,Z2658,(R Z4340 u109 109)⟩,⟨⟨Z387,Z5441,Z387,Z387⟩,⟨(R (R Z1760 u100 100) u102 102),Z7851,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u57 Z3030 57),(R (R (R Z4765 u20 20) u84 84) u120 120)⟩,⟨⟨Z657,(R Z5801 u127 127),Z657,Z657⟩,(R u57 Z2086 57),Z3566,(R Z4930 u86 86)⟩,⟨⟨Z1082,Z6879,Z1082,Z1082⟩,Z2280,Z3879,(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5316 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u62 Z1509 62),Z7639,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2744 u54 54),(R Z4456 u117 117)⟩,⟨⟨Z472,(R (R Z5487 u109 109) u127 127),Z472,Z472⟩,(R u36 Z1824 36),(R (R Z3121 u92 92) u122 122),(R Z4802 u102 102)⟩,⟨⟨(R u7 Z725 7),(R (R Z5849 u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2177,Z3707,(R (R Z4976 u93 93) u120 120)⟩,⟨⟨(R u71 Z1163 71),Z6900,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2404,Z4044,(R (R (R Z5146 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5351 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1579,Z7714,Z1579,Z1579⟩,Z2884,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z492,Z5608,Z492,Z492⟩,Z1879,Z3353,(R Z4854 u102 102)⟩,⟨⟨(R u65 Z840 65),Z6715,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u75 Z2225 75),Z3760,(R (R (R (R Z5072 u20 20) u84 84) u86 86) u127 127)⟩,⟨⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z7007,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z4140 u20 20) u84 84),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5401,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z7798 u104 104),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u121 Z2955 121),(R Z4743 u109 109)⟩,⟨⟨(R u28 Z565 28),(R Z5757 u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,(R u7 Z1997 7),Z3456,(R (R (R Z4904 u20 20) u84 84) u86 86)⟩,⟨⟨Z958,Z6849,Z958,Z958⟩,(R u36 Z2251 36),Z3833,(R (R (R Z5091 u20 20) u84 84) u102 102)⟩,⟨⟨(R (R Z1339 u94 94) u122 122),(R Z7075 u80 80),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R u114 Z2610 114) u122 122),(R (R (R Z4187 u20 20) u84 84) u127 127),(R (R (R Z5190 u20 20) u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16034 ok16034)
