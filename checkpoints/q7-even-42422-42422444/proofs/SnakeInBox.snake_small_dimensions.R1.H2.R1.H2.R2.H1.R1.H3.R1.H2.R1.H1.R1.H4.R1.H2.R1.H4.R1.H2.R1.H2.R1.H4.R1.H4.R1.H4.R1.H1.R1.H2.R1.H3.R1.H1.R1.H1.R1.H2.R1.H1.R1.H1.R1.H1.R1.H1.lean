import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33308 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 963862685274521640) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 16644030584) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355992207901063921738) (lf 138004682850378) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 95118293082253) (lf 954857684640038936) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046766629) (lf 963864886713696300) (lf 7046766629) (lf 7046766629)) (node (lf 1974479) (lf 1008923972731666518) (lf 1974479) (lf 1974479)) (node (lf 8523800679) (lf 8191327223218675843084) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840616371454885892) (lf 1035945568885194776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819243183) (lf 963870381587251254) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882073) (lf 137997836943368) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 792721502327144480) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 136349911810076) (lf 18143888236557) (lf 18143888236557)) (node (lf 1405152774043533336) (lf 126450683035706) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 12986944728738600517664) (lf 855771897982861344) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178821))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 95119098552453) (lf 1116985074618548264) (lf 95119098552453) (lf 95119098552453)) (node (lf 14564253893) (lf 1008918473831350348) (lf 14564253893) (lf 14564253893)) (node (lf 15906676941) (lf 7969660047360073564168) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 98963160465432) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 126452293746778) (lf 14295916739) (lf 14295916739)) (node (lf 1007723) (lf 7231979442191768993812) (lf 1007723) (lf 1007723))) (node (node (lf 10256777031044749778962) (lf 1080989262411497496) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 132503030849709) (lf 131953610063926) (lf 132503030849709) (lf 132503030849709)) (node (lf 52233044189211) (lf 1130514566540247052) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162391) (lf 7010555471708161441828) (lf 3162391) (lf 3162391))) (node (node (lf 8117414155484147122316) (lf 8855392004271011168284) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 126457528238156) (lf 4094074925) (lf 4094074925)) (node (lf 15504007363) (lf 1130514568150859812) (lf 15504007363) (lf 15504007363)) (lf 3424599))) (node (node (node (lf 13221568645) (lf 1032203) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012546469922) (lf 819749697295401004) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 99739700883462732043010058) (lf 8265105231896812109908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194289) (lf 6494001586253917896712) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473609) (lf 6040272920) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 918833286070501428) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 125352782151780) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 6125057705276382412822) (lf 2007229) (lf 2007229))) (node (node (lf 18143619768329) (lf 9150341751067296202780) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074901) (lf 1008906379203444790) (lf 4094074901) (lf 4094074901)) (node (lf 6241820701) (lf 138004682407956) (lf 6241820701) (lf 6241820701)) (node (lf 3277089) (lf 8191210146121038413866) (lf 3277089) (lf 3277089))) (node (node (lf 14966595743) (lf 8855211866882985787432) (lf 14966595743) (lf 14966595743)) (node (lf 12819218590) (lf 126458199326806) (lf 12819218590) (lf 12819218590)) (node (lf 1099008066820014244) (lf 1130512369530224682) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539297))) (node (node (node (lf 1188972292932182020) (lf 92362869375000) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 8486322024707295297670) (lf 136350985551916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 9150611997831264501844) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 7453178237092054122508) (lf 2056419) (lf 2056419))) (node (node (lf 3422773267) (lf 1032216) (lf 3422773267) (lf 3422773267)) (node (lf 103915460010125) (lf 963869284760207412) (lf 103915460010125) (lf 103915460010125)) (node (lf 122610110881943) (lf 138002266234954) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 1071950180137648154) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 8486322014807327686684) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642742935) (lf 15435874362) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451359) (lf 1130493676758532122) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178801) (lf 8191246185913173721150) (lf 3178801) (lf 3178801))) (node (node (lf 10625756950164884619280) (lf 125355600674856) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 136354475212896) (lf 1613893) (lf 1613893)) (node (lf 130857387475110) (lf 1130522266477199422) (lf 130857387475110) (lf 130857387475110)) (lf 3375473)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 9150548923247225389096) (lf 55528088969251) (lf 55528088969251)) (node (lf 1468229558850871362) (lf 8486457149184428113996) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 7315742821) (lf 138004682965080) (lf 7315742821) (lf 7315742821))) (node (node (lf 918820095555379332) (lf 1035922479140667416) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 57727649128457) (lf 9150593961442522431532) (lf 57727649128457) (lf 57727649128457)) (node (lf 16175079629) (lf 1035945570495938646) (lf 16175079629) (lf 16175079629)) (node (lf 7986667575) (lf 7969669061156398088212) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 123151745499160) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040452267) (lf 1035927976698921014) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769369) (lf 1130488178260787212) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 855771897110446112) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477269) (lf 8265060165114212745244) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064422427) (lf 1117018059967332410) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101321377) (lf 1130514567882424352) (lf 15101321377) (lf 15101321377)) (lf 3260743))) (node (node (node (lf 1409359877) (lf 196619) (lf 1409359877) (lf 1409359877)) (node (lf 125905424130181) (lf 1116985075021316136) (lf 125905424130181) (lf 125905424130181)) (node (lf 14564253833) (lf 1026932872340865100) (lf 14564253833) (lf 14564253833)) (node (lf 132507192058063) (lf 7969669054559328321544) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302663) (lf 954863182198259736) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 1080962874132086836) (lf 58827831894059) (lf 58827831894059)) (node (lf 963886882651390098) (lf 1026943868799320160) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1007677) (lf 7969876226739257507860) (lf 1007677) (lf 1007677))) (node (node (lf 100615985488019) (lf 1117019159478976536) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030800529) (lf 7896161326730020814902) (lf 132503030800529) (lf 132503030800529)) (node (lf 104576584825608357357961290) (lf 1130485979774369812) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293463) (lf 7969849213937586257956) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 1116978477548650524) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 117661971955796) (lf 12685058205) (lf 12685058205)) (node (lf 59930162520101) (lf 1130500274633703462) (lf 59930162520101) (lf 59930162520101)) (lf 3440987))) (node (node (node (lf 11074183301) (lf 85765799510040) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109418018) (lf 963864884029112364) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13691871426) (lf 1008922871206723668) (lf 13691871426) (lf 13691871426)) (node (lf 1007735) (lf 7010555456314998652936) (lf 1007735) (lf 1007735))) (node (node (lf 11879456909) (lf 136347495383064) (lf 11879456909) (lf 11879456909)) (node (lf 33538124898317) (lf 8855355988668131672116) (lf 33538124898317) (lf 33538124898317)) (node (lf 9002984002601856041108) (lf 1117019159479009382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445858999802391134396) (lf 8191210135125922136086) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 48929945346057) (lf 7895981168451274506268) (lf 48929945346057) (lf 48929945346057)) (node (lf 134153036538020) (lf 9150620988537844842550) (lf 134153036538020) (lf 134153036538020)) (node (lf 15101304989) (lf 1130493676490096662) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 1071978768514138154) (lf 3211559) (lf 3211559))) (node (node (lf 12819095703) (lf 100066832859176) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 14362329174) (lf 5033730115) (lf 5033730115)) (node (lf 65427989127207) (lf 138000118644778) (lf 65427989127207) (lf 65427989127207)) (lf 3457381))) (node (node (node (lf 11342585993) (lf 92365016858648) (lf 11342585993) (lf 11342585993)) (node (lf 22542605918217) (lf 8265060173910305767468) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695947) (lf 1080980466318524500) (lf 1695947) (lf 1695947)) (node (lf 991349) (lf 7969732107153134878732) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 1117004865827602456) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 98964502954036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 999917878962176198) (lf 1130485978969063432) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260675) (lf 8191210137324945391642) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 85767947239452) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282282134) (lf 1032250) (lf 12282282134) (lf 12282282134)) (node (lf 123710025162959) (lf 1130507970409906202) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522869) (lf 972881980096708670) (lf 3522869) (lf 3522869))) (node (node (lf 123156108132508) (lf 136350717116456) (lf 123156108132508) (lf 123156108132508)) (node (lf 13758931139) (lf 131956697071716) (lf 13758931139) (lf 13758931139)) (node (lf 57731273498665) (lf 130854635348030) (lf 57731273498665) (lf 57731273498665)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1116985074618417192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503777987) (lf 954875279644983372) (lf 15503777987) (lf 15503777987)) (node (lf 7584194637) (lf 16846274664) (lf 7584194637) (lf 7584194637))) (node (node (lf 253969) (lf 94566456066072) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 1026915281496997932) (lf 97318121824393) (lf 97318121824393)) (node (lf 1843345) (lf 1035951066443415642) (lf 1843345) (lf 1843345)) (node (lf 13872496543863466164312) (lf 7010483405318030360596) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 810733704834072708) (lf 136347495645208) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8781505959783715651750) (lf 112162400469046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272279) (lf 1130493675819008012) (lf 15101272279) (lf 15101272279)) (node (lf 3211535) (lf 972865487422292000) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397525) (lf 8855355975473992138780) (lf 88521223397525) (lf 88521223397525)) (node (lf 94905178124558541550665770) (lf 126452293746746) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9445746397716005191840) (lf 137999447556128) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375437))) (node (node (node (lf 2483134469) (lf 11275395112) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 7527082324569524437036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1777801) (lf 8855473095452583051340) (lf 1777801) (lf 1777801)) (node (lf 131957436039342) (lf 7010483398720960593928) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695903) (lf 1035927976698888216) (lf 1695903) (lf 1695903)) (node (lf 90068884532267569981440010) (lf 12080332852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972254741) (lf 1117015860944126048) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020074998952721350716) (lf 972858890352525332) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 963857191810515078) (lf 1117024657037197336) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1080961229026295952) (lf 9150539923744552026166) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6510321755) (lf 1130493676355878932) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 792724800862027814) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 9150611967044938924060) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705583) (lf 126458065109076) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 1130522264866586662) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244383))) (node (node (node (lf 1122439) (lf 1026906483658555416) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 116559775957036) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710733) (lf 116556688998484) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007715) (lf 8191210127429340741640) (lf 1007715) (lf 1007715))) (node (node (lf 1187977) (lf 14362001432) (lf 1187977) (lf 1187977)) (node (lf 90673421238057828838834188) (lf 8412670159695316156468) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232775721031) (lf 1117019159881777254) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902398014) (lf 972859989864153110) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1677893641) (lf 9150359765465805717532) (lf 1677893641) (lf 1677893641)) (node (lf 1098981675319459988) (lf 9150666024534118629430) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1826911) (lf 1130507970141470742) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 972874283515314224) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 963862685005856808) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 868442) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238713586335782) (lf 1130514568956166192) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3424615))) (node (node (node (lf 352267) (lf 1080956277062172696) (lf 352267) (lf 352267)) (node (lf 57727649128487) (lf 9150503889449974857772) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 1117009264277127252) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 7010555458514021908492) (lf 2040053) (lf 2040053))) (node (node (lf 945840594210685075) (lf 1035944469373550616) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3288719403) (lf 1008905281033994292) (lf 3288719403) (lf 3288719403)) (node (lf 999917878962077846) (lf 1130494775062216712) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3350935) (lf 8191327230915257237530) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 116558702215196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120623157) (lf 116554273030202) (lf 8120623157) (lf 8120623157)) (node (lf 123160269340830) (lf 1130522264061280282) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391803) (lf 130855037894724) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 8265060171711282511912) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 131956831289446) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 138004682801220) (lf 66528037642341) (lf 66528037642341)) (lf 3473779)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 8855464068462118993960) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 1080976068271882316) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315497005) (lf 7969624018563054534664) (lf 7315497005) (lf 7315497005))) (node (node (lf 385055) (lf 963869282075574296) (lf 385055) (lf 385055)) (node (lf 792726454291169416) (lf 1080958476085968940) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839167571) (lf 1117018059967332442) (lf 5839167571) (lf 5839167571)) (node (lf 16712106200) (lf 7969732111551181389844) (lf 16712106200) (lf 16712106200))) (node (node (lf 954862087519248516) (lf 1080987063388209176) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11216124826914795126824) (lf 123157516910646) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16711885013) (lf 855760902866583564) (lf 16711885013) (lf 16711885013)) (node (lf 3326223) (lf 7010510435711887654948) (lf 3326223) (lf 3326223))) (node (node (lf 6936696433977169445004) (lf 8265096193911231774748) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548349) (lf 116561923440716) (lf 1548349) (lf 1548349)) (node (lf 7181492323) (lf 1130500274499485732) (lf 7181492323) (lf 7181492323)) (lf 3490133))) (node (node (node (lf 4630814725) (lf 12214255627) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 810742498040643628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829174317131) (lf 1117004865827848268) (lf 58829174317131) (lf 58829174317131)) (node (lf 202317723697256) (lf 6125057697579801018376) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 1140957193) (lf 100064014286872) (lf 1140957193) (lf 1140957193)) (node (lf 11678343330) (lf 12080463924) (lf 11678343330) (lf 11678343330)) (node (lf 102762974726248130400518164) (lf 9150621013826612281444) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056381) (lf 7010483406417541988374) (lf 2056381) (lf 2056381))) (node (node (lf 18143619768341) (lf 7527028272577902870556) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840787) (lf 1008906378532306998) (lf 3959840787) (lf 3959840787)) (node (lf 6510321749) (lf 1130507970007253012) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 7969786166841337839658) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 1116978477951549468) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719070564040734) (lf 14228111444) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1099008066820260036) (lf 1130500274902138922) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408225))) (node (node (node (lf 1122313) (lf 1116978477548142616) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 125355869110316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980237) (lf 8855446078252865290324) (lf 13758980237) (lf 13758980237)) (node (lf 679987) (lf 972852293282758664) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 15435874328) (lf 1204243) (lf 1204243)) (node (lf 95119232770189) (lf 954862085505450036) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151174) (lf 1117024657439916144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248952545) (lf 7969714100451206758426) (lf 17248952545) (lf 17248952545))) (node (node (lf 48930482233353) (lf 100066027552796) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309015) (lf 14362001466) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034719) (lf 1130525562327777302) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309867) (lf 8191237178713918963774) (lf 3309867) (lf 3309867))) (node (node (lf 53328528777233) (lf 116559507521576) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 125359358771296) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 138004682637360) (lf 131407143297191) (lf 131407143297191)) (lf 3391851))) (node (node (node (lf 42334217805837) (lf 819749693805658136) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670245) (lf 8855392013067104190508) (lf 3288670245) (lf 3288670245)) (node (lf 16040714439) (lf 8412724221582542372950) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 7231979437793722482700) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190542357) (lf 116556688949272) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 1035926878798266420) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 1130512367248523272) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 7969732118148251156512) (lf 3383707) (lf 3383707))) (node (node (lf 10470252690) (lf 125354795368476) (lf 10470252690) (lf 10470252690)) (node (lf 3557105689) (lf 1117009263874179130) (lf 3557105689) (lf 3557105689)) (node (lf 1843297) (lf 1130493677161185312) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 1071978771601145944) (lf 3244351) (lf 3244351))) (node (node (lf 3422904355) (lf 954855486019764264) (lf 3422904355) (lf 3422904355)) (node (lf 15369674949) (lf 16643981418) (lf 15369674949) (lf 15369674949)) (node (lf 13282160193960349040680) (lf 138004682817606) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 8265105207707556298792) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 954875277229064268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355992207901063921706) (lf 134704670769240) (lf 13355992207901063921706) (lf 13355992207901063921706))) (node (node (lf 95118293049477) (lf 94564040146968) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112224777) (lf 94565114265644) (lf 57727112224777) (lf 57727112224777)) (node (lf 1843405) (lf 8855464093750886432854) (lf 1843405) (lf 1843405)) (node (lf 8523800663) (lf 1071975467965939724) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626131) (lf 1080981565829988376) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 100061598400566) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 138004682309640) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 7231979448788838760480) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 10470015004) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405189058061565992) (lf 7114276922) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1585320401323098144) (lf 855771898385514528) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3162439))) (node (node (node (lf 873787397950718084) (lf 85770966892568) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 92367433318440) (lf 125905692598437) (lf 125905692598437)) (node (lf 13356277897) (lf 8855446073854818779212) (lf 13356277897) (lf 13356277897)) (node (lf 15906676909) (lf 5682272789415183171592) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 1080962874132037656) (lf 1302673) (lf 1302673)) (node (lf 32438747504683) (lf 12080070708) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916691) (lf 136347495776346) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 7969849205141493235732) (lf 1007707) (lf 1007707))) (node (node (lf 10256777044238889312274) (lf 1117018059967332376) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 132503030849705) (lf 136351656640566) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232909905995) (lf 1130525561656688652) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211543) (lf 7969786163542802956324) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615890572) (lf 9150539909450900865052) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074909) (lf 13691076684) (lf 4094074909) (lf 4094074909)) (node (lf 15504007331) (lf 137999715991588) (lf 15504007331) (lf 15504007331)) (lf 3490135))) (node (node (node (lf 10000375941) (lf 756690501989793816) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794660253730) (lf 8855256905078282829868) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 113813212455107) (lf 8486466160781729382484) (lf 113813212455107) (lf 113813212455107)) (node (lf 1153054011731837104) (lf 7010510420318724866056) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3288604689) (lf 123151745237016) (lf 3288604689) (lf 3288604689)) (node (lf 59926672416811) (lf 8265060178308352278580) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311307415701) (lf 9150666049822886068324) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 7010501420816051503126) (lf 1941725) (lf 1941725))) (node (node (lf 2214797335) (lf 6641602571436743295004) (lf 2214797335) (lf 2214797335)) (node (lf 3557072917) (lf 9150593966940080570422) (lf 3557072917) (lf 3557072917)) (node (lf 6241755165) (lf 1130488178931875862) (lf 6241755165) (lf 6241755165)) (node (lf 3293473) (lf 855777394668585002) (lf 3293473) (lf 3293473))) (node (node (lf 10671579287) (lf 9150359772062875484200) (lf 10671579287) (lf 10671579287)) (node (lf 105015575691422) (lf 14362165334) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 1130514568553513002) (lf 1892455) (lf 1892455)) (lf 3375461))) (node (node (node (lf 1188972293469052932) (lf 11274616856) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1384489) (lf 11543756844) (lf 1384489) (lf 1384489)) (node (lf 5302214727) (lf 1035944469642133588) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 7969687071156861091852) (lf 2056403) (lf 2056403))) (node (node (lf 5570256915) (lf 112156226453528) (lf 5570256915) (lf 5570256915)) (node (lf 6936768500368374268044) (lf 1008905279020679220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609976631447) (lf 16846274677) (lf 122609976631447) (lf 122609976631447)) (node (lf 3219847) (lf 7969786158045244817434) (lf 3219847) (lf 3219847))) (node (node (lf 32437539397651) (lf 10469457948) (lf 32437539397651) (lf 32437539397651)) (node (lf 104465886920854) (lf 868410) (lf 104465886920854) (lf 104465886920854)) (node (lf 69825364418639) (lf 1130494776270176282) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 1071965575716585534) (lf 3211569) (lf 3211569))) (node (node (lf 123705863954589) (lf 126455112319016) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042021443) (lf 15033417824) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071983720075411622) (lf 999903578733396030) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408241)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 963862687690440744) (lf 55528357437477) (lf 55528357437477)) (node (lf 1468229559387799623) (lf 954875278302806092) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7315742797) (lf 138003608305758) (lf 7315742797) (lf 7315742797))) (node (node (lf 918828891648401540) (lf 94565113888792) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7046766601) (lf 1026915280154820652) (lf 7046766601) (lf 7046766601)) (node (lf 15101173905) (lf 1080981566769725526) (lf 15101173905) (lf 15101173905)) (node (lf 2039929) (lf 8191029990041315360788) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 125351037190168) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819226791) (lf 100062672142390) (lf 12819226791) (lf 12819226791)) (node (lf 123709622509781) (lf 720652914045222924) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260685) (lf 1071961175656742944) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663781805736280084) (lf 8412634117704157593628) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638576115755) (lf 125352782102586) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709890961569) (lf 1130522264463933472) (lf 123709890961569) (lf 123709890961569)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 116557292929048) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 6715425585324827770924) (lf 99517413499013) (lf 99517413499013)) (node (lf 1777861) (lf 8855464088253328293964) (lf 1777861) (lf 1777861)) (node (lf 132507192058031) (lf 8191029983444245594120) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433735) (lf 963870381587218456) (lf 1433735) (lf 1433735)) (node (lf 90067113590792198824411146) (lf 112162266251316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 1035951066711900256) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 7969885233938512265236) (lf 893021) (lf 893021))) (node (node (lf 118209782145171) (lf 126452293746712) (lf 118209782145171) (lf 118209782145171)) (node (lf 797232803100295312) (lf 954863182601158710) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 104576584825608357357961242) (lf 1130488178797658132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162395) (lf 8191210142822503530532) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 8412724189696705167388) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 14227816532) (lf 12684992669) (lf 12684992669)) (node (lf 57731139018789) (lf 1130507971215212582) (lf 57731139018789) (lf 57731139018789)) (lf 3473755))) (node (node (node (lf 13221666949) (lf 10469212184) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707747) (lf 94564040261676) (lf 100616656707747) (lf 100616656707747)) (node (lf 13826089154) (lf 1026937269984641108) (lf 13826089154) (lf 13826089154)) (node (lf 974947) (lf 7969786148149640167432) (lf 974947) (lf 974947))) (node (node (lf 1187981) (lf 8456192024) (lf 1187981) (lf 1187981)) (node (lf 33538393350181) (lf 7896161325630509187124) (lf 33538393350181) (lf 33538393350181)) (node (lf 9003002017000365523092) (lf 126452293779558) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975096895) (lf 855766399552307222) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5972893719) (lf 774704903854850076) (lf 5972893719) (lf 5972893719)) (node (lf 134153036538004) (lf 1035927978309894198) (lf 134153036538004) (lf 134153036538004)) (node (lf 14832804045) (lf 1130494776001740822) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 855780693203468336) (lf 3227943) (lf 3227943))) (node (node (lf 14966579351) (lf 7822239234749645635624) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 15033172058) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 138004682588202) (lf 57731273252903) (lf 57731273252903)) (lf 3506533))) (node (node (node (lf 756683911430455428) (lf 1008898681950502936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727112241189) (lf 8412634126500250615852) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695943) (lf 1117009263874359380) (lf 1695943) (lf 1695943)) (node (lf 958565) (lf 738667311682322444) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 963886874261880856) (lf 10403111059) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 8486511179185817124916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191327264458147414166) (lf 1130488177992351752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3285391) (lf 855768598575562778) (lf 3285391) (lf 3285391))) (node (node (lf 85231410240267290920763402) (lf 85769020981276) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104465886920854) (lf 112156226453562) (lf 104465886920854) (lf 104465886920854)) (node (lf 123710025162911) (lf 1130511268944838682) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178809) (lf 1071975471321382974) (lf 3178809) (lf 3178809))) (node (node (lf 1008894837821505680) (lf 11275321384) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295802051) (lf 136354743648356) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642343) (lf 138004682752062) (lf 66528037642343) (lf 66528037642343)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 9150593959243499175976) (lf 95119098552483) (lf 95119098552483)) (node (lf 14430101703) (lf 1008918473160212556) (lf 14430101703) (lf 14430101703)) (node (lf 7584194605) (lf 6051162634893771505672) (lf 7584194605) (lf 7584194605))) (node (node (lf 253963) (lf 98959939239960) (lf 253963) (lf 253963)) (node (lf 97318121808009) (lf 1035922479409578028) (lf 97318121808009) (lf 97318121808009)) (node (lf 1974417) (lf 123152416637018) (lf 1974417) (lf 1974417)) (node (lf 140754200461528) (lf 7969714097152671875092) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 954848892909928580) (lf 8456454168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1450033) (lf 116560447045686) (lf 1450033) (lf 1450033)) (node (lf 136904298930391) (lf 1130494775330652172) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244303) (lf 1071975469308117024) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397517) (lf 9150503880653881835548) (lf 88521223397517) (lf 88521223397517)) (node (lf 94905178124558541550665754) (lf 8456585274) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859683) (lf 138004682506272) (lf 1859683) (lf 1859683)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 12080701492) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 7822230229749414133804) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118760544960648) (lf 9150621000632472748108) (lf 118760544960648) (lf 118760544960648)) (node (lf 1080995317645164718) (lf 7969714090555602108424) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695919) (lf 100062672109592) (lf 1695919) (lf 1695919)) (node (lf 95669055742114) (lf 123157382692916) (lf 95669055742114) (lf 95669055742114)) (node (lf 102762974726248130400632900) (lf 9150666047623862812768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105595) (lf 1071975468502810644) (lf 2105595) (lf 2105595))) (node (node (lf 963870385950048390) (lf 131949851967512) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1080961228892078224) (lf 963870381855916086) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6241869909) (lf 1130494775867523092) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 7969849215037097885734) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 1026906485403975708) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705567) (lf 14227947604) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304034852) (lf 1130525563401519142) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3277151))) (node (node (node (lf 1237127) (lf 1035913683047514136) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 117659287601196) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124504285601153092) (lf 8412724220483030745172) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1007699) (lf 855758702970912776) (lf 1007699) (lf 1007699))) (node (node (lf 11879587985) (lf 737304) (lf 11879587985) (lf 11879587985)) (node (lf 90673421238059478307602444) (lf 8486457135990288580660) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232775720983) (lf 1117024657037197418) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884831944766) (lf 1071975468637028374) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 48929945329673) (lf 98966515908636) (lf 48929945329673) (lf 48929945329673)) (node (lf 1499191) (lf 1116992771602710582) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1130512368188047382) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 999895881279586352) (lf 3195179) (lf 3195179))) (node (node (lf 18144022470681) (lf 92365017006120) (lf 18144022470681) (lf 18144022470681)) (node (lf 15235326147) (lf 16107044954) (lf 15235326147) (lf 15235326147)) (node (lf 108203214755541699262988326) (lf 1130522265537675312) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457383))) (node (node (node (lf 614411) (lf 1116985074618007576) (lf 614411) (lf 614411)) (node (lf 2751782921) (lf 8265096202707324796972) (lf 2751782921) (lf 2751782921)) (node (lf 14966972619) (lf 1026938369496268886) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 7969786150348663422988) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 116555346771992) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 1026919678201331764) (lf 3288719399) (lf 3288719399)) (node (lf 999917328870719638) (lf 1130496974085505032) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3449251) (lf 972862188887408666) (lf 3449251) (lf 3449251))) (node (node (lf 87421711769747) (lf 117658213859356) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691323417) (lf 1008922871206674490) (lf 3691323417) (lf 3691323417)) (node (lf 123160269275294) (lf 1130525562596212762) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 130855172112454) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 8855355982071061905448) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 136354877866086) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227497) (lf 1130514570432561222) (lf 62129454227497) (lf 62129454227497)) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 9150611973642008690728) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023109831) (lf 1117004865827717196) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 5534689829625983565832) (lf 16175177957) (lf 16175177957))) (node (node (lf 647199) (lf 98962086723608) (lf 647199) (lf 647199)) (node (lf 92919873962120) (lf 1116987273641803820) (lf 92919873962120) (lf 92919873962120)) (node (lf 6107603027) (lf 125352782102618) (lf 6107603027) (lf 6107603027)) (node (lf 140754200461528) (lf 7969741118750436147220) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1237015) (lf 1117015860944044056) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 125356540198966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711950553) (lf 1130507969470382092) (lf 16711950553) (lf 16711950553)) (node (lf 3178773) (lf 747687705076613156) (lf 3178773) (lf 3178773))) (node (node (lf 8117288054694580748428) (lf 8412670146501176623132) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094124085) (lf 13690945612) (lf 4094124085) (lf 4094124085)) (node (lf 15504023779) (lf 1130507971080994852) (lf 15504023779) (lf 15504023779)) (lf 3539285))) (node (node (node (lf 9463472261) (lf 475147) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 8855247897879028072492) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 58829979623499) (lf 9150666036628746534988) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792527921200) (lf 6272631650169745866760) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 2214731789) (lf 475160) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (node (lf 121510599237843) (lf 1035953267077333092) (lf 121510599237843) (lf 121510599237843)) (node (lf 2105581) (lf 7969714098252183502870) (lf 2105581) (lf 2105581))) (node (node (lf 13745439023113) (lf 7822176177757792567324) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 1035927976699183158) (lf 1482805) (lf 1482805)) (node (lf 6510321741) (lf 1130512368053829652) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 792726999885283370) (lf 3178785) (lf 3178785))) (node (node (lf 10805829787) (lf 6715389554328785485864) (lf 10805829787) (lf 10805829787)) (node (lf 96114251522628260181950494) (lf 14362034262) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1099008066820260004) (lf 855777395541000234) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 85770362912792) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486285992611741450374) (lf 126455380754476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 9150593983432754987092) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 7010429357724455305228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 868376) (lf 1543675923) (lf 1543675923)) (node (lf 103915460059277) (lf 963869282344288308) (lf 103915460059277) (lf 103915460059277)) (node (lf 103367511432038939215151126) (lf 137997837049864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303889133792) (lf 7969732114849716273178) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 5972959257) (lf 7527091322972686172188) (lf 5972959257) (lf 5972959257)) (node (lf 3691307031) (lf 737338) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701911) (lf 137998776467478) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391789) (lf 882809987549134910) (lf 3391789) (lf 3391789))) (node (node (lf 10625473221738958618640) (lf 117659019165736) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161633475) (lf 126458870415456) (lf 14161633475) (lf 14161633475)) (node (lf 130857387704518) (lf 1130511271360757822) (lf 130857387704518) (lf 130857387704518)) (lf 3441003))) (node (node (node (lf 80999653353768227677749252) (lf 94561892663320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786647049) (lf 9150539918246993887276) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 8486511197877514797142) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 7969849200743446724620) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801155093) (lf 117653784674328) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 1116991671688314932) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603545) (lf 1130514566271811592) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178761) (lf 7969741125347505913888) (lf 3178761) (lf 3178761))) (node (node (lf 10604470418) (lf 126454307012636) (lf 10604470418) (lf 10604470418)) (node (lf 8120606761) (lf 117653784674362) (lf 8120606761) (lf 8120606761)) (node (lf 53332690051161) (lf 1130494776672829472) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277119) (lf 130856380072024) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 8265096200508301541416) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 1032298) (lf 14295801989) (lf 14295801989)) (node (lf 59930565173291) (lf 1130522267282505802) (lf 59930565173291) (lf 59930565173291)) (lf 3424633))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 1017906985415508131) (lf 963862686348263464) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1630279) (lf 8265096220299510841420) (lf 1630279) (lf 1630279)) (node (lf 109412288167125515646877738) (lf 118755511042136) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112711552966797) (lf 1008900880973791256) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670217) (lf 1116987273641672748) (lf 3288670217) (lf 3288670217)) (node (lf 1974477) (lf 1026938371241181270) (lf 1974477) (lf 1974477)) (node (lf 8523800631) (lf 5903633724897170210836) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670547) (lf 1117010363385823256) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 1008906378532044854) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 1130484879725854732) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 7969849211738563002400) (lf 3178765) (lf 3178765))) (node (node (lf 51129237069837) (lf 7822338307344378200092) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638710399027) (lf 136347495645242) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101321433) (lf 1130507970812559392) (lf 15101321433) (lf 15101321433)) (lf 3211591))) (node (node (node (lf 1089541) (lf 98965106622488) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 9150666016837537234984) (lf 99517145063557) (lf 99517145063557)) (node (lf 1777863) (lf 9150593979034708475980) (lf 1777863) (lf 1777863)) (node (lf 15906480301) (lf 5903633718300100444168) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 98964502642712) (lf 1433745) (lf 1433745)) (node (lf 58827026571307) (lf 954862082686664756) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430134467) (lf 136347898544218) (lf 14430134467) (lf 14430134467)) (node (lf 1007675) (lf 855765300040679444) (lf 1007675) (lf 1007675))) (node (node (lf 10256777044239291973655) (lf 125352782102552) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 97318390276241) (lf 12214845494) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232909905947) (lf 137998105378828) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 792723701350400036) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 954848891365916700) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 131955086458956) (lf 4094009373) (lf 4094009373)) (node (lf 1035953273856082082) (lf 138004682539044) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359067))) (node (node (node (lf 11074117765) (lf 774704900767711256) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192706764834) (lf 819749698637578284) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 113263389532354) (lf 8855401042256591503444) (lf 113263389532354) (lf 113263389532354)) (node (lf 974965) (lf 747672311913824264) (lf 974965) (lf 974965))) (node (node (lf 9731940489) (lf 125351036928024) (lf 9731940489) (lf 9731940489)) (node (lf 33538124898341) (lf 8486421107193269551156) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002018649834406084) (lf 1080989263351119972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941693) (lf 7969741119849947774998) (lf 1941693) (lf 1941693))) (node (node (lf 48930482233367) (lf 94568469331996) (lf 48930482233367) (lf 48930482233367)) (node (lf 93091568025196665124454420) (lf 1026920777712959542) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101305045) (lf 720658412006014998) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 1071961176327831594) (lf 3227941) (lf 3227941))) (node (node (lf 12819095707) (lf 98967321215016) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 131955757547606) (lf 1597507) (lf 1597507)) (node (lf 57731273482279) (lf 1130522265135022122) (lf 57731273482279) (lf 57731273482279)) (lf 3391845))) (node (node (node (lf 1188972293469110281) (lf 954855485616750616) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 26940786663461) (lf 7822338316140471222316) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 9150621005030519259220) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7010483400919983849484) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1026932871938015256) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 1035926877187555380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118211661586583) (lf 1130480481410842632) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227907) (lf 792718203792261146) (lf 3227907) (lf 3227907))) (node (node (lf 50029725442067) (lf 918820090991296540) (lf 50029725442067) (lf 50029725442067)) (node (lf 12752183462) (lf 16107044922) (lf 12752183462) (lf 12752183462)) (node (lf 105784551419033653416149022) (lf 1130496975293464602) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 7969903271426765963326) (lf 3244337) (lf 3244337))) (node (node (lf 123705863938193) (lf 11275157544) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042086981) (lf 126459138850916) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 1130525565012131902) (lf 62129454243941) (lf 62129454243941)) (lf 3441009)))) (node (node (node (node (lf 548899) (lf 3441021) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 1008898681950912552) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736550504854511682) (lf 8855392030659290234956) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742765) (lf 130856782831710) (lf 7315742765) (lf 7315742765))) (node (node (lf 918828892453732493) (lf 1080958476085461016) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318121824421) (lf 8855464070661142249516) (lf 97318121824421) (lf 97318121824421)) (node (lf 16174915729) (lf 1117010363788755030) (lf 16174915729) (lf 16174915729)) (node (lf 8121147497) (lf 7010456383720266088468) (lf 8121147497) (lf 8121147497))) (node (node (lf 117110136348821) (lf 126450683035672) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 1080963973643714614) (lf 16040452263) (lf 16040452263)) (node (lf 14564384981) (lf 720652914447876108) (lf 14564384981) (lf 14564384981)) (node (lf 3293453) (lf 7969876233336327274528) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663780156267462668) (lf 8486421093999130017820) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638576115739) (lf 126450951569466) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272225) (lf 999887086058979360) (lf 15101272225) (lf 15101272225)) (lf 3195211))) (node (node (node (lf 4630585349) (lf 810733703893778460) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 810742494819418156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613961) (lf 9150611993433217990732) (lf 1613961) (lf 1613961)) (node (lf 131957436235982) (lf 675614717875765256) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695879) (lf 1008906378532012056) (lf 1695879) (lf 1695879)) (node (lf 90068884478223274941366282) (lf 116560312827956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972369477) (lf 9150621011627589025888) (lf 48933972369477) (lf 48933972369477)) (node (lf 892989) (lf 7969903248337021779988) (lf 892989) (lf 892989))) (node (node (lf 118209782210711) (lf 131948912394264) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026328744) (lf 8265096208204882935862) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 104576584816600607743361050) (lf 720657312091734036) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195163) (lf 855774096133701668) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 9150593952646429409308) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 1130512369261789222) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490139))) (node (node (node (lf 13221798021) (lf 954848888546885656) (lf 13221798021) (lf 13221798021)) (node (lf 127004935774371) (lf 1116987273641410604) (lf 127004935774371) (lf 127004935774371)) (node (lf 1679437) (lf 116555346821204) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 792708308187611144) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 13690830872) (lf 10805715081) (lf 10805715081)) (node (lf 26941055082509) (lf 954862083089530932) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834291348) (lf 9150666050922397696102) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1720444884832141406) (lf 1071961174985654294) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 18143619751945) (lf 8412490002516081475612) (lf 18143619751945) (lf 18143619751945)) (node (lf 134152566636692) (lf 1080963973644107830) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832803997) (lf 1130496975025029142) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 1071964475265417264) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 819747498272145448) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 15301640282) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 1130507971886301232) (lf 56631493189671) (lf 56631493189671)) (lf 3359079))) (node (node (node (lf 106507) (lf 1035920280117379096) (lf 106507) (lf 106507)) (node (lf 3288670247) (lf 918828889097732140) (lf 3288670247) (lf 3288670247)) (node (lf 1827023) (lf 116556689129556) (lf 1827023) (lf 1827023)) (node (lf 958549) (lf 7969759128750899150860) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 116554273030168) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 8855446060660679245876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999917878962176150) (lf 1130491476527284232) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3293443) (lf 7969885237237047148570) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 1116978477548388380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691421737) (lf 1035940071326974010) (lf 3691421737) (lf 3691421737)) (node (lf 123160269340878) (lf 1130512368456482842) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277113) (lf 1071978769856315454) (lf 3277113) (lf 3277113))) (node (node (lf 123156108132496) (lf 7822338313941447966760) (lf 123156108132496) (lf 123156108132496)) (node (lf 15369543875) (lf 15301853284) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243881) (lf 1130514570298343492) (lf 62129454243881) (lf 62129454243881)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 1008898683964227624) (lf 99517145063587) (lf 99517145063587)) (node (lf 15503843527) (lf 1026932871938129996) (lf 15503843527) (lf 15503843527)) (node (lf 7315693645) (lf 6272523563778688778248) (lf 7315693645) (lf 7315693645))) (node (node (lf 385035) (lf 12080021528) (lf 385035) (lf 385035)) (node (lf 792726454291169416) (lf 9150620983040286703660) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080987069697327248) (lf 1117015860944044122) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 17181909236) (lf 8191075026037589147668) (lf 17181909236) (lf 17181909236))) (node (node (lf 954862087519248530) (lf 1026943867054456856) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 62125695672361) (lf 117659958689846) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885015) (lf 1130496974353940492) (lf 16711885015) (lf 16711885015)) (node (lf 3260687) (lf 130852621975584) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 918820094346887196) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550600218) (lf 1117024657037197370) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6913040483) (lf 1130494776941264932) (lf 6913040483) (lf 6913040483)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 954862086109429812) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 810742496966901804) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1035940072937799756) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 8191075019440519381000) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 927837191354318982) (lf 1080963973643681816) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11678351531) (lf 125356405981236) (lf 11678351531) (lf 11678351531)) (node (lf 102762974726248130400632852) (lf 1117015861346893920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056429) (lf 130851816669204) (lf 2056429) (lf 2056429))) (node (node (lf 963870386419851398) (lf 136347898544152) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3959857203) (lf 8486466144289054965814) (lf 3959857203) (lf 3959857203)) (node (lf 6241869901) (lf 1130496974890811412) (lf 6241869901) (lf 6241869901)) (node (lf 3440925) (lf 855775195645329446) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 1116978477548781596) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 131955623329876) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 130307497681093) (lf 137999850209318) (lf 130307497681093) (lf 130307497681093)) (lf 3318163))) (node (node (node (lf 1368199) (lf 85769020735512) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 11543461932) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980293) (lf 8486511196778003169364) (lf 13758980293) (lf 13758980293)) (node (lf 811091) (lf 1071961174046130184) (lf 811091) (lf 811091))) (node (node (lf 1319057) (lf 15033171992) (lf 1319057) (lf 1319057)) (node (lf 97318390292645) (lf 8855392017465150701620) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 131949851967594) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018097) (lf 130851950886934) (lf 17249018097) (lf 17249018097))) (node (node (lf 5972893717) (lf 810733700873879580) (lf 5972893717) (lf 5972893717)) (node (lf 4228309043) (lf 13690830906) (lf 4228309043) (lf 4228309043)) (node (lf 53332690034767) (lf 1130514567211335702) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244331) (lf 130853695717424) (lf 3244331) (lf 3244331))) (node (node (lf 18143888220177) (lf 1116985074618155048) (lf 18143888220177) (lf 18143888220177)) (node (lf 13624729795) (lf 16643981402) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 1130525564072607792) (lf 131407143526567) (lf 131407143526567)) (lf 3178857))) (node (node (node (lf 1155085) (lf 92367432777752) (lf 1155085) (lf 1155085)) (node (lf 7046766631) (lf 8412670155297269645356) (lf 7046766631) (lf 7046766631)) (node (lf 16040714443) (lf 1035945568885227606) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 792710507210866700) (lf 2007253) (lf 2007253))) (node (node (lf 15944596496403) (lf 1080980466318344216) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228259887) (lf 1035926877456089140) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 1130500272620437512) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 1071975468905463834) (lf 3482023) (lf 3482023))) (node (node (lf 86871888846994) (lf 10469720092) (lf 86871888846994) (lf 86871888846994)) (node (lf 8120623145) (lf 1026937269984591930) (lf 8120623145) (lf 8120623145)) (node (lf 1008928926440472734) (lf 137999044902938) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3506491) (lf 1071975472126689354) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 9150503887250951602216) (lf 2885984291) (lf 2885984291)) (node (lf 14295867589) (lf 15436071014) (lf 14295867589) (lf 14295867589)) (node (lf 66527500738601) (lf 1130525565549002822) (lf 66527500738601) (lf 66527500738601)) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 8855473075661373751336) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 8412724216084984234060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177933) (lf 5903624711100845686792) (lf 16175177933) (lf 16175177933))) (node (node (lf 647215) (lf 1008905279020367896) (lf 647215) (lf 647215)) (node (lf 96768366002312) (lf 9150666019036560490540) (lf 96768366002312) (lf 96768366002312)) (node (lf 6107619411) (lf 126450951569498) (lf 6107619411) (lf 6107619411)) (node (lf 2056315) (lf 7969759133148945661972) (lf 2056315) (lf 2056315))) (node (node (lf 47832447000599) (lf 123153758814232) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124826914795094032) (lf 126456051843126) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1117015867454570708) (lf 882782501033508876) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195157) (lf 7969759141945038684196) (lf 3195157) (lf 3195157))) (node (node (lf 8117414157133615939732) (lf 8486457122796149047324) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124077) (lf 123158993305676) (lf 4094124077) (lf 4094124077)) (node (lf 15369789635) (lf 1130511269615927332) (lf 15369789635) (lf 15369789635)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 9060433978) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1117004866230616140) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194349) (lf 6493992579054663139336) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288473613) (lf 116553870163992) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 136351522422836) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 1080989262411546724) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105565) (lf 8191075027137100775446) (lf 2105565) (lf 2105565))) (node (node (lf 1677910037) (lf 7895963154052764991516) (lf 1677910037) (lf 1677910037)) (node (lf 3557187605) (lf 100062672404534) (lf 3557187605) (lf 3557187605)) (node (lf 6510321693) (lf 1130514567077117972) (lf 6510321693) (lf 6510321693)) (node (lf 3211553) (lf 1071953479746322474) (lf 3211553) (lf 3211553))) (node (node (lf 10805829783) (lf 94569274638376) (lf 10805829783) (lf 10805829783)) (node (lf 12819284142) (lf 123159664394326) (lf 12819284142) (lf 12819284142)) (node (lf 1099004218327990436) (lf 1130507971483648042) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145))) (node (node (node (lf 9740061028098951421956) (lf 774711497837576216) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8486322021408760414342) (lf 11543593004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758931085) (lf 1008922873220038740) (lf 13758931085) (lf 13758931085)) (node (lf 2056437) (lf 7969660049559096819724) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 16107044888) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 8265105214304626065460) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441748119) (lf 137999045009434) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 7969741122048971030554) (lf 3162371) (lf 3162371))) (node (node (lf 5972893705) (lf 7822239228152575868956) (lf 5972893705) (lf 5972893705)) (node (lf 34638307680295) (lf 15033172026) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825364451415) (lf 138004682424342) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 1071964476204941374) (lf 3457325) (lf 3457325))) (node (node (lf 87046200935750735069642768) (lf 11275026472) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 15033253984) (lf 15235375299) (lf 15235375299)) (node (lf 130857387704486) (lf 1130512370872401982) (lf 130857387704486) (lf 130857387704486)) (lf 3457387))) (node (node (node (lf 81000833945388945089052676) (lf 11543085080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727649128485) (lf 963864884297777196) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695949) (lf 8855446079352376918102) (lf 1695949) (lf 1695949)) (node (lf 8121147479) (lf 855760901994168332) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 1008923970718318616) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 1080962875072053300) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769431) (lf 1130522262853320712) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 765699904562872352) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 10469851164) (lf 1286173) (lf 1286173)) (node (lf 8120606745) (lf 123151745499194) (lf 8120606745) (lf 8120606745)) (node (lf 53332690018337) (lf 1130496975696117792) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 130856782725214) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 8855392010868080934952) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 136355548954736) (lf 15369543813) (lf 15369543813)) (node (lf 59930564976683) (lf 1130525565817438282) (lf 59930564976683) (lf 59930564976683)) (lf 3449251))))) (node (node (node (node (node (lf 286731) (lf 3375485) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 8855401018067335692328) (lf 1351717) (lf 1351717)) (node (lf 1468220762757849154) (lf 8412670172889455689804) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 7584194667) (lf 138003205652568) (lf 7584194667) (lf 7584194667))) (node (node (lf 774704907479523460) (lf 1026915279751708696) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7046832169) (lf 1008900881645305900) (lf 7046832169) (lf 7046832169)) (node (lf 1679505) (lf 9150621006130030886998) (lf 1679505) (lf 1679505)) (node (lf 7986798679) (lf 7010438369321756573716) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 117656200593432) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 1026920777309962294) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865689) (lf 1130485979237498892) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 8191210140623480274976) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 918820091930968092) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638710399019) (lf 8456454202) (lf 34638710399019) (lf 34638710399019)) (node (lf 123710025179297) (lf 1130512368859136032) (lf 123710025179297) (lf 123710025179297)) (lf 3227975))) (node (node (node (lf 872488965) (lf 1105944) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 1080956278002286632) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630345) (lf 8486529206778466173004) (lf 1630345) (lf 1630345)) (node (lf 1080994217999302828) (lf 7010438362724686807048) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695889) (lf 12214255640) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 1035926877187293236) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 9150612004428334268512) (lf 14430134419) (lf 14430134419)) (node (lf 1007709) (lf 1071961174851436564) (lf 1007709) (lf 1007709))) (node (node (lf 10256777044239291965458) (lf 126450951569432) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 132503030833321) (lf 8265060179407863906358) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232909840411) (lf 138004682342412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 1071953479343669284) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 1026906483659063324) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 136353133035596) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 1130496976098770982) (lf 1876069) (lf 1876069)) (lf 3391835))) (node (node (node (lf 13221601413) (lf 819740897712504856) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109426215) (lf 11543199788) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 13826097355) (lf 9150548947436481200212) (lf 13826097355) (lf 13826097355)) (node (lf 958547) (lf 6494019600652427411464) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 126450682773528) (lf 10805715085) (lf 10805715085)) (node (lf 24741897609229) (lf 918833287144243252) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 1117018060370149476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1810621) (lf 7969849206241004863510) (lf 1810621) (lf 1810621))) (node (node (lf 1677910025) (lf 7822194192156302082076) (lf 1677910025) (lf 1677910025)) (node (lf 103915996881045) (lf 9150611981338590085174) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305037) (lf 1130491477466808342) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 1071975469979205674) (lf 3162407) (lf 3162407))) (node (node (lf 14966579355) (lf 819747495050919976) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 136353804124246) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127239) (lf 1130525563669954602) (lf 65427989127239) (lf 65427989127239)) (lf 3424613))) (node (node (node (lf 11342520453) (lf 963862685005709336) (lf 11342520453) (lf 11342520453)) (node (lf 2751782949) (lf 918828888023990316) (lf 2751782949) (lf 2751782949)) (node (lf 6375989319) (lf 1035944470984310868) (lf 6375989319) (lf 6375989319)) (node (lf 137455329886418) (lf 7969714092754625363980) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 10403094675) (lf 1080976068271767576) (lf 10403094675) (lf 10403094675)) (node (lf 8707655931444491223180) (lf 1080962874132348980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609976533143) (lf 1130484879457419272) (lf 122609976533143) (lf 122609976533143)) (node (lf 3252619) (lf 7969849208440028119066) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 954848888547131420) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752183446) (lf 16643981370) (lf 12752183446) (lf 12752183446)) (node (lf 105785658228184424664121374) (lf 1130500273828397082) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424565) (lf 8191327250706466537534) (lf 3424565) (lf 3424565))) (node (node (lf 88521290514576) (lf 131952670539816) (lf 88521290514576) (lf 88521290514576)) (node (lf 11953940561512599404548) (lf 15301689444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500755045) (lf 138001460822078) (lf 66527500755045) (lf 66527500755045)) (lf 3457393)))) (node (node (node (node (lf 9518817198302440800260) (lf 3473789) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 55528894341157) (lf 1080956277062582312) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036163) (lf 9150539935839179931724) (lf 14430036163) (lf 14430036163)) (node (lf 7584194661) (lf 138004683014238) (lf 7584194661) (lf 7584194661))) (node (node (lf 918828892453707908) (lf 1116987273641295896) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 92919941079177) (lf 9150611975841031946284) (lf 92919941079177) (lf 92919941079177)) (node (lf 1974497) (lf 1026943867054456922) (lf 1974497) (lf 1974497)) (node (lf 8121032793) (lf 7969687075554907602964) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136283269) (lf 7114276888) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040583343) (lf 100064014319670) (lf 16040583343) (lf 16040583343)) (node (lf 136903762043093) (lf 1130491476795719692) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162383) (lf 7969903254934091546656) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663781805736230924) (lf 918820093004709916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 34638576050203) (lf 1117019159478976570) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345441441) (lf 1130525562998865952) (lf 141302345441441) (lf 141302345441441)) (lf 3260747))) (node (node (node (lf 1409392645) (lf 954848891969896476) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 98967589650476) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564237449) (lf 1035940071595622476) (lf 14564237449) (lf 14564237449)) (node (lf 131957436235950) (lf 7969687068957837836296) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1433759) (lf 1026920777309929496) (lf 1433759) (lf 1433759)) (node (lf 90068884532267570048622602) (lf 117659824472116) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 46734814781461) (lf 1035951068054077536) (lf 46734814781461) (lf 46734814781461)) (node (lf 761917) (lf 8191327227616722354196) (lf 761917) (lf 761917))) (node (node (lf 819742003734659206) (lf 136347495776280) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1080961229026328720) (lf 8412670160794827784246) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1810525) (lf 1130491477332590612) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 1071961175925178404) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 1026906484061798428) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705591) (lf 125358553464916) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280612) (lf 1130514568285077542) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539291))) (node (node (node (lf 7231862348606289805445) (lf 1008892084880637976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 112161729380396) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336231399437) (lf 1117009263874228308) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 7969849198544423469064) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 14227767320) (lf 11879456905) (lf 11879456905)) (node (lf 90673421238059478307651620) (lf 8265096207105371308084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761367) (lf 1080990362862747750) (lf 1761367) (lf 1761367)) (node (lf 1720444884832141374) (lf 8191327228716233981974) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214797333) (lf 774704904928591900) (lf 2214797333) (lf 2214797333)) (node (lf 1098981675319459988) (lf 100064014712886) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14832738461) (lf 1130500273559961622) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 1071967773800349744) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843104918) (lf 11274764328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 15435874394) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238713586335814) (lf 1130512369932877872) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3408231))) (node (node (node (lf 221195) (lf 92366090600472) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 8855355984270085161004) (lf 26940786663433) (lf 26940786663433)) (node (lf 1958095) (lf 9150666041026793046100) (lf 1958095) (lf 1958095)) (node (lf 958517) (lf 765688909446594572) (lf 958517) (lf 958517))) (node (node (lf 14161240211) (lf 1008922871206674456) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 9150593965840568942644) (lf 1433647) (lf 1433647)) (node (lf 972895731106496662) (lf 1130493675550572552) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3318163) (lf 7969903251635556663322) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897477251082) (lf 112160655638556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3691421721) (lf 112157300195386) (lf 3691421721) (lf 3691421721)) (node (lf 1008928926440472734) (lf 1130514567479771162) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359035) (lf 130854635241534) (lf 3359035) (lf 3359035))) (node (node (lf 123156108116112) (lf 7896125290236420390952) (lf 123156108116112) (lf 123156108116112)) (node (lf 117111747289283) (lf 15435907174) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500754985) (lf 1130525565414785092) (lf 66527500754985) (lf 66527500754985)) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 8486529186987256873000) (lf 125905424130211) (lf 125905424130211)) (node (lf 15503909063) (lf 112157300310092) (lf 15503909063) (lf 15503909063)) (node (lf 7315693613) (lf 6493884492663606050824) (lf 7315693613) (lf 7315693613))) (node (node (lf 647179) (lf 954862082686615576) (lf 647179) (lf 647179)) (node (lf 96768366002340) (lf 1035922480751755308) (lf 96768366002340) (lf 96768366002340)) (node (lf 1728595) (lf 123153758814298) (lf 1728595) (lf 1728595)) (node (lf 140754200461528) (lf 1071944682176774164) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 954862087049461892) (lf 1035951066443415576) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11215841098488869093392) (lf 12214550582) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101272277) (lf 1130500272888872972) (lf 15101272277) (lf 15101272277)) (node (lf 3293455) (lf 6494001601647080685604) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 954848888949997596) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178115550791936065562) (lf 136347898544186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 7181475939) (lf 1130496975964553252) (lf 7181475939) (lf 7181475939)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 8486313016404165951532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 50033081294923) (lf 1080976068272013388) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 720650714149552136) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 1116992771199516696) (lf 1187857) (lf 1187857)) (node (lf 11544125602) (lf 126455917625396) (lf 11544125602) (lf 11544125602)) (node (lf 102762974726246480931749908) (lf 8855473108646722584676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056413) (lf 7969687076654419230742) (lf 2056413) (lf 2056413))) (node (node (lf 7896026205551422750854) (lf 92369446043676) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 9150548930943806783542) (lf 3959873587) (lf 3959873587)) (node (lf 6241869853) (lf 1130500273425743892) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 7010555475006696325162) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 85770363551772) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070832476190) (lf 136353669906516) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 125909316706469) (lf 138004682555430) (lf 125909316706469) (lf 125909316706469)) (lf 3375457))) (node (node (node (lf 1630343) (lf 1080949679992307736) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 123156845821996) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906480331) (lf 1008922871877861460) (lf 15906480331) (lf 15906480331)) (node (lf 811059) (lf 8191327221019652587528) (lf 811059) (lf 811059))) (node (node (lf 1450129) (lf 15301640216) (lf 1450129) (lf 1450129)) (node (lf 97318390292621) (lf 9150539922645040398388) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 136347898544234) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018081) (lf 7010483408616565243930) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214797321) (lf 8855247889082935050268) (lf 2214797321) (lf 2214797321)) (node (lf 4228309031) (lf 14227767354) (lf 4228309031) (lf 4228309031)) (node (lf 69825498701915) (lf 1130522263792844822) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 7969876249829001691198) (lf 3260715) (lf 3260715))) (node (node (lf 53328528777241) (lf 112161460944936) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 1032282) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 138000521297968) (lf 127008828350631) (lf 127008828350631)) (lf 3359083))) (node (node (node (lf 24740152582149) (lf 810742494416699416) (lf 24740152582149) (lf 24740152582149)) (node (lf 57727112241161) (lf 954857686116761644) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972615) (lf 1117010363385856086) (lf 14966972615) (lf 14966972615)) (node (lf 2007221) (lf 1071953477733056524) (lf 2007221) (lf 2007221))) (node (node (lf 29139004497941) (lf 1117009263874179096) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 8855473082258443518004) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 1130507969201946632) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 6272631663363885400096) (lf 3514795) (lf 3514795))) (node (node (lf 10604478619) (lf 123155772080156) (lf 10604478619) (lf 10604478619)) (node (lf 8120623129) (lf 116555346772026) (lf 8120623129) (lf 8120623129)) (node (lf 122609909481630) (lf 138004682457114) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522875) (lf 999917871512141912) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 7896161319033439420456) (lf 2886000675) (lf 2886000675)) (node (lf 15369609413) (lf 16107044970) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642281) (lf 138001997692998) (lf 66528037642281) (lf 66528037642281)) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 9150620980841263448104) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630405) (lf 8486511192379956658252) (lf 1630405) (lf 1630405)) (node (lf 16175177901) (lf 7010429355525432049672) (lf 16175177901) (lf 16175177901))) (node (node (lf 9961593105864873607178) (lf 1035926877187244056) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 96768365985928) (lf 1116987274044571692) (lf 96768365985928) (lf 96768365985928)) (node (lf 14430150867) (lf 1117019159478976602) (lf 14430150867) (lf 14430150867)) (node (lf 1040507) (lf 7969786154746709934100) (lf 1040507) (lf 1040507))) (node (node (lf 10256632915856673923090) (lf 125351439925272) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 97318524526761) (lf 12214681654) (lf 97318524526761) (lf 97318524526761)) (node (lf 52233044189259) (lf 1130512367516958732) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227925) (lf 765702103586127908) (lf 3227925) (lf 3227925))) (node (node (lf 8117414157133615939724) (lf 954848890023739420) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094124061) (lf 125358016593996) (lf 4094124061) (lf 4094124061)) (node (lf 15369789603) (lf 1130512369127571492) (lf 15369789603) (lf 15369789603)) (lf 3408215))) (node (node (node (lf 11074084997) (lf 16644104312) (lf 11074084997) (lf 11074084997)) (node (lf 56627600613411) (lf 8412535047308448284716) (lf 56627600613411) (lf 56627600613411)) (node (lf 58829979607107) (lf 963886874530332756) (lf 58829979607107) (lf 58829979607107)) (node (lf 17248952559) (lf 738665112659066888) (lf 17248952559) (lf 17248952559))) (node (node (lf 2214731785) (lf 117653516009496) (lf 2214731785) (lf 2214731785)) (node (lf 33538393350187) (lf 12080627764) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311307530389) (lf 1117018059967381604) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105533) (lf 720658410730946582) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346069) (lf 756690505345335324) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074917) (lf 100064014581814) (lf 4094074917) (lf 4094074917)) (node (lf 6241820749) (lf 1130525562193559572) (lf 6241820749) (lf 6241820749)) (node (lf 3244321) (lf 7969849217236121141290) (lf 3244321) (lf 3244321))) (node (node (lf 12819112095) (lf 7527046293573482151976) (lf 12819112095) (lf 12819112095)) (node (lf 12819284126) (lf 125358687682646) (lf 12819284126) (lf 12819284126)) (node (lf 9003074083391570215076) (lf 1130511270018580522) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795))) (node (node (node (lf 1188963496839159812) (lf 819747494782369816) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 8486322024707362447494) (lf 131952938975276) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8707854107422429315212) (lf 1026937270387376212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 7010456379322219577356) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 16643981336) (lf 1812127763) (lf 1812127763)) (node (lf 103915728511117) (lf 9150548929844295155764) (lf 103915728511117) (lf 103915728511117)) (node (lf 122610110881991) (lf 138000521404464) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 7969759136447480545306) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 8264961085922410414108) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 15301640250) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 1130491477735243802) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522861) (lf 7969885257028256448574) (lf 3522861) (lf 3522861))) (node (node (lf 10625756950164884652048) (lf 123156577386536) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 131956428636256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008761233574) (lf 1130514569895690302) (lf 127008761233574) (lf 127008761233574)) (lf 3285391))) (node (node (node (lf 81000834017446539126980612) (lf 918828887084204056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751766537) (lf 963864885371519020) (lf 2751766537) (lf 2751766537)) (node (lf 1843407) (lf 9150593984532266614870) (lf 1843407) (lf 1843407)) (node (lf 8121147447) (lf 1071961174314565644) (lf 8121147447) (lf 8121147447))) (node (node (lf 83417800140907063963435012) (lf 1026938369496236056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 12214288438) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348761) (lf 1130525561388253192) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 7969786161343779700768) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 131951865233436) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120508441) (lf 125351037190202) (lf 8120508441) (lf 8120508441)) (node (lf 1585320401457348696) (lf 1130500274231050272) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 15235063971) (lf 9150539916047970631720) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 16107159664) (lf 125908377247941) (lf 125908377247941)) (node (lf 58830516477995) (lf 138002266128458) (lf 58830516477995) (lf 58830516477995)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p33308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x340c01d808b089a116422e8e011be2149c398c3c902da110439887df0f1d1bbe06f807109c2027c15182a5172605ac5c1872b0aae1b7c39d81dc89c3037c53f43e380e20bc40619022877f364c1df902502fa05dc6bb83c1014a40221dfc1011b960ef41f183611b6e0bdc0fb83531b26404c7fa8071029e056c0ab8d411c12340c01e80e50262138470790051ff20efc035809f04c61bbc38b50259ff204046e583bd07c60d846db82f703ee0d4c6c99013077e40941e083011bb14096136824103b61d1c401873aa047076c04f902192961cea1dfcd931fea02ec05f80c31a4e340c6ec803b06020efa1f1c3e30779407e18583c0a00312140454ff580a601541b4900095031b7c37d805c94ff1c3c38887130dbe1b8c373873b0e5a1c940ee816d0aa6048253ec1c502f52926072812e946b1bfc032494984821c7e39387df0e991bae08f805d06331c8440186fa8123024418c83c08123024438f894886330c6418583011b6e09b46ec431986322952048c0910cc6028c0e681c9038a06fc7078d5d1aee037c3758e0108e237e427984d714f90c6618c8a62945b0da41de49498cc607340e481c51c1e35746bb85271c0211c46fc84f309ae2a021dfc0b508fa022a1c4c459088d0c661c4871f01220efc52c83bd07820d4c1b080b305de0c041838db7202237646e581f7048235dc03887470e921d2c36f86e30dce1d843a98713055a182418c8e0f200a149c04f8e01017a111c22c8d26863336dc33085510aee139c6fc85e314b60c6434085cb1f950e2638f80911aba0e2470783c101660c1c2bb8dcb099e252406c80df1fe90e266ae871f012215741c485271aee05ec08080d91b9625261de83c106a60bbc18581271b6e1be639481f70ddf0904377874e871315742a8871f077e2964671869d0cc63804238810109e6372c5248a7f0b2e182430087d70df2201c1c48d7702f6007c22587d981660f021c4c6090a420e24358471f8d721adc33180a3016207340e481c5037e383c6bb8d930aba149c8048e0108e2111c279894908b2067a36ec47109e50f8e1e0834f86160da211dc8190467202c3ec413f8e9e027c377871682030c1c15a40999f52383a048c0992026364c0488d77035e357402981a5077e2964131813f020204bc1b08db704ce09cc6d28d0300923fc2080c2630d721974080834b041308cc009823a82031ae432e8100827f098c0d78d5d0d721974008801d01ca08d4080cda5069e083451a8169145902468098d93034a024c04883bf14b205dc0bd819102fa064c008801d01b203ac6a08d271aba00bc03d87050e121b7c37386dd0e3e026413182351b4a083410480ff0202003c09f813b07c63824681842f1be102660d280990781404e0d281a70352404a80ec1f70481026604c809106160c041838db71bb2372c0fb901b877a40661a98241202f1d1c36f8761062d40560db81b3202735746bb901181d605ea807c317201b027c805c7611297200c38746eb9aee364c804900500de1ae435b8527129605b40cf819d0e62010c04586eb089a1e3c22083c908ba37c2804c17d02fe06046a08d27200f010c043500588ce1194801cdf908e23802800c0a901560f0a7ffc0a3014a0f0a7fec1fb04b13fee359865d0d291f9e02a830b03f6096a37ac6f50fcd3fe605283c09fef19e43678f8b9f161a421dfc3bf0d6a198432e842b0b712a163308ff6877f0efc5424ff784a617727fac17b1aed2a1635a86b30cc219742dc869307ee0fb454d8a8514e2112421d8e008de7205440d86f90de61f843e8863b04da17427f9ca5109f2294a7f8c0cd00d50efe704868f1c210ef61df80af07793fbe187863501620f027f6c46f0c693fae33a83f50a961312287c6750a1e1a5a7f4c2030ccd3f9e33885190d251bde37b88009fcb14f40eb85809fc7059c0c54fe18cf23ef27efc67706953f760e683c1016615d27edcfbb00453f662c0866d09321eec3cb84b49faf1a143684fbd8d3e1b423b3c6b11f7a1d9a3f7c7ef0cb51cd639a87978ffa1e5a7eac6710d293f4e3d687bf0ee91e9640b87a489b313643c9879d902e1e727e8c7fd0ecd3f3e00e801f0b493f3634484ff023a136a7e5c69f0d9a18e440a88170fc13f262bf87fb0ffa1eea7e3c051019e0a4c0354fad87aa3eb2238c47107aa112a618c0e50221309e6138c310bca17c46194c319876179c6184c27985a30ac2f58c269f8b1d1c40187609f871f7c3934fc18cd616cc7dfc6b10f8e3ef63fe880c9f7707fc3334fb988e6112a7dbc0cd037a079a7dac0e909513ece33284ec8d373ea47d541ef81ca044a0f4c1ef014607a228dc51b0d353ec6338869a9f5f034c1974fad88e211127d5ccfb0a4e33fa7d2c677044e1702275c41f09d515c61e78fa48adb15c4058856c9f5307042c48fa788da15ca7d2c45508d211127d1c22f043a008a2a7c54f07561b227d0c54f0d913e7e29a86a30876182c2948f9d8d621e947cdc817100d3e6618482b4856708041594f978ff21f1640587c48ebb1ac43ae87e9101d151e2a386c89f2b1a8c2af86cc9f271a8c29a843b0a59197e32f810906953e46298852a9f1f03a4077819c9f1b11fc24880b49f171fdc7c4c81710293e1e1d28a5e9f0b128425180229f07080418282609f0314c43518553093a14a27bfc9db09fa277a348c6690d21) (ReplayFast.packedGroup 6 0x37ca859c03d214d42362338465211942c613d8d94a15f031483350ad8146401a855d0ab215a34140bf8d08a15b061c0c08d2aa15734bc6af81831a1d42a669881391a91429e02890a581a201aa840d0811a86069c6a350a3823e037c06d8d2aa1270ab404f8a7f0ea541fe849907f1a294286062806aa13f11c48438d53004e050402e509d9b8611c46e0509b888e421c226802700f942666a68d3519e6425e09d811ea12b030405e8ce499df09941378ceea1270b341608d96a1231cfc847c7f50dfd41f6137907ca11b36bc2388daca117027c81a8126a113133c26b85771b651dbe40b876ea10f11c422384591a3d421606180c119d9420e24181eca10306a40d78d5e8637410c18d507f857a344283ec02900b940360df836907853e6e806831a8fd7196c3588f9b0fd541ee83b86d0a0f319a47f090778d623e6c40a50759f121f0a839c0cb20e30114043506f84260a5a3a4c07103ee41641568749100a1d4a819d0330e95413e23b904ea0db069c0c0809f00fa41ae38788030e0941a6023808aa0cf00ec04346f18d721adc01d803d03410e2623483888dcf1e2c04f86f10e311b7e04f870f0e261b7c37386fb0f0e40ae8158060a0cb027c204871320c71fd43c3506183920f0282fc2d9056941766e4868f1b89416e0f882b8a0b307dc12150578796135c2065055803a0ae2829c307057141465428d7ea09f139c2bb504d9ba211c46e7504b9f5235fa824cd6d08e235ba823c0c1050a051c04f870f0e261b7c37386fb0e4a411602e8001023d410e4028762a08306fc1e0503f807a01aa81ec469016940ee81a809ea0731fd439250378186403a81ac72520671fd43895031850a0a1c680502f835e06cc6ac502b800a1022809c06f00e235920cbc197200d1dae1a1813d07030e0408f876b14fb200c390494b807601aa395c17d02fe021c0218d30855300ac05f814100ba027c04cc94b0df5024635c86b501220264395830b05520b94371c20105710aa61de8091055202646d282d71b9607d4395835306c235743c78d932026050c53e811f0e461b8c3708071204a40ac01c802b1be210b4681502b801e0f142248e0107920f2c6f8841f1bf140960fa807108ba11646f88e0100720f24007501b8b86103280ac1c5078129f606c80df14fa35da395c0991b4a36dc133809901221ae435a872b034a404c6c9878f05ca0c1c1e0472b8e56376437781c914591cae04c8da51b6e07cc7fc80910d721ad4331831305ca0c1c15c8019003a29f46bb806f202a1cac06180c11b26340c0df8fa908620f0c05a836908d613a40985015860e0ae400c8ff908c2401405a81cd1c1d1cae179809f0e261b9c1de874b06a6090204cc2a901220b6416e8dcb1bb201c41788099034a07340df8e0f1b264014061809f0e261b9c3a5872b1b6e09b480e89b786a60ef2395c099034a0aa404882d91b9601c416e8dd905e207347079005039235740df8d930186027c38986e70e4a1c3c36f8761038a35dc06f80af01520aec0fd831704c609641a98143023d026680f872b1a0636dc04c89b71b25026604c8ff902fa079a5c9d025201d1cae04c817d1ff2079c0288db70e56364a3ecc1af023d02661de83530552024416e8dd90132340c5c98d9305b2372c1788ff907820c2c6db826f203a1d1c36f87d8950b064c0bb47d9850a030437d81e7032e3504014815100b902661de82a901220b746ec80451726364c80d8db704da0b646e581f700a20bc40388ff905761ad4359865d06a60da480882411aee01ac3a482230dc6384434a8643150a1cb43a982ad0fb23edc0cb80851a82111c61380dd1c0210ec0b690150131406e0288ff90cc20c2c0fd828f016a096c80cc4150bb52e4e1e080ab061636dc5c9872b1a052e4e1e0830b1b6e26de1de82a901220b746ec826f05b2372c0fb80c305e20aec80c472b8552024416c8dcb03ee0b746ec80c305e201147fc82bb00d6098c80d44e180a201aa154cd270122409c3c78d9301760c0403686b90d6e1ad43958dcb05d62e4c81780a9039a07240e28e0f1aba35dc0cf81810552050409c902a8553037c802901309c2027c17b8db7051a09641a9811f0e421c8c36f86e30e761cb40ee816d02d6155c15489b6a05f0244816c6ef204d40ae6a08d0300923f1a5c9c091204e0c041e08d270122409c3c78d93003a29f46bb81810e56372c35c86b505d607ec6db82f7004202ec809806d016207340e4844b1c1e3574700900501be149c5c95029900a1cb2395cd270122409c3c78d930176404c180806d05760b5415c8da5003a00840188a7d1aee060403d87050dbe1cac1e080b1039a07242258e0f1aba380406f852702d9409e35c86b505d20bb418383be9ff3028c7fc473185da0efe0fe82b8812304046e58091077e1e3c6ec82c11a4e031c0808dcb077e1e3c6ec80910582349c15e8da5008a021c0c98d7702fa1cc2812d00501311cc604881011b960efc3c78dd90582349c15e8da5008a021c045873108b238042938098a047200c3c147319bb20b04693873108b238025c9c16d013e1cb453fc8050e211cc66ec82c11a4e065c6a080dd00e211347d4845d1c1e37c480281b30e611e3e0df86ef86020f021dfc0910202372c0388d9320260efc05181cd039207147078d5d1aee40140a1900901be1bbc05d80bf1a4e)) (q (ReplayFast.packedGroup 6 0x1cfa682c6b902ee1adc0bd80e7034601d48088d051a5243b60a68d469a570c6c808882111430d9c1b481c5203d0c6e4508d6706360a1c6ba48a1914234ac18d826321da014401e80cf00d543b68768ceaa1eb1c9c3ef8789081543b68768d74a1e71ed438650f19ac243be06482dd065543b6145831aa0e3032416e9070914303cc35c865d21da0d2c45050ed86360de446d4afb84020c1415c48a18636197435988a106fe1a5457d50eb8f6a1bb2874d011016243963188d5ca1bb0bfc12c50d78d621fe440588088133027c04c805ea18b004401d81a302f1430e3ef8714a147428c6a3815919d1428e0a4814519d9362e6ab8d8b028233f284fc0a3015240fa830c3cb080d3ff628885909a1319043184bef882e13ca37bc6f70f312cf617f8ffc90432c7c18d837311b51e9e40587a68ff71ff43fd47958e2e027a3a4cd692022354238dc7a30f7e207a371c80b0f290c6e4f2819383261c6c862882120222cf46e68d5117de36140d4831b015e02c40e38de50e9236f415c86e3004236ac22582f31bbe01cc23290368e93030c03882f11bd618c431a86370b863e6c3a484671b5617646ee431b967a2fbc6c286b90d6e05ec0bb801d002e039c0d18d09063637ac23780cb01690c6e6e68dbd05e201c406180b31bd60c346d5874903ee170c156862d0ea618dc18d4bef967a06ec0bd8a85003a2fbc684c2b9061237aa5f7c6b90d6a0ba452e4b4f857236f259ed01106ce26da410d0c51ad226dc41090c5049e0d92410d0c50e36064c41086e3167a094c52e86b90cba1acc35a82e504461a546ba8be721ca2fba59ecd69136f1c745b1482196c643146b483650e391d0e80e824120b6359238dc1930e360ef40c990c30e372d8c38d8d6914ba1c7418f83270e861d8e12983648e8718bc6bb471da13e2c7a38dd0110e360c9c52e471b86ce2d8c32e86610d661ad458f8bf717f60ebc6a8835b1b560a3434a85bb1bce2fe42f88be68327064c5b1456385621d543a987f5100a1d2c3b18395a0b20e062e182a3863a18dc3164193872a435c80a81930e3a2d3c861839483270aec1ca81011aca0a8c8098ff521ae1c7438d81930eee1dfc4108381057a0b1c6b38d090f1e03246af90611a8642040a187430f6a1d3c80e8d63052233ac05f802b0552017423086fb016a200c0e687211ae6158c09247438f1e357c6a181432102032434e87290e86428c0928043010e05f436881dd017e0ef4675829106d11b46341855b0da10e0615d839502023594151901321ae1c746b0906121ae0f046a181a5039a06fc6b98d5f028626dc1c08b3c936f15742af81250e4e1f7c38a874d013e407405f8d63051e33aa1cac71b0e3a0e546b4471d8e3626dc38e835321d240441ad8d508e3b40441a990e91aa20aec32e86b31b5643ac6cd828f03f60a3467b82b70d2a373486d81471b7a0304160805d1a361bf40ca88051a721c7406d90dd06e22fe2875d01106a643a46a882bb0d721974103834921d605ec05781bb056a36146de8143058e346c0ca8d3906862282875c6b90cba081c1a4835321d2039c69c8343157143a686b81c5078526de38d89b71ad11c6e84f871a95e70adc15a801d015e05ea38dc71b075a2bca0c9c39d0d3a064c1d6871b072e0cdc579c39515e5439e073817a95e70aec6b282b5061235da38dc3ad0e36427c57950d9805a0182579caf321b20aec57990e70676197433086b30d6a359c1608b1f1a120d94022824b04721a546ba85b917f21a3c2158d70a1cf19743598ab9163e089c1b28be704a62fbc34a8d7521cb179c5fc50d9851a0d9458f4af38d72197433086b30d6a35841a48b1f06ca094c34a8d750b7643645798af50bce2bea86cc20f17cd1c6e38d909f875e2fea38dc3ad072b40441b38b1e867306ec5424193873a1a741c9839506720cdc19a82a303250e067f7836883270aec84f819321b233ac1c0871b1a120b1c1608d610526359a871c2bd1ac10e0687081a503920e046a150e1a1ae0f0238dd0d70e3641846a1471b827a34ac0cb81431abd064e15d8d6919ee40446a890df1a3603148338195032634e46c28139202235440629067032636140d481951a72047c390872710061f7c38d874d21ba407401a8dab051e366a86fc2c70582366c1498dcca13f427c6b490111aa243846c281bb02f62a140738d1b1a7202e409d90dea1c340446a880bf0282437a808c1c32021437e86d82bb00ba1bec37e8803100a1d1c38e901d1b56437468d82c70582366c1468dcca1bb065469c80ff02fa05dc0bc80a30022021a86dc0270052346c69c819581ce06540bc509f80e2435c86c83c1016206940e481cd037e350c6b98d5f017e050408f87210e4e200c3ef86fb0e2a027c2338465213e35ba86cd01521af0c3c04850d5861e0f02869c337075e0e4a0cbc0c7032d34160a0813b1a5e2a1468250d188ba022a40ac817102a3f82867c71d100a1bf2864c091061e43241e050cd84da36ba865c26d1ac53eae7d58ceaa1930c3c8628663016207240e68635145a17642798a63137a2954529855d218f0a1c70550c5877a430e7f78091061e43068308368a17f198485ec5df0c6942ee23780b4a1730bc41798da6a16b11ec2b94fef81220ef41298fee99f342dc1788f9b19f242d467f50b799e642d60a0806499f3119c2328cf9213e) (ReplayFast.packedGroup 6 0x65469750fd837602c405780bf22610a960be815f1a5606ec0d280b9220a0aec152809f0e1e200c37d805d04c643f289bcafb012e02540dd81c7038a06946f28d8f1b8e02fc03882f9226e027c41dc70f0e26200c3fa873b0e4a20ea89bcafb038e371c03880950376363c0a080b1015e44946fe844b003e0f3c0bc8def1c1e05f401683890c62348c32091050582375204bc095038e071404b83591bc9449605880af08c637d4707909b8bb218d204bc095000e06ec0e281a5016202bc04b83391b5635ec0a0908d19f2406c6d38af305720aec00e802103fa05e42258d9502fa36bc039909b100a1c1c03d8d1305ae36a417a827b201d426e39e81daa037001c67c908d012a06ec6bd8141038a36ac19c81a500e20be404c4cf9804e00a468981951a65025e04a81bb016202bc57d8cf9012e11942339005213a18d431885d91be6361c22590870282190400f80271b9e05e4160817d220933e604a81bb038a406c3c188030df633e4015909b1b0a02fc0a0805d0506379a84dc359012933e604a81c519f20d646cd4cf9838a025457d912520361e243ef87270f0e1fd4389878310061bec382835302be34ac0dd81c72022069405880af015201640fd825904c2098c1469137227201cc89a86310bb218dc1ac8d852136373405f82a519f144f657d86b30d6a18dc32185d91b82373c6ee82f92277030418e5137816202bc33084710bb644dc318513986b2377a89bc0b122471214223501b86a602540e2912306b2406a899c4d7080d406e05880af0152377c238844b1bba00841e284d720360982892c3591b79448e1a98095038a448c89291330b86415c89a85d906b2377289ac3591bd544ce05880af0152098431a81fb1b4944960398afb012a06ec0e281a5016202bc899863500e62bec2e190570bb237746c391251b8144ce6f58d931b96449617c82a8a24702bc054826304b2097c0fd85c320ae446c6d282831c21446e2ec8d9f050637da88cc5c30811025680881c71ab21bf40e28d51000e352c57d8d4d05f206ec6a380bf034a01c404f87130fea1e1c38788030df602543808d5ca057170c12d4701816202bc31a85d90b8640ac6a94095a022448c6a782891ab5001e0dd81c7038a40440d280b1015e02540038d471aa2356405f82fb0dfa1c0488d809f0e261fd43a5905b04d2352416a8d4d03ee0924876c5c30c6a357282dc0af203a090482d8d4c8e0340440e280071aa20bec0dd8d47017e025411e836b1a9e09bc41c90e8800f06ec02c80070e021c3605f90851afd1c0600380950376071c0d280b1015e1c0413782691afe433c88a87df0e4e1d0441d4701812a06ec0e39011034a02c438082fb0dd643b40a08d2f1b1e06540738d0f02f201b40be90450e9e1ed43865045815e4074120905b1af91bae38187b50e9e090400480030dd5001e04a81bb038e069405791190e020bec89280071b1e050438187b50e9e4074120905b1b8d1c0e38187292089449688c870105f602540dd81a5015e02fc05c8d0f032a0b5c6978d7d0276036c80e871f8e3e047a003d1190e020bec04a81a5016202bc89287df0e2a1d341208247000e170c04f86352009449604a9125225a44ca819d033048d44ce0dd80b1015e44c66848d92a24b025480881c5047a0dac58b4701812a40440e2823d06d606ec0e381a521b636146f280bf0282017437d86ff0e02200c3fa87df0e421cfc896811f024a2cfc06c855b224944be6c484711b0d44b63a08727034a050408f812501b2154c892c17902fa077288cc1bb04d209dc89291192257368c16a8dc8a2531f7c3bd51279afa0b546bc5125817e364288cc0950376071c0d280b1015e44543ef87270e82364441dc1a50282047c0ed80d9223102560e2883b06be0254810c2771bcd210604f902103c120ee0dd81c52022351c6a880bf05f6448c88b826f21d220ec1d78840a1d340440e38d590dfa0694057809f0e1e200c3b0831d0c6e43a2891d011224302c4057911f9a12357288ec2bb0655446e038806d1a9a0b5c68346fd88ca119c6aa84711aa502560dd81c5015e0d7c86d8d85017e050402e86fb0dfa200c402870f0e421c1c84d809505e60bdc6e68dbd15e60b5c15c82bb1a36007403d911982fa05e284dc1c5037636140a080bf038e37940d2909b1a72036c09084d71bba11c46ef807308ca027a84dc1c50376361405f81c71bca0694058819501ce346c0bc806d02fa027c23284672136377a88bcdcd06be353a88ac2f703ee01c438a874d013e09242e18635222740147074a7f801e027c53f86e08eb31ed43ac511183920d92867cd99077e36e23c5c78b1aed0b560fe82d48f170e3c6e5477d8896374238cc71908161df43c542d785ae0ad2835d06b013d03fe01480bf02fe017c86780fe867302fc05c8d7b0672344a887c0dd01b6358c8088d4aa21b36e41c78dcc85ab0b5415b50ed827643b26c5d0a31b15442e02481fb046144261c7816aa20b02e4882510781460caa882c07b00be423c384510381be047a59ec055167944060e286eea1ff01c415550c3a186027a80cc6290cc2406287ec6b90d6e0bfc19580a3019205dc0bd80e70345054e0a981491a5143ee17f832aa1f31ae435a82ed05d643de17e82b88e1b1c5c386809f08ca119c84d8d888ee3202c3b85039817e06a40ed811f2072))) (q (q (ReplayFast.packedGroup 6 0xaec804816b02de00042938e01088e11348368b938712349a580c5271ba128b604f870f10061bec03046fd8df206f405f8d928df302546ae8095000e350c36e8d59016202bc5168d4d0572352c0fe8d4904d21bf437c806f034a18d431885c3167e04fc1798b00827f04fc1214a2d812a1b746ac86fd1a961be40038d4300de069405880af05ee357431a86310b8628b4121874f0f6a1c5c04f8b3f81822c063208d4e8dbb02540e58d4b0dba28b613b8d5a8dbb02540e58d4b0df207346a882fb016202bc36e90ed04851be605781f103ee0ae46a646dd812a072c0e68d51000e350c6a581c11a8e02fc36e82fb016202bc3a388030ec21be488b831d0c6e439237cc1cb012a448236ec2fb034a02c4057905b0e8e1d2c40187f50ec21de41da838f1a9a0ad415d8317223e353a04ac11b012a1b7459f83ad06be0dac13990f31726443c05c8b0106be0bec0d280af145a3754691814705ae440c37c8dc6945b037c1af82fb016202bc516838f0772091c12085c303e218d415c8dca877306943a7874b0f6a1fd43948779024e0ee42ae870aa21f0d7c13982fb034a051c3754b93812a1b7459f835f02360eb41b5827305f603047e28b931c1e2c061af8273160243ca5c9c2fb06be09cc0608fc521e601bc00381a5015e443c5168b930f160aec15a4fc5816202bc31a86310b8618dc7e28246a1e70bec00380b1015e1d0c3a388030ec235dc3188637201a44ec6b3500d816202bc6844a2d945a2c0a59fc6dd04e6001c8068d69012a361436e811b06d602bc8938b3f21e5445617980b1015e18d431885c30c6e090c7e2cfc506394036057811b012a449c87986dd000e40346af8273222944ae15c8d7ca24f07040e68d84967f0d6c59f47ed90161fb432d4b3f8672037c0d2912704821d3c3da87292206049c0a484d71bc237742388ddf0a4e2cfc2ad858d1671449e05880af05e645046e651158dba025408d80b1015e40341de8353221e0bcc8988d7ea21f037c08d81a500b241143a787b50e52440c0938d8b09ae10946c350f39bca40346c750ef80f643cc3a74b0180de0d7c17d811b034a028c057805903822c046c591030e4e1f7c3a68757208a098c13782691afe449c19581f7071e2c1615d82aa9603070406f81a50b0a15b426781270e4e1f7c3a6904504ee3642516c5510236198c58785570aba2c14580851109d91b7604a8d7b038236cc057811b201a36ac1b580071ac602c436e8da7057200842258daf0a4e1c2e58b8bd7075e2d6a36ec0951af607046d980af023640346d580071ac6198c1c78b6916b6149c2ae8daf0dba2d6204ac095023628b204bc2690056017204ac70b012e0252385c09703a2046c00381cf028202fc0d280af1ac636ac06f91030e1640e43928d1302fa05fc3fa8d330ef242b48778da705f243c61c783b4812f0d6c04b50ef85760b5c16c8da91b2a0bd413d802b062e01745a7d08f0ec91c2e0038d6300de050405f81a5015e06040ed873d0e820e3c3ef8da70e160ad415d802700f51cf606f806f048a05aa19cc0af03e207dc5a742d588ba0222122c72f0e5a1fd440287250e7a04840ee84cf0af215b204bc3591b5502560a080bf000e06946d180951ace025c6b082d51aca0bdc37582771ae9025e0a080bf000e069405880af04d207cc38187b51aee1d3c1224095834a368c04a8141017e440c390872710061f7c37d874d012e345c19c802704d201726d1c141017e09bc17986ea812f05040d291030e4e1f7c3a6872110061bec05f80b1015e025c6d1805d000600ac41d8245848a406e2e186349b4709a413b912a9077372c16a8da4812f05040d291030e4e1f7c3ab874d00de02fc05880a3015e07dc17b86eb0492098c2e1832b0c6a0aec1559115071e07346f5409582820694057809522061c8439388030fbe1bec3a6809704c609bc1348277067243bc6d14339816202bc86781f705ee0924152c5c30c6a376204bc141017e069405880af0dd6017417982f7000600ac867824505ae170c31a8dca812b050405f8007034a02bc04a86eb05e60bdc6b382d71ac9025600380af04c609bc13490f11acd001e0d280b1015e071c0dd8007012a025c1528db31af6406c6d38af305720aec00e802102f2112c0be8daf00e6050467c833903b640e43a0910f0fbe34cc385819500f6344a152c0b1015e2bec89b883b054a119423390050c6a18c487ec5d92077448c6f9483b80e201b40398d150e1b0e246e142a595f606ec0e281a5054a36f46be80bf10761c3404f483b95f602c405782f51b961e266848db88e1b02540dd8afb1afa02fc04b883a854b02540a3870d012e02540e281a5054a000486d811f05f240ea152c70d226e025c04a81c5034a02c405780a9054a05e400e801f01b2112c08f87210e4e200c3ef86fb0e2a1e2402e809f04c60be412d8ddf1bd6170c2ec90571bb91c360dd8059017e421487e8d7e854b06ec02c82a50e1a0714152914302fa44dc04b809502be34ac0dd81a5013e1c3c3898715225a200c3fa87df220a1cec392877b05820a9c0928d7f1b9a07742ad83baa2870be41788dcc854b05f489b81c5034a02c405782a521fa44b404f82f9228334246f5512d812e02540dd81c52022069438787130e2a200c3fa87df0e761c9408f812501b644fc89681dd0ab60d9c59f513f9a1e) (ReplayFast.packedGroup 6 0x371a054c40d012202a42068dea960b1134223405f8276017a395c13b02411c666a68d071a9242b422ac1f516090b560a081208153025457d840d1b9610345a78007012a2bec8098719034a1d9404f8711100a1d4c1c780a905560aec16a40a9881a001c04a8afb20261c640d28765013e1c3c40186fb080a02bc05481f100061154131806088ab19842ed825a85ab0b542068b4f071e001c04a8afb20261c640d2840d0eca027c38888050e5a1c3c40186fb012e028c057832b04c60a340308001004e00ac0b58d790e5634421e3c09f0e261fd43c38711100a1d4c38788030df600b41e3840900c2170c131825b03e2447415542d5881a1154003809515f6404c38c81a50eca027c38987f50f0e06f40e082d51c1e37c47008d5d079244ca16ac1bd081a11545a78007012a2bec8098719034a1d9404f8711100a1b8416a8025009a38046ae8da50796037c0fa800e85ab07042068455169e001c04a8afb20261c640d28765013e1c44402872d1c1e0e3c20286630aa20b540de84f31aba380426b852716f52d3e0038d7685ab06945a7817d05aa349c0c08d9285ab028c16a4b4f871e05bc3bec5271c011d9617c8dca88ab103404a8afb0162111c22584551b961c642068007012a2bec80981a5015e02a417c809f1be21cf638987f50f0e1c3c40186fb078a008401680610812098c8154719881a101404a8afb000e069423386ff1aee372c0488e0f071237ac0e081cb1a4e0e3c6c98d5d03021b9e0a0873c881b403404b42a58896370a04bc095000e069405880af012e359c1528dcd037e07240e680911afe353c6ea86352136050406f85c31b9e119c26b90f502410a9604a8097016202bc1528dd90c62426c6e7846322463742152c095012e02c405782a51b9e426c6ec440b874a1faa006c2f9071e002c0068171087e0ac2152c007012a2bec80980971b720be40d2809f0e261fd43c380b1054a10241e283cb0ef90a9605880af0549025e003809515f6404c0d280b1015e1d9431a86310b86176431b840b05ea025c0de81c10dce027c38987f50f0e1c6436f8e0b1ab6415c26b8dff081a0f1422546df85121b7a38cc007012a2bec80982f5034a027c38888050e5a02c46b68df51b82354c6fb838f01be0a240b88f9b0a4e0b048438df28dcf02c43738df508ca40ea373c0b108ce118c8918dfc812f102c17a80b1015e1d9431880950c6a17642e18097000e2bec80981a51b22361c14486df08c6448c6c4440b8eca025405880af0c6a17642e18097000e2bec80981a5224e102c6be8d851b0e363c17881c908ce351c04f84d70e31102e04b91270eca025405880af0c6a17642e1800715f6404c0d281bd037e354436e8ddd1bca135c23386e708151d960488deb012a2bec04886dd012e001c04a8afb202606946c9878b037a07046ae8e0f200a027c38a87df0ef644d41da43e388e237f204bc097012a02c4057863101221ae41f18afb0dba001c80981a50d6a37ac6bb8dcb0f160ce45ad8b6305d20a145a7900e87c702c405786311bd602c40578631012a2bec00383e30f162d8a1f1c2bb016202bc318809515f6001c0d280a30eca2d6c6bb8dcb20120b04693815707c62d3e1c4843d1c011d9605880af0c62001c04a8afb0f151c060a090388dff37e42318e00812f055c02c903100ca025c17886370dfe1fd43b2831c8df30e246ef4097812a025c31b8afb00b2371c6e481cd03960a2436e8d4d063a2d3c85b4339871e291a04bc095016202bc04b846508ce401487e8634812f18dc003809515f6404c0d2809701221b74142900a812f001c04a8afb2026069404b833920161b768a182f51b790ce63318095016202bc31a85d90aa20724279809715f63fbc1de835306720bc46a68dc109ae276a19cc007012a2bec80981a5013e1c3c38988030fea1bec3c390470e01025e02c9030812b001c0d280b1015e1b7437c81bd012e18c431b905b012a358c6bd8db3211a01bc05f809f0e1e200c3b083391b520c741448db4867302c40578d09012d025605780970df206f436e80951b1e02fc19c900d1baa44540f881f70572371a04ad05b016202bc04b86350b861be40de8007034a0ce404a8d5f017e408482482b9004207c4225813f00e635ba824d0131aca07dc09f502188ca119c82440958672416c05880af012e18d42e186310df206f40d2806f012a159c3d9813f08ca119c89747b3818219046bf4567815e07c40fb912a812b01bc19c809520b602c405780970c6a170c31881a50cc202fc2ef840508e240840f88009000607dc15c909d08ca149c04f870f0e221c4c38a8803100a1fd43ef86fb0e5a1d2c3d9805d02e205b412383af03ae159a810c637027e090c2328747100619043b0831d1ba1402e04f900b06390ce604b826f04ee40346eb4095a0b602c405780970c6a170c37c81bd03921b7404a81a50e92361419c8de500de02fc8729021027d439623284671bbe11c46ee505b816202bc04b86310df2072482d82fb05e619046e6505b816202bc04b86310df207246d582f50c8236a204bc6f90392025c37ecdb705f637aa04bc6fd0df206f40e486dd000e06940578db71aee364c6f58e0f200a01bc04f870f10061bec82d8dcb057207f46d28157012d416e0038d7700de0694802809f0e2220143a9872d0162028c1c781f70556)) (q (ReplayFast.packedGroup 6 0xaa603e877c854b0d5c6d7407d80de001c03e82a506ba11d404e844b1b8e0f3c6f7802d0712348c05c801b05de0c0c1868dd51b660b040fb826f055601848478754803711d4225801b055218c21aec2a500fa01bc6fe846f06ba0bbc181830d061e0c246ea8db31bca371c06081f704de06c41db8df50a4210f42b14521813e1c3c401841f0df643646f743b788c604fc2e58e0a86bb11bc1528dfd00fa01bc00386310c8237540b28e0b1b8e0d7481781a700a6363c06a80b486bb0bc414480c10c6a170c1618df5213636cc0fb9059027e1d2c21e87f50eaa0ac2161c0c108c61b7a152c06f03660a941778303061a0c3c1618fef1b9a36ac3d98de685870a94184830d06060bbc05985210a4a149c0d9807d00de0b0c23884470712112c1e2835d0b8a121431685c30b9236b46e7826f076d172623390648b8b030405c8d1686bb149c0d9806f07c636e484e8da70172009c233826f14590b0e184830d06060bbc34e8ce11b8637446d780c103ee09bc6ff87b31be6107c6f6802d00c21bec40187470ea2416412082ab0b9217141ae82c3057e1faa3d9c0c108ce172c36f43b783ee18b42e18243027e1d2c2af87f50ef20eda152c527000e2c0423786310f660a92580c527000e11bc31887b3146b001c23786310c82059451a80b500aa015c85f4165857200640b24a359ba2370c35c86b501961c6669082e90b1b0b0419c42a98b1a111a0b2c6b90d6a0ad415c80b503fa05920b4c4cf026101f603e816901560c3c1548de482d3001c0b483c11bc9103631b831c82d30e3c1548dc700320ae203ec16702d201bc03e871905de0c0c1878309081a36f48728dcd0172009c160906b00f51c6623780070c621c643d9c447089612343c4c01b01691c6603e8527000e0a961e08dde80fb149c1c7807d0032006c05580ad05720a92154c0070d721ad41c78dc706120ad415c81fd08de0aa2372c46f0cc20c3c1e1863506c2177a2c6c48d016901f629380070d721ad41c7807d1ab60c2415a82b903fa02746f9846b055318c405a864102cb032c176409d86120ae40108475089501f61c7852702ce05a40378007080a119c04e80d508de025c6e183e3088e02e401380b5089a01f4177906a813b119c202852700de11bc04b8dc31afa0f8c22380bf004e113483682ef05ea1e2204bc46f0cc22bec18490bc812b0c2415c4007815e02c40038097018202546b38d09169d025604b80c1012a02c4057809d03820aa43738e0f02ca1b945c380af0162025404b80c105521b9c04e81bd1aba1c645bd84d30ab638242c68b7c8e33025404e81bd015e02c404b80c105521b9c6fc81c10e311b963d980af0162025404b80c105521b9c04e81bf0dc91ece05780b1012a025c06082a90dce10da38cc6630e1b109427646e78c62426c3208dce82cb025c05c80b1055202740e080c1015e402c0b28630855302740e081bf037a025457d8663080a13cc15486e71b9637ac1c78b7b0df3383c26b8d5c8dcf0aa404b80b91726380404e81c1055211562938e0e881b379468d85270df10f8e6e38d150a4e1c32154c663013a07040de840509e606fc04b80c1012a2bec05880af0c622cfc1548641221a375426b8b7a8553025c06080b1015e18c404e81c1017205963208d171baa0e2458040a98c8236e204ec097017e364c04b80bf016202bc3d98630812f025400380b1015e02a404b8d6d21362d3a04bc0a9012e001c04a8afb2026069405880af013a05940de81bf03820aa41f1809f0e22201439684552136372c6ae840d1bd511566a98dc11bba103606f838f02e105960b2840d0396073404e8007012a2bec80981a508aa35746f580df071e05c43978d930fea05043929135220511560b28095086f2bec6e54165815e02c404a80a9081a073415481cb15f6426c6e081651bba0e3c22a440d8152025405880af081a10dc04882a8886f103404a809701520f8c04e800715f6404c0d2809f01221c4440287530e5a404c0d2843702de372c372c38f1bd510de0d280a31b960abe6c98deb20120e3c15d817100120aaa04ec0a9013a070480642459ab2149c6aa409d815202540d280b1015e40ac0e681cb013a0abc0b2909b1bd60e3c6ae86e71b2505960e581cd0152001c04a8afb202606946c38d5302ca037c0a08244855f2bec6e0909b1b950aa615482f91bba426c6f542a995f636f46e0909b0ec905966a98dc11bba037c884409da056072c0b382a9013a11546c9809515f602a46e58097000e404c0518181013a05940b390032012349c21e843705760b745b782af1b4a40943aa87f50dc911560be80a9012e001c04a8afb202602c405786352136361c6a98dc10302050422a8d1f0eaa41c43fa911b14690aa681581cb039a025457d82a90e32367e3b28dea8e3340ac0e681cb0552001c04a8afb2026069404f870f0e221c4c40188050fea1cec3a987251b2605940b3817d0396025c003809515f6404c0d2817f03021c640a082d5099e15b42bc81e08e3334a468390710e3111560be8d8702fe060469d8d1f20e242b422a8d9e855305f40548097000e025457d9013034a02c405786352136361c6a98dc11bba060417c8d1f20e2446c1548d9e87c702c40578d09200a37d489283e2a05702a4806c40d2017383c29390029fdf37746f284710a4e377a6add09d0a4e) (ReplayFast.packedGroup 6 0x1bec0308003027d16160238088878b36dc0eec5cb1c2101f620383c50796112c700402b800e01f401581dd016e02fc0608d8720960c0423685c883bb001c0ee901f03ba1614582802b1bba36c46f541dd80560f9c37281dc85631b941f341dd80fa00ac58280070aee15cc1ae85850af2133c03780591b5637746e68df31b0e11c482781651f5242e485181a71bbe35446de8dd3087a037c0fb82d50e421c9c40187df0e761d5c0ee8167056137be28884ee9ba7161403e8007160a15dc267802b00de377482784df1aa2378406f81af0292342604f903502411b9600390d48b0b2c140158d091bde0f9c202807d000e15cc2bb802b00de198c18686351ba6170c7d4801b0b0a0f0c27786e51b9a450c6f382c31bbd37be01583e7160a10146fa8def08c601f40038573005637dc18787811bbd37de20290be9beb198417790bc9be716146f04def9a12101403e8007160a15dc267806f1bde027c387871310061fd437d8787080e0f1400283cb089601846e8826f1b5d37be015807d034e42fc1878d879f523612684cb050056361c68483e68787057c0d390811b0a0d841e14dd395f615cc2bb86631b7a16141e1836109dd342617f8d089b0f1014582802b0e020f9a2e4cff5016900ae03e8007005602dc05f80c12096374c2368ded1f52361c02b85c91b25374e03e802b017e030482580b7000e2c146e98ded80aa0bfc05a4dd3880a1c047d48d92945b372c16b8d268e031984516402b8e0200aa6e2c30d00351c0641d807c805706c403e80070e0211842bb8573099e15e43be802b1be6413c26f8d551bf6037c0a481210e42200c39d8fa903c236226d8c30d213500ae0158701071e36b621e8b6296df1c847d488031b26362c39d81e08b93198418186350b92177a3bec00708c215cc2bc81b1080a118c37f8fa90b0a28d46c48dfb06060c340ac8dd11b5e09bc032909103c11c06380802b05f201bc0d8809f0e261fd4392870f10061d841d6807d167e356c3be830d213618c431a8b6f1b9e37dc144913c9ab7001c59f8577099e37e45bd84df01be04840a48e0896df0bfc18986e68efb01f40038b3f0ae615dc267802b05f201bc0d8809f0e261fd4392877d03ee0aa45bd8b6f17263386247862c9727170c09f826f04ee375a5b7c30316dd2dee6fc904f1ab90aa60d8806f05512dbe59f80071a1237e45a7c0570b912cfe23b847b1bf12c16236807c96030114047470196021c04700830d14692c06580802b05f201bc0d8809f0e261fd43a587011b5e3744137835720392c0658082ff0e0228d47004b01880a01f433087011c0211ec516c30321791c0601582f900de06c404f87130fea1e1c38888050ea61cb403e800d0e0100ae03e802b107711cc00387898ae61e0624184468e0311b400387008efb001c6d6904f08ee352c2bb80df099e137c09081491b61049688b8dd31a9e052409247018aee133c20345c988ee121e06b80b4805701f405483ad000e372c7008afb1b6e00ac37f843d209e0dac6ae8fa901be0d7c6c98b0b02ce1c02015cdcb15f636dc1d686fd036201bc003809f0e1e1c4c40187f50df61e1c1db8dd904de00ac6fc904f08ee35742bb80df06be133c845402b8796001c2038061099e009c01585771a4e3694059905e876f1c4c3fa874b1b962bec6db83ad0dfa001c41d82fd04d207cc15c8241003200741a9835f025e3572054c1b100de11ec1db8afb061a426c3188dc10ea2121c3c387f50e26027c17a80a8876f001c23d857703620edc39e85c90ea2413c26f81651b4e37146dc8d4d029209bc1af86ea8ea30eec04b8dc08777101423183ba8e7b0bd417d8da88b93001c1db847b036201bc04f87130fea1e1c3a584870e7a37042e4830920351cf623d8577099e06c4037904f02ca369c1548d4c82cb0c240b245c99b5a37046e78309057209bc0f88242890f001c23d8577099e418420283bb812e370a1dbc47b06bb0c0c68442a981be0d7c845407d80fa0aa470742d785fa0b5a154c3b700fa0aa41ae83e7036601bc24382ff0e7a121c17f83ba890f121c0038055016e40f2243c5c90775116e24380b48777401417c809f0e1e200c3828dd917260b042348b0507750d7603e82a9076e116c1f380b308960f141778471200a06cc037838f06ba1d4404f435d85de06cc38a87df0ef61c4c3fa8787200a36dc6fc835d0aba101a22dc07d07ce01f415483b7036601bc1c7845b0ea302e45c9445b9b6e07dc17c9005013e1c3c3888803100a1bec3a982ab0b9237642b182c1079e349c22d84488b93001c292c46901ae1e2422543b780fa0edc1f3c0911bd50ede154807d200a06cc03786b90d6a0edc05982ef088e112c2268021002a0f141e7852515f60bfc6df8db9005a03041f1809f00ea1c3c17488030e0a1bec3c0807f00c20f9c83f82630b4e08d2292c2a9076e02cc177852505fa172439ec3890b89172603e82a908960f3c80281b300de027c38788030df6158e6db8dd91be209bc86c452580fa372a1dbc2a900fa40140d9806f0a4a0edc02a8afb1ab61d9404f857108d236fc39e844a8a4b001c05b80b907c60ae400c903c876f01f41d686fd055240140d9806f013e1c3c4018705076d1486234844a8777009c03f43b780de372c15a82b9057600840fe84491b4a113422c802b00fe349a1aec3570775)))) (q (q (q (ReplayFast.packedGroup 6 0x43720b7c1b51ab905b61af9096816f364c5428d2681370d9c130407d85f6369a02dc5cb1ae900ae0bb817b002e039c05a80c901a6068a00dc46f06b9003600080071ade370c82a817a801306d40dc8d59202235ca000c007000202dc0048091061e11bc2e44009800203040048dd900120f9c00d838f000e00ac0008009016e016c6f6846b0cba198435986b5001a274c14685bb1c22176c34a8b7f1702179c5c2405b801205bc1f3401b800203040048dd9000202e4516800988de0d7400080c100563734385800708de0d7400080c1001237341c7802b016e20f405a830d06c90036000802b00b62302000c00101221b9400040039ba211946ea4001805601f404b8deb00fa00042308007000601546d8830d003600346ee84631bbd00362308631000e006c015838f146a2e0c21c80b5091a2daa001c16d0002026c230800700b200340b790e51b5637946ee826f0aee361c7d484e709be133c6a88d8b01be0b5439088030df60174016800282df00ac054400d82da01f40008461000e118c233800d1bca1e246ef400d8002119c231800d00560e3c0b7883b0ef905be15086b90d6a37f41c482e91a460b04525416d80021184006800702da0c34373801b08c637420b6c00d1b9a0004015800702da373c82684651baa413c1b5870a82db0004006846308ce374441d8dd480fb00ac03e816987ce372c57d80a986ca1c2a03ec001001a001c0058dbd00fa427421a84650152371a03ec467077620ec6e3400b88c20592004c1651b71000600080910dca000603e83e702d201f40b6806f001600340008afb0dba027c38888050ea61cb4015838f02e205bc00480dd02fa0aac15d82c1057a35046938da5009204920b4c07d086e000203ec16d00de002c006800115f61b7404f8711100a1d4c396830d00fa05a423786351b62170c6ee86df1bcd05a61868055005601bc003838f02e2002415582c108de006c31a80b5146a170c0658d251b620b0c68f407d861a2bec23786351b62170c6e086df1b91000e20f8dda8003000c6db807d02da000c37e800b04de01bc04f870f10061bec000900280fb05b403780030dfa027c38888050ea61cb438788030df6002c03e8169071e0f9a0b4c00d005601bc0b8816f001203740be82ab1a82158c15d82c10096349c092c0cb010d01f60018db7000605b437e812500de027c38987f50e4a1e1c005807d1c1e1ecc7084125800605b437e800b0166372c09282b4800705b4005800d00de000c0b49143013e1c3c40186fb070237746d5826f083e43646ed438180de027c38888050ea61cb4237800b001a00ac1c7817102de00240be82ab05760b0415e83810547027c38788030ec209bc5c982a282d311bc006800702d205946de416982da11bc005800d05ea05a20b6c1b1034e361c5824003800600348a1800b005601bc04f8711100a1cb43a9816d1b560e3c0b8816f001205f415582bb05820af41c0cd1320e636520b6c7130fea1d2c38788030ec211bc1378394812f0e3c5ad4003880a002c23780971bea36f40d88002824b0aec1c0400b801a3764372800d1bb200346e681b108de049457d830d00161b9a092c00d08de37340d88cdf005601bc003869d0e7a36a404f87110e2620143fa872d0ea61e34392816d1b9e41340b281251b7244342058dd482db00346e681b1080a025c005c00b1b7100161c7835f16050006030806f013e1c44402878d0e5a00ac01280050002009c220816d0702349c226817d0576023a1c0c06f055f09bc8074125800e15dc27384cf09be04920b4c003000e0592005c06f001a450c04f87130fea1e1c38888050e5a0a840158007221a20f40b880d90016037c20381691a9d000e037809f0e1e200c3b08da704de0e0400140e19baa135c6a7400d800e003402a82ff01c2118424340e1801a0bfc00380e103620f0c3c78fa916090386070800d05fe0154003848701c711bc6e940e1801a0bfc3c0800d05fe038402a8007090d0386070846f08da383a070c00d15f611bc6cf83e700de027c38888050f1a1d4c39680a7001a0bfc02a802b0d3a0edc1c78b83170e0f1c0b8816f0d9637c4005800901c603846718571055638041d2860d0bfe0abc2204b4f8aee37bc2b94b05836206cc6f24781800e0f02006c0070dde00322e6d033013d061617b901c801b00340c2835d07cd0abe2a187ea830b003423783e6801b001c0d8800d08c206142bb8573160a15e42e682af209e137c02c8b6f1ab50abe2308007055e15ca2e6c461000e15cc20282af8f021bfa0c2d11308c20d72006c1b100de001c006846d160a1bf404f87130fea1e1c392807d800e15dc267807d1ab500365a7835d1b6e06c40378b4f06ba1bf404f8185080a06c4037809f0e2220143c687530e5a00ac1db900301ae0e3c0fb800d088205bc155844d00f205f415d808d1a4d061637e86610bc637e438888050ea61cb40d8802b00de1a747078ce3076e035c1c781f717062e1c0b7817105562e0436582af01ba038c07082bb074a18342e687eb1a8206140cb8d26969f11bc37e8b4e9ba711ac6fc4b4f9b6e06c4037809f0e2220143c687530e5a00ac34e8e0f19c60edc2348e01071e102e0fb800d17062e1c0b78171055611042fe85ff0d96150c07180e108151e163c288050f192c163808303169d000e04f870f1006) (ReplayFast.packedGroup 6 0x1f46de400788f61c02001c01b1aed000600083ad056100060008007000635a40bd801f0136000400187491ad2001c0bd80e71a7204ec06c8017003a00ac09f90db00e600346d58afb07020f9c186805b0052016404f405b88c2118c6d88ddc80b31c3c38988030fea1bec392805d0712047a006c00100061d240068029836e06a46c38de4801b00ac0018dcd00021d246b4800702f6039c69c813b027e41f437d88030e421c3c179807301b2027c090846108ca133c2bb8de48007001c001800d1b8a001c014835c801b00ac0018007001a00a60bd801f0a41003639e835d08e200040038475013a112c00f83cf02f635ac6b38d6d1ac6359401680c104de018437d88030e8e016c82c400380060d74808816f00060034801800300522bec1ae800702f6039c015813f20220004695876500e6357402c809f087a350409d88d280b3357438788030df6017c6a04029800600041ae9011005206d40d580091f52351a014c02b0006003437e835d000e05ec073813f202200a41dd904c8053000c37e802b06ba000469580290542016421e816880b32bcc15d8073000e05ec07380d902ee05f409f9011013e1c3c38988030fea1c1437d872500b2019467c8d4b1a6601ec09d8d1300ba0b64858406580e602b202ccd4f1a6e05b46d44029800e05ec07380d920220162006c0030056003457d835d202204fc0b7835d000e05ec07390110eca101437f802900ca02646e14065800e05ec06c90110eca101433180731aba027c38987f50e4a11b42bb8573099e13bc2c38d05024100a61ae800702f6039c06c9011080a1bfc0148073013e1c4c3fa87251aba1be43958d408053370c6aa8d3d1bfa01c409d84d71a110036202800300020d74808800d001211b41ca400d8056000c37e835d000e05ec07380d9003a404409f84050cc600345a780030dfa00ac1ae9011027e001c0bd801d01b2039c00684050dfe024c04f87130fea1c94161800300561bf41ae90110126001c0bd80d9027e101437f802900ca2bcc056c2bb055d024e0398e0080cb374488b8d4f01c201cc8454029815a0d72006c0b305720032001c001000e11bc032800300aa0c346d88d6d02ee05ec05a80e70785000e032846f005600040038149202205dc0bd817d002e039c1e383090006024c0da81ab00120e546a78d291a9a351c2bb84df00522a146ab8d0702a60b048824003805611bc03281492022001c0bb813f02f6005c07383c70612036439e80030aee133c0b28da71a9634cc6d780710276048439387df0e2a101c04f416588de001c001857319c211bc00380030aee133c0158065029240440bb813f02f6005c07383c70612036439e85c302ca09bc151905900e207dc3a78b930f6a1ca42038d5508170d7c093440786d6000469583b7887a1c2a0b2c02b222e353c69b8dd7027609dc3754003805611bc03281492022001c0bb813f02f6005c07383c706121cf40018da91b4e33e46a58d331b6601c409d908d013e36d438782891501000e015846f00ca0524808800702ee04fc0bd801701ce0f1c18480d9003e1cf4001826f0546102c20381651aaa0edc69e440b9aa60edc69d44078cc61c3420e416583ee01c42e18b9320b211943a78d591a7e1ed41af813b0e05000e0158dd11b9e445c6a7800300e6422c0b284cf08390f1e00380b507871ae435b83c2854734d41db8d4c82cb36e400181f71725052639e8001000e359c6b78d6d1ac6030413781650aee139c26f8d431ae206d41af81490dd50596000800702ca35940fb80731ace03040048d7320420a8a05bc5230a3e1faa032c46f000e1ae435b806502ee05ec00b80e7016e0c3405a83c381aa032c0d140b788de10140329011072a00ac09f800702f6039c39e8df7061202dc6e883bb9b5e355469e826f076f0d7c09d86ea872b00040038663036a06ac0048d470aee15cc2c384ee827f001c05f80c120a2171205bc3cb08c601cc39e800702f6039c06c9011013e1c3c3888713100620143fa86fb0dc21c943a580b7027e0b0e6a58d3321121caa09fc00702f6039c06c901103ee003c0148d371a5209bc1af901c816f001c0bd80e7202236e469a8d4d016e369a032c46f005600046b38d6f05ea01cc032830d0c6a170c6ba82c3035600247d48d5e80cb0f2c231802b0002359c06080071ac609bc09f85770ae601942888d7080cb001c2bb84cf0002101c3c188030df63ea403281591abd04fe0008d6304de37dc1848d6503ee118c03982f50182002404f813f0e1e170c401862d0ec210321c4c26306a609621c0d1430dba36e202fc02900bd02de09d907c8057006c01583e6813714846ef402b8036001c04d80b705fe00ac1ae40b780361bf404d800706ba40440bd802b01b2039c17e80599aba372c6db81b506be016439387df0e9a407413b8e10815b0004004800702f6039c06c90111b96383c02c8071200a1c9c3ef8715016e027a015c6b90d6e00aa04dc38101c602cc056801b06ba4044003817b003a026c33084050bb50e0623680b3000e1494000800900361bf4059800706ba40440bd801d01b2039c15c800d016f02fc05c80b686bb00046bb400d88c20034038809f0e261fd439280599aba35040b68db6801b11840598059001a369c6a6807306be027c81a90988133355469e8071005204ec04c42d586ce)) (q (ReplayFast.packedGroup 6 0xae006802b00363802015c00515f6006c014cdcb071e00aa003c4791b6100160038fa9000a35dc6b9800119d6358c6b4846f06ca02a41ab8b250aae01dc58c4007800a35bc0038d690e7a359c6af807f1aee030c6b48d6306360164231843d1ada1c2c014835306d63f148274059818606ac03980990c6e00a402c4099818606ac04f870f10061d84014831c80ff001c0028d671abe030c6b481ab1ac635bc039873d1ae6408404f870f0e26200c3fa87610e96432c1ab831d0e86173431b80b30b8618b46bb405988de18c431683090b864122014c2711ae900160028ddf00523ea46f28527000233dc32e86b30862378434b8de70d1e2f52014c005000e377c1f38dcd1b0a030c0d38dab05e6000467b826d00b200a46f2405980de1194293900f16b62f4415d82a71f3236f2014c47b0cc601dc21384310ae600662b681cb09dd001600c8fa9000a00a47004019800a380400c80af000e001401481cb00b20ad401282d91b260aec1b5870b0e7a06c40378dd9018626dc21e8db71b4a0994807405986d61cf46ec8d930e1606c403780c3136e10f46ae809f0e2a1f7c3bd81b11b6e372c1af90f0805711545ad4019800a3804003800500323764014802b1b261cf46db80c3036201bc0008d0308da15cc2bb84cf00b21cfc3a087f50fbe1c9438a809f08c62dec06f840a80b315e4062803b03be05f4241808880571cf435c86b7033e009405985730af2364c06181b100de02640c08d268053001403f40258d721ad439882b48033001c00283110052017c0288019018a016200cc029000e1cf423685730af202b2002c0070d721ad40028309056a0ae400c81fd05da009406390bb000e001418482b903fa00940f8873d0cc202c40de863506d6170c0158127038206f40008cf119fe33bc674824301be0d7c1dc4025800e001418482b903fa07c43308025016218d40158127000233c48428cef222900ae0008661024e33d2012c6b50d720c2415a82b903fa0bb400c82bb00161cf40d8806f005600940008cf1210a33bc807402b800233d4012c0c5217500160d88007005602bc05886350b8600146d78dc3013a06f40e0836b1aaa00946fe409d9b8607dc6e88d89018644541388dfe800b00ac05880af0c6a001c330809d037a07041b580e3024e0012071c1c1037a170c39e8db91b4e371c6a680df06be37241dc8271048d027601580b1015e18d400386610052072c1b5809d071e038c093c4270bbd038e0008cf119d20d7c57f409d83961cf46dc8da71afa35346e480c306be09c47e2402980520272015c02b1b860e3c1b282a515fd01de3308427091e01da060cb5b16d21adc3598dfd0aba155c5ac8ffd16b902de6e18dd10d721ad438c402b816e00ac054838f01aa2d8c21d908316a900ae7d4802a816f11bc05b8da7071e2d8c5ad843b0a4e2d546d984830ae502de003802908de15cc05b838f018202a205bc46f0ae615e439e8db91afa030c05480b701832d8c21d848316a902de0d8806f02ce077c3a087df0e2a027c21e87510e3a413c1b540ad8d721adc35a82e9033e02b405b80c1071e2d6c35b86b516c610ec5aa80e1885a117a060c0010b1a339205bc38f1afe345c0c08962815b06c40378db91a2a35f40c080bd0133077c4be89750e8210f48614029800e1cf40d8806f015a02dc1c780290152149c6c780c316c610f404f87150fbe1dec04c40298052375205bc07507c602a2056c6b90d6e1ad4174819f015a0e3c05b8b5b0a4e163469140b79afe345c6ea81810a4e25a2056cd151afa371c0c0852712e9025e0008cf31f56025a04ec0291b6502661ab90f080ef177c31640078006006c0498006804b0d7c06f82fb071e07dc5818b0f04921574012874e800f001c058870107ce001c05887011c02001c058870101320dac03b81c10cc2178c35c86b71b6e35746fc835f1c22172c5848b3b0f16059c16b819f12c101de04c836b000e02c438080768133001c0588701039601fe1b284550e15001e0018007001b006c1f34007800e0bf415c8019001a01f606b846b0169003600382fd05720064032801b1c02006c006836b00ef01f403b870a80fb198c279845516661be46fc406581ae016623680b4801b001c17e82b9003a006403e4009a0d601fa003c00d000e35dc0d883e6800f01646b481b50012001c6a14059836206bc5828d51000f413c003400da026016400d8d7700ca02641f3800d1c0100963da8729024d00361b5800d080a017c067802501370d5c04e40778a4e09141af8db2804b0e3c5818b0b087a149c6ae843f01be36dc7078b3f03ee15dc26782a9024e1c9c39287df0fea1ba43ab872f001e0aac0b5802500ee0aec0be80871a4d026600d83e700ca006c6bb805906d60e3c04c809b013b0d646a5409b86be357204cc6610bc62c246db81dd1bf1019600d8dca80c31b2c1c3838b016d00161b5800119e233a467b8fab0009016602c801b1aee01940308093884e017a030c3e71c020e3c03085730cc2178c6db8df91c22172c5c08b8d0876120c5b640618cc2178c6fc8e0f0a4e0182032c059003611b4032407d86ca04ba032c46b1c02383c33085e30a4e038c1f38061871e0f145c0405f8002340a02ccdcb000233cc0678053060602d46e18d651b7a11ec015cdc70053149c054400d801a0be417b8daa801b) (ReplayFast.packedGroup 6 0x16e2035c003000a01840568051012e05ec051806a81831adc35a80e0812f039c04b4061a0220d9c0008cf719ea33a406082f506b201844e48afb04da33c200dd01106d60304039826302be064c39e870b087a10fc21d80d3036a049c05780a301c635fc6bd8d7906be159c822874f0f6a1c5c376809f017a44fc06d801a81c706d439e90110152065407180c3013e403c38782bb10062bcc833873b02fa047a054c0a9004a04fc83f900e827f345c6cc8db9058e00c400441278e7a034c0bd80d901ce049c6bd8d791a5e0d7c0f98035048204ee00790eb0e9d049e0bd80e702ee05f40da873d2022038c061809f201e1c3c15d880315e61cec08fc1db027242a415e8d3481c736a469b8d99222e07cc4a4800c81a740446a38d4f1a9206ac061900f05760af45798d4c818301cc131815f032640440008cf719ea33a405b82f5036a42140308af315f60aec1b583b7201d02de03981bb02ee06440be8a852022000467a8ce9212a339467382f5036a00bc05b807b0e0e2014388809f08ca3ea467f40b780020aec1608af319e501860399011000233d48428ce919da06d40308ce701b604e405b81c719fe119404f870f0e26200c3fa873b0e4a078408f812106a6154c38540b780024044674807302ee05f40ed873f0e821fd43ef87250e2a048404f84cf08c211942bb8cfe80c300046798cf519b61ae434e86b5032a039c67282e902f60b0452e8a55038e298c52385fd0bfe018467f4097815a014435c86b700d642840518096801b036c09c811e800b003405b8291000902de00680550006404405b81bb02f6007416a4077803e100a00dc035001d0036001901102be000435c865d06d600340dd8a8502ee05ec0c8801d21ee030400d874919ee36ac68d8d391b7a0a4c86f834b1b3643e41ad80d2803706ec542815f1042404435b86b5000a006c216845f00ee3802069c34314550306001800d037605ec008801701a601ac002402b80561c2a006c00d00061ae435b865d000a02b405b82930692030416b82fd057200740bc80e30345006600c870a818319740018005016e006c35c82930692098c06080ad01ce038e35b865d0cc610b408b8431098903063308205015a01448088663085a109c1ef802301b235740da83591a821dac6d240b78006001402880cf00d602b601e86b90d6e431203bc70b1aba10ec03b8b10812f068c0bb407786be36da02ccaff054e28f200cc43b00320d64588402b88762c42014c03f1f8d00666a5835716210016000801b1a05000e00086b90cba1a7435a800515f6006418d8cdd1ad235bc6758d651aee17f42ff830d000e35b423183cb0006359c014802b051e3ea46b082e5069235cc15e8a6314aa28bc36585230a3e291c19a839b0fd500ae6b3800119d635a402a80971a860d9c1ac8259139207ec13c8d608053359c6b48afb1aca0be40008ceb2026357c0d580c30052098c14790e3201d00a657d90131ad2357c0d580071ada359417c8d670186027c38987f50f0e0c3402a802903f6446412d40299ace2bec6b286b90d6a358417282bd137a09f46ba4003800600660028afb00021ae435a8029003233dc6ef8dbd0056373402c828f1b360b9415e8a550a4e3ea46f2405980320014014800119ee015404b836707ce000467b80cd00aa0c3412c801300d500ae0008cf7019a2bec02a86b90d6a016200cc0050d721974015838f003201dc14783490d66197434a8b67154601fe1be88ba803300ac1c780190052001402a807700fe025e7db86f11fe101fe1b3870b1f52091403f913915fd01fe293807f1baa431c4e3407780560e3c0148b5b00021a6a015c00515f600641c081b10052404c00086b90cba198435986b519e636e46e1802b04c60a3c6e486950b760b946cb8349012e065c69a8343157a2ad482e85ab00ed025e68a907f017a297452a843d201d00ae0028afb1b96001402a8afb00520004679830d0056004c37882591f6e0d9a015c00115f633cc066802a80b30a4402c809712960baa04bc29101a643ea03fc35904890196010840280b30a4402a803f1fe100ae02a806a8053001457d9013003200a46ef83e71b9a361406181a715f60e04186800700b637741e5809f0e261fd43c3846f223218d2014c019000a2bec000802919f6370c05b838f0182380401d8afb00aa1ae435a830d08f618c404b90a5051e0b92014c0050056109c00280190d7200ac02c8437071e01940688afb0d6e197435a8663015a038c147802906920b94045906708ba06742188483098a01fc08b40e380560e3c0328055214102b657d80e3051e02b2071c055214902b635c86b505d2376483f8338813b07ec11a407f81ca027202cc00500321ae401581b115f60e0480980550d6a0c34003846f0c6218d431b85c300b20e3c03290a504c6094c147870b05ca36b404b807f015235fc05e8d0e8153030c05d8d16812f0344800407f813e1c3c401870500fe35fc6cc8d17030200c4163807a80ff41fc7cd40658d6e1ad401e803b0de20104855845f12d225ac21d896480b336e46be87511b82030c02c402b95f600046798097071e017c186847b16c62d6c318843b090a2d5200cc01b0056001417f80550cc6017c213807f00ca10c42478018813b13bc2b64099882e13ba03fc0cf05220bfc1984077885e36fa02cc3cb20c9))) (q (q (ReplayFast.packedGroup 6 0x5d636a8fd48233039c0ba41158232004408a42a5854a1ee22d9c0d90cca05222d8c2ab0fb516be065808a8b5b09240ed458d8aae15c629885808acf1b8c3e282d90caa0c222b1c3ff01a5157e1fc852d893e0382295c3f901c514a624f81528a4b15447f0451f8a2e036228dc3ff023d137e3cb8772899b091c0ed44cb8f2e0d32264c3e105b1131e2cf859d004513160f881b688cf14cc23341e583ca078c05a44b981fa063225bc227017912d686b869086370cd418d44b3821a0302246c7fb0fb5121e086815288cf126c1a14231802208c20cdc5d10486066a230c549034511560e180eb02e90f66180832e87af0f641eb8666889b0ea405e418586be036c38f818488831d9c1a2443f80a6072405a443d839604ba156c01109c10a8e2a586c8842307d415682a3042110e605e8118886f143424f8fea832b00fc0ca413781ca04da015c1c900a600aa0efc1df0e9910d67dd8234883b040c10a8022881b3eec11c42e788d6001a171c2e70d8a0b8a205cfbf0711101e00e8fdf04710c6606590d083330f4c1e8866680bb017418c819887c71b547d842a385461d521e3c0cd007a13821e2c1db04ba15fa036c75722520ed2004c06d00110f0e34f907a81ff037407f43bf8d3e41e203ec05700f906a60d48da287771a9486943b98d3e3fda1dbc69f1fad0ece338851a872f1a8430243958d42180a1c9c6a10c010e463518528871319ac2d842ad80e20ab20b8c06f02e10e060398440868b19bc1a2435d8cda12e21a8c66d096d0d3633684b486971a7c36643498d4a0e421a1c6a30a590ce6351852a863b1a8c7c8431b8d4a0e5a188c6a507250c2633684b285ef1a7c36742f58d3e1b4a179c66b0b650b6633585ac85af19ac2d7400d8ce2003216ac053207d0b0e3fe87ee85631ff43e842af8ffa1e82155c7fd0f8d071e40581c68553202c3ad42a590161cca151c7f50e890a4e3bf877685231dfc3b442618efe1d7a12fc77f0e7109763df87bc84b71efc3d642598f7e1e8a124c7bf0f31091e3df8736848b1fa43ee42438fd21f4a0fbc7e90f9107c640b87d683c3205c3e641df8fbe1db20eec8130d61076e40886b0838f202435841b7900e1ac20d8c80f0d6106ae40686b0834b1fcc32d419b8fe2196a007c6e9001d066606f87d8818b031401d84e0832f1a7c368419580a23fc20c9c6730b75064633b834c82df015412c416d80aa09820b5c05504b905a602a825a82cb015412f41538cea131a097c053025d04d60298134826f014c09b413380a604ca098c0530261052633985b8827f19cc2e041278ce616f208fc6730b7d038e33a84cc81c319d426440d98cea1312069c6750995030633b8350817b19dc1a440b78752197a056c6710d31001621a8004815301547c14001800233fa04fc00119f9026e0008cfa812f000467a407b800233ca035c00119d901860008ce880b700046724059800233da017c0011a0100ae18790ba804b06f400dc053149100660cd86c70331003628a86928017410c3a9400780ae1072002c003077a000c18090c08007000435c86b50006057c808800506ce20840038cfb1ba2355489c8aff00162bec6e182a7147a0b9414789c9050e37fa005c00320220d9c00280071aaa44e46e88ddf15fe0bd40af88211b5e43340058d8903762a1469080bd001a370c01283091c01002e00380051ba243346d7800320220d9c6aa91391bbe2c9457f8839036a0bd4385815f1042030c0068dc315e60aec81b855f1bfa38040e3800a801b40741539016800f000c0af901106ce00140008073001a06ec542817702f605f40c8801d002e00643a48cf71b9a346c69c80cd017a00bc00d8afb1b7a0b041f3807b061a001c02d8709016a09846ee87f508f6170c3c390571bc9006e001800d03762a1400c8d1b02ee064469c802f02be1d240028dcd02f600740be80731b560d6c136801b1b7a0ae418483e680370bcc05e901d058243ba00cc0032022001400681bb150a05dc0c8815f06ce2084385843d0876006457d8381003602dc06083590055006e35c86b515f60ba40398d4f1a52341c6a6802f017a0b045318a470766002200cc00302be40441b38821000a003405b81bb150a1adc35a809b01c200aa006c0730006057c8088367000a01840358263001a1d246c28dcd035200646d58afb051e0e046de8d9b057a0f9c02d90368033057c3a481a900e620841ad82f3162e2bfc21e903705760a9c5798dbc801b01ac1318003000a0184039815f20220d9c41086b90d6a1c2c21e843b00322bec147838105ca006c04b817b015e01640068d791afa0d6415e8a3c801b06d41c0815f20220d9c41080a9032a003202ccdb906b2016204bc1b50702057c808836710420364073809f001a35e404b8d2e801b06d41ac800c813f06d46cc8d37012f0d643b5401b80e6034a00cc00302be40441b38821000a1c2c21e806b04c60184039809b0e7a006400d8207012e02bc0d281c7015a038c08f809f077e003204fc1a51af634bc82280db027a1c7a006c0c3201e027c57f8713054e1fd469a87250019047e00186b70d6a065407040e38e161a7466f90cf1baa17f42ff85230a3e2bfc592838707161b2c3f540ada022351c6a780c321d1025e808815f1042006405686b90d6e197433086b502ee05ec00e80e703460d2c042823907ee) (ReplayFast.packedGroup 6 0x21f2670c249100d337e194832301691c5630c80790e290f761ed83dc99bb06c4122873e98d318246344cdb8c1a182c5184c7b874a28ba639c2ab0e1d30a661486170c2a29b2614ca8b0c3230a2634c60d0c1629aa61fc1dd00f2097c0c74b938eba0b424cccbad0a7a25c24c4c9891726261429d8998972714f42a18c04931314fc29c854113112e0e3d18b82971b268c2a18c0e97072e642a18970950b2edc5428aac9703032c0444b7f8f5a3e5c3a24b7b84920d725b7c67d17912db61b88b2496d72a841ba89c48b5b16b41ae4b4f8ab61c9259fc49b093231ca59ec6a10b2e182459dcfbf05ad2cce1be88d4902320444bc4b0b8ab631ca584c39b16ad2c161cd8b6496070dec4f54af387362da256bc37d119d2a161b88b1295030df446e4a4b86e22c5a524c37d11b528d62528022945b0df446b4a2b86fa234a407c2530bc11f263e4880e93a7099c2e849b784921f2a4c3c5eb0e9925ae33284e892d30fdc3a149498d3e25224b0c4cd031d1c162ca85e50c1e1c124a5c223027d25267ce874091d71a041a5483d8aae156c61f483b81fa03ec42d474189361d0241cc4a70ccd20d62ae8c7a905f129c09584f2905b03f407d884a905732c42ab8ca286370e6c18d4801849220043a24825848a207417b48238cd219b456b48218376079a40dc69f038e1fe43a248178b620b5a409c7f90d2120460eb88d6901f2a8c1cf8952901b10942f0419b8932066a3f7c4fd11d51f261cd83a312c51c5633683a301fa1c523a5c371163d11862a48460883b089420e440781ca101a2e2c5e50b8906d634085ce830b06d40c2470f8c121fba2c3c39f0f9106ce299870e82e306cc0b841c18cea1d2a0a6c1c10b0d03fe0a680fe8a3f151428f480b837a04c234ac6090d291b5e303873e8d37179434d45c98a7217221d9c6d7076520260bc801f02ee02c422581c50005144e36b851285670c14159447388e6111a403c0fb0e15201628680d882d707ec0b548038c1e0b623fec28d16791fd623d81cd0ae51fce1cd88948fe30e7c4b947a38a661e8a3f7c3e50d291fa653b861318d11e8e2a0853f130d1bfe37f8ee68dc31e8c3708ed88fbf1d9c714813d1c411f762a281528fb31a1c33e868319a11f5e0aa8e1a8fa7166c2ed47d1819e0cc217dcc6507ca30ca179c60f05e61cdc31d424183e60bec12047cd807a07ba3e4c5371fc51f1e33381990f7f168c01147bd8cf23e2c1a5475f874e1d7a3c6c54907561b643c6462f83f605b2316c62d016618ba2e2c5950b8a1a6a3dace21028e3a223d9c4fb09fe140462d47ad8c2a0b623acc53309360c2232dc65b0b051b3e87f87590d9d1eae25486668f47061c0bf8e628f431534294479982921e5633280d283530d7c0d4478d8c3e1b2204dc03100110016002809a8e1b14cc386478b8b2e182416b47898b36064a3c3c66509dd1d863b08e448ea319dc3a847838a9614a22b1c49f0a96158a3c0c67906950e061e583808eff083c30b82f28efb186c0a4477b8a620f0a3bbc49906111db60a58e248ed7050c70d47699c4a04f470e476782ae05440a38e848ecb015402983688ec3099472647578eae3f323a8c3a91f411d3e3a787508ebf08b405e475b8b36177a3abc79d0f6d1d5605880a703d905c6293817087bb0f7433340578a22015c7c644618756067c87384608ea709143d54751904620ac07e88248e9f1d3c41680fb105d1d3e07c80f710691d3633d86908e97127c33342e785ce10ca3a4c5191fd51d1e2cb82d88667181c2ab83330caa19341c9823b06950cce2ab860706661d023a2c6790d2112be32a84af071116f629c85bc8e87166c0a447418a62155c1c8473f8b320e4a39ec3ed07fa008a03bc01100ed1cee023808e8e730c4c31d473785561f92399c1c70ca60d32398c3591e311cbe3c9872d8f3a136a395c5390cda0cdc1d786d2872f182c1cb47298b2a19ac3f54727879629fa392c65b0b01144e2898fb08e433e2417b41a5834a1c7e12483088e3b186c364471988763e0238bc5450a1614a238ac1dd04be0632389c2c7057a39c2388c59705ad1c3e282870d89360d32385c49909f60d321cbc597054e10ec1cb470983621c1e37a86388e0b06c40fb82d88e070a9c2cc84c48e0309141ca44c5898a0e52373d07705ed1b4e352839d0da51b9637286e68dff3a8c0c18e7a8dcb1b9474881831cc91b9e3738ed68dfb09241a646f78dee0d3237cc6f50361132e26581aa8ddb16b418446eb8cd21a443fc86e98f8a071c32882d68dcf3a340c38e5e8dcb05fc0c08e5a8dc3060c73346df8d3e183436ec1c710321b32369c60d054e06dc3b783488da31ee42c046cf80e20bc43ca45878b0e15d2366c68105ed1b2e0df80b48d63007c18b8f8502250a161428e4d04e63cc2142c28704da0a14722469b8c1e173234cc8150fed1a5e207802280af014c02b44878a92142c24f84868d2b165c1c446938c761bd43ff405780ae13c232fc049022d197621d8e608cb709740ed4637809a008a18bc5a10ccd002e1788317001643fa302c3a91fbd0cce12d881f0f5609141c9864b06950cb619980a50659180e1538f448c031abc27b8fd88bff0d6476245cd8b2a0b5a2e4c49909ee0d322e2c5d10b8307843e145bd893216f22dfc25d103d16f627b8197069a1e5c40d45bb8a8a1b222dcc54501b1)) (q (ReplayFast.packedGroup 6 0x34f45154d4f9a9e2ae278cc9110a6a23a276bc681190d0e4e2cb839291e70ddc4794cf399e628ba762caab06fa2332746c4170a2210ca56bcad715591d2e3a58ab898db1a7c3508c6c9d0b383c05e4e7b96420ddc46e4ddf8936377a349c6930e89189e31386c89b8337040db471b8d061c6c1a54e718d061a1459b4e679cce14cc29a8c0e9ccf313c29f8c1a9ccb1a6c5f94c798936127462342bf8bca0afa48ac9150a0231e23a9c7531f25398627e8e609cc728b455a4e618a1223fa59cc5331671397e33387bf8b421efa72dc5a3049a177a6a0cd41004521ae283886a9c4b140448e4e1d8bea285238dc71b09b5347e32c83389457347c44a47f794562ac2396c72d0fed386e6bb8abc9bf318246fc45298a1a14a2707c215044a008a705c2530b4210442ef4b6d96da2afa704c3e516f61c3a700c4a5062d2a6e30b8609153537fe58d8dfd86ee235a525ca4b15612cf658f871186ee236a162c37311bd0afe30b866b057e071c0db8b3d0fc607c431d82bd1bdd0afe15f87e30f8a08cc38882c51bdd1b3e17886ce9bf70ddc4674c738cd61a846394df98d223e5c3884df78a0e13e447e4df18f8a1b8c3888df1069926de15784da8fc326dc38747218e421f8264bc593071131761b989de941b325c62e49f193e214d45064c518a7214c46284df58aa20f0a6f9c5f3069641d43884df181e6081c06048178c9a0c72165c20701790afe2cb863b057e0b2c40b8dee95172a2c303860d0c122a3247dc5570ab623ea6b4c5571ad120964128def8b2e0e526f6c3a114b137ae3508fbf0e8d1c0629c8531189511f60d885970e01116e23e845a9bcf1d4c1c94de586a226dc3a344538876114a639cc73035533d60f886d698d319ac67a4c2998d230a26f0c66b1679377e24c8bba88ef13b427784770ae537760ce819f0086045a6edc4990e5d1a2634484da9bb3181c3068a5e9bab12947d14dd386ea28f26e8c9d706fe23326e7c375114d1d5e3ab857e9b9b141c46a4dcb827216026dec2491b79372618a89dc9b8f089c0934dc5894a199a6e1c7971b7b36f41a64dc18f4a0ce26dfc109045e03026dec0f31fbd36e63d487970eb136de2ad88ea9b6b0f8409f4c238a7e308a6d9c515015936c636a800c9b5f1a141a54dad838e20641a547338a7215fc3dc86e30e6536ae3ff82430ba1336e2cd8cda9b5303ec0d94da78b36049a66dc4170bb5304e30d8788958f105c2ef4a7798263012532ca650c32182c53b4a65981618345324a3999b62b1c51c4da589360c72063c19d0342031c0454c05980a14ec2988c02980b301429a8c489b4719343764c218ce6166c3334a699842182c3068a689843308430c8a869a8708a409f4a799a862af23f4c7e90c0e183453c4d9f88e213a26cdc5390a6632526ccc67b18cd36561bd83711391364e1bd89d89b1f14c46274d8b890a1b6a5a5c6790cfe19ec5a54d898b320e52574c5df0bb609443184ae18d76052256dcadb15d2154c5704adb8ab6155c56d4d87837e0672563c619158d2b0629d8531158136162cf820486db0db41b7837913910db6453836d10c535fe33f867d1629238e29d853111c535f627e850911a135ee0ce81a1018e07b2651c6a30d42328a6bcc6a30d422f426bbcd3d16460dbc46f45218a42117a6bacb1906de2352402c49f0a9a2012199c43b066535ce24f880494db29b4305860d0c0e29ba626cc4d0c1a181c54e4d719ae2182c3068a709ae32a6c30c8c389adf18343038a429adb094c2cd85dc9ad735ac305860d149d35ae52e8619174535a62ad8bba9acf14640564d658bd618e26b1cbe106e22c626afc3f91a4125a631089689abb18841ff81489ab7156c27e87bc9ab30c343184cf98d4633e26abcbf70c262972626ccd30c262a6a61bc5390a62313254cc55b1fc929b65368c370c322a626aac1d70e4932f61e7844894db18443098a6c951732f4309860f151532f665e86171531354e33d84b49aa304bc2794d4f874229724d7c61b027d253e4d78617129d2c2e2ab8b0a9a9b1b547f34d4b85fe190a6a4cd490a6a14c46124d49992a14ec60d4d4797aa14c45f04d43874229826a0c5a30ccd34fe2ae855718fd2b0e561853515c534f61b8837d114d34ee69d8b9d0a6a2f2a69dc5310a762e6a69cc2d71a6f3e5c3484d35979a14c45ec4d3392ea14c44bb44b58cd212d2697c55d18f134ae1bd837d10c534a629b853d1795349e1f080d29a4b346c5f04d238b3e085c0c94d218c361d0a61ac6790cf630d24a6c6090c1a2532678c60919e1347e1bb8aa09a3714f44c04d179a2e264c29d89ac9a2f150c29e8c24983b307429d853d131534566898b9d0a8625da689c53b0a7a25ba60ecc1d0a8626aa595cb2b0a622cb2687cfc90e89342619382ec84771cfc11d88ea9a0f185c0e3471f8e3e1f2a682c49b1a07126463b4d01841e08344de4c7b98f6254a673c3a319cd33962a08ce4982b14cc29f8c1499ff185c52e4c938a6614e46494cfd81e60d12581cb03180133ee2998539179533e624d86ec99ef0f942b34cf5874233d219ec33d0fd5304e299853f0a72304a64bc5330a72325a67ac20f167933ce1be887c99e3183452c4cef88d2111a5bdcb7b0f9533b62ad834a99d714e44af4ce9815e079a376c66d0dd933863368ce103b5339e1d0894499cb14e44bb4ce386f2) (q (ReplayFast.packedGroup 6 0x102282bc66d0cde225a82ac621027d41462a680d29f9717943408fcaa09f19dc7ef86b90ccd38a611f8934887b034416a80e5051e38a41b2843c9c530344213843105aa0a3c0728e2906ca04ca714c0e500a636cc1b28e289f4f396c36b80229cbb2fd45b083af163938a65158e0f094a13a2711ce23050e0a0413a8f169c47388c13382791e61388e792826d1e3533361298296902f155c7c487a5102e0d2a65bc54b01c5287606a8590943719b42a081c6943317c46f54a179cba3a3c0c08e928bdb285c2f68a1b144a179450f4a17996e287450c85eb142d28762f385f1143932de2f785f50bee32da2f6cccd198617b465c4ccd8bd217cc6664409861e18c20a2c14302ae056c714412181be04820a0c1451c5e050475b41598796118c204414582b205147114ec18a2e1f726bdc33706211dae0a781d10ece1daa005c1f5057a002a182c3571d8108060e58fa683870804182816e833b35ec0de819c81d703ac0e14117807a045a826c55b209723440eb89728bf72f8c47081d71305174e2f385d2817317ec05c504981ca04ca823cb1106e22aaa81cc4170bc515c62a9857080cb01340328238a06b089c6d5c0bd15131afc7ea4a7388460a623d8c0f906b91de611386f38b361bae05e86c503251b5e2d084190bbd1a4e2f8860f0af719ac375864b0c922cea2b2c10d0c090e0e1c188850a062202291ca7b1512141444743838a12141c53943178cee0c5a0efc357206a077c1c143b59f0a03621cac6c702a50e2e1d6823d06c9090e3668243103908fe36690750d3502a6054829683f30e7c0e3406d8b3219e4350866906ea1bcc34982f70f0206e41c5863b0fc61f9411982b10dae0e542e785d105f2134411f806d054e0ed46d5877880db0be40dc81f90fda148c2b281c7070e01b22b2c4d108ca15ec2b287b11b57418c22c438b8cf2166413685d105621f946b241f9871607e4036c06d21fd1a4e2cc86790d261a441368daa9f73165c0fb824520720b5a6cfcfb91b3d3f4e7e9833888fb19ac23e465b8d4a075c1cf865a801f0f2401c800e88d307ec0b7445988c64182222c0cb08d211640448015088916a6413836f106d02e62d48210804f02e4013805ca08b14ec2bf5043866a0e6c188503f87f21df281ecfbf0f591bde37b8690a07718243e282330b9a40e6673820705420b926f7c6e30eed36fe1fc8742848317647f741f3874e3f7a09dc1f3027609022e2c6810b890e4e304839299cf18246f74ce5875236fa4cccce5133131ee6738c7aa06f188c4a547478c121d1a28dc6210a3506ee31181ba9017039440546b180421ac281ac3570481341e3358d06a06715fc2df8fbc8dd319ac37450318a6a06aa817c67d0a021a42815c3a7204b087c05e50218292348c39e501f874e1b2239ac537093603e41a687350b0d30e680f8cd30c2230e280fc6070c1630ea34cc6990e8940762ab83b6814f029405386309f8b02bc05886309daf04ac3c34e1b84a635de095836895870a3c1b44ac195822b0a1f9c59d07e6052203dc07b173614fc5d54d639ac62aca515ce1b1aee28aa67cc53319f11e3e3c780029a7f0f041b24c958cf23b5a10dc1cd078106ee2cf821b032505ee0dd817a91fb34fc47e8c949ce7167c7394d95894a0f7a3ecc7d91b290c8617582ed06420ae279ccd2b1f893c8e5cc8dcf939236e61bb886297330dfc6e747419b721d02167c2a7059d01ee29985351731016e04b807b00b52e1e35186a5170d3c7630c860d174530962a882f495bf065c56f4c0f984a316c29d8c0e984b14e429f8c249ce7186c0c94e6d8d7e190a734ce691e7239cc1638f229cd339a415e82cd1cd939a673482c11e39406e528853914ad0ad617e82b48387070c0985017815e441a195cff906020caa03dc10121920b0403d41fd83fa0ada3dac7b502a204f4714412f838603ac0974231803a08c2809c0db0241112e2258002a0230da41b2900f839204c26eac6730cce19cc41c8dd498933ef41db8c48904719bc4114ed78fb23b5a7fec3a91ff9403625480e91fbd402e1d487871fbe13a40e58103025d400618581689a5734ac44a837f1389340e8008a9e98f331e46818c4ea0130e745b44ffd9ffa3e8a21fc365087e0da27f8cff11391364e557837b13b531466c98aac941b3144506500586d2400e0768666a003335c1538b969ffb040c7ef4ff7832616742cf80c10967040c0114319875212ca023c04706313fd626e86669fe30ebc4e74fef861a05a27f1c64d06113f665b383af164523f62ad8c76907b20f447e4fd78aa62f5a7c5cf931f152c0e5818abe9f9b15347c28023020a054a2b9c7f503ca15ca7e4c2f50d9a327c2ab8cac9f8f2384600837d157d31263408b4892132d2c34848fd9882157462448fb91f624242ae88fc9227244c2a989069f8b2af44f4837911bd0b1659182c513d13eee5ab83af16250a16142828b050e09d47204fb781d2199a738c6791ce11cce336873288c30de4470401983da00621b1cd6916b907960e583628103079405a808108c13eae2b58fa1825a13ca7cecab10aba2aba6cac67b19112dae6ca8b6a9f273e4c27c8f930a0e23427cdc3ad05ed3e5e28088f49f272ea428088ce9f23126c2998dc09f172edc5e384fb11bd3e0e277843d09d12dbe3a28b6f0d213e062f88a80991719e433e8c8a9a7b) (ReplayFast.packedGroup 6 0x24e33080930bb531261d48ff6834b19b40d248259fc23122190c61f064115ce304882488f711ec2b94df38c1237ca639c61518e5206e334881a857f1a8415f4e098a7e382225cc3a30971101e00884068fb319e43ec41af80923f6a090c1af024142a608581050f7d429646d81d712f9159e29d83e50a06159a819c55b20653af609e8ebca1470f843d6471d8ce61c72850c67b0bce185c25a509d8c2218e284dc2550409426633684ca8e5b1cb43484dc18a6e059c6e0509788f618c284ac2231e2d33de29f8cf692af19b44ab5093882e127c274509181f21bda365c46f0d9516ee33a85baa11f0d1c08a418b81fa15040c54b6d96da300200dc1c906c2006a67fc60919fd20ee2cc85d08ebb20ec5dc42d3874a01e42a1875d05a50b8e2d182b8812b0254171508d891e1472845c3f70ef91c8639086389fd3152c06c407180e2424a71fc4ef01ca3e0a6aac33507360d122b8c53d1aa90c2e1b3836906163fa2152c587054a15c23f6c6a5066e1fb2220c66f0a72141407d8e3f0cde14e407d84409c7f19642654e1d89ee3872138c2711c7d42261bf85f506ea22ba744c0f701f625c234bc4ed09d204ac34b4d1f9fc220643b887a71a3e0c42710c945073a258a526c3a5073e29322d6c66d0b5906a67518e9f1d12388474981a91d35421e009801d022533a60528ce883f3042408187be82c71a940fc400b81860e3c005407380e6058a842c2a71b1137960d5865105b135061f28de4946b03a451a4317862e3502266c39f099a161a5c0c0431701420e47e8cb484e309d41384e3f84e209cc1338e3ea0cf008415b50218a0612d273ac01d002208d22a3c61d0db2151a2ddc6d90b7511f6304847c9a13187c1108d089a87408469184c70e7a350a737c3a7018139ae09f86c5018138d61f287ac9c571994117840101821b1408f4df7817a0d9c115812b0045324620b880e98eb193432485410995311e2d084190bb5310620b875a959b19e45eb49578a8203e4265495592aa03e407d895692ab268407b8ad4922f245c4cb80f71599245e07c80fb12a91ece3d98c470a0e142462042c1922e419a15ec2c11cea39ac15e8e6e988f1ecc63f87b30a0a311a477cc750ab632423f7c7ef123623dc27b89048fdf1fbc6fb88ee8fdf140c3f74d0d9a1a3af40a38e349a1b055c0a18e2a9a1702bc0b449619a1634344b0507fa0b2024239bc60f0bca165431c873705b11db602a907e828b05143b64b93874a186403c85431725407e33b901e9b13181c6c44cb787ea32da1a4c2a7066e0ebc1ce83489f2315340a9842b20a1387624c83e50a7e0c226cdce1d1951316e115810f018126b64d685410a7a316a6c7cd9b1b1e316a22fc6bd0d76049422f4f1f8d4619b47c8434b91fa0d2a3ebc62304461e223dac7b5029605743eb46cb861e1b2a166c8a711c20ebc45d42c185823cec1638f2485830b341608f1ea1030c0c320832ea0ff07ec31b4fe99fd205a2839c5d70ccd18de0cc86368397072c09843298652034414f5009817a3f7c7ecc04902253f268048a6295e72bcc55f4f1b919a2aac1be8ba69c8b0bdc33c8fc89c732ee45b48bd70e6a260a3b5c76b1c7228ba720c61f064e41ca71ecbd90a062eba71cc76b073a2a8a689cb1b075e2d7a38aca3d148e0ebc531462f90fa233444a88d51096233c689871482cb18bc0b2476d8eda38cc0a38eba8edb05743b64cb982ba38c2519c44d022606424a3cfd91801250e7dd850316320ebc5ae45d38b2a174a317c62f053d148e5db898101fa2af21c1c3830a45220609684ec8fe71fcc440894701f6250a440c0f701f228ca3f9c881108a03f443b476b87420e6c52347698fe622ea120c1cb06cd001e23c82410bb20084003428385f632e213bc04d080509c61388f1b051638e2138c27f05023912135c86313be075c49b426984d209ac13b827104d209ac13b8e3c84fb271468089e084d709a413e828304d63902138c2711c711d9e3b3876b0ed141f62a08543181141ee20f81488e4f1c9c14e505587ee41e278bc3f720a9385e24c84f90699285e24d80f906991b863708a169c2b0fe46b9452b8a8a145c2954de787c235ca53fc43b0c16379c1c84727843e0cba2a7c6250a9d0a26129829c84ef09dc14482831e2d058e231872682c305840b18a7e9c27385483d8e13057a385a83dc2c1058e38f2723c49f0a1613ba71dc76f2085385670a8e3b059a391a83cc62102911e562a583ff0f2a146a83ac6a10c16150c0e34d379a6e1d1a4d6c9a30a7226b2699c53d0a72266a694cd291a65032617580c9011141ce1d3821f05c941c61d2853d038d41b61f28746a0d717c446e4585837e0d9a091c0db0245117622e85849bd718246f540578ad2015a833cc550a1223c248bc5030a0e245a48ec5030a0e2462489c30d05390c8e191824f053923ee47d891312394196342869f075e0e7c373506385ee41d43c5456f839a15ba7dcc3131f714186105878a9e6319d41b28369039240140e08130859f0e7416745678ace204a57ac043011d2a9e311822d0f111d86111827b8c46064a137c839004509a613487611c7d09a613d826f04d23c9213dcf1b04f63cc251bca37154e0a9c57a505f8d861b1c17443b58a9a0ed282ec5ed1ea5112e22583cf0005416e38b85450a16012c06c44d98eee126426c505988f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205c0db409b886e2e9a03fc50f12e100c60ea87f8801300c400583ab00fe037434583a70d8e0e640048a2b086e35cc29483fb06fa34a4352868b0cd242f451688d302223c6c0b380e50c2a0d9c04d81b6801303d406e837d119e03741d5868b074e0aec28180091f8d00c600583ab1a5203d403f86a501ba033436386c507320dec70a803117562774281894b212a2f441f08b9b0c1616b2018c6c701ba38541bd800b075634a407a807f066a1a9406683990576030c0b3803081870eac3628971018624dc24d8223024100c61be80310ee61e5c06f88ce80630df41bd85a7066a1a94334831106360be4467849b0a06037c265879b0f2e097c3d48467052206342fe8d550062084207ac0dd00162cca03fc07f01bb03741d3800b019a03d45518ab3156214240eb858704be1f042c68abe81eb0e9c44a40df8a061c3206ec3a70756254a066c00b07560e9c06f80f501ba03344a940dd82aa22742818896819b03340a783a701be2252066c0f5074e037c06e80cc824304fc3c4819307c225ec2c9867b0349037e1d5882d01be03d636380f30a51037e1d580db9d12233a066c3ab074e258c55180f71175030e4bb850312e1025622e8094817315ac44040338a6e234a005c6b90d820e9c1d5803300161c5c7f088390221002e38b8fe107560e9c618800b09ea42b450e4033801613d401986c70d7e16441d583a708ca06f40df851306ce28aa039cb2506ea27aa019c00b07560e9c35f82bb0aa200cc4698bab0a0e01be0068bd4806700cc55688cf0a260df45db40339af213d435f84510d7e0e6403780331176141c0068b668067126c299866d02ce0ce43d487af1fa21e5c12f82930a2601cc33c85071a3e3c7c44a83b1066a03f425c831b068a0b0c1a8803306f602e2039c52311be056c2c3406f91c2141c2898c0080a715040b3849b1fa635ea007c00f12c500e610982210045003e0078982806b0d3c1b3400f875e2562005c3ab074e14440058a1d083e1c5c7f0811101ca391a005c4eb0a220eac1d382bb022a003c2b5856902ee002c02984e7006a3a3c755806f0b121b84749844505b60b8416f845d034e3ab474e8e991d3e3aa423183cb05e207d401c80c302c21b3a01ac3ab02ee0e9c06680db02ce3bb401a81d101bd00d61d383ab019a036c0b38177022a1b8422282db05c20b7c06580b505de3b647778ee31dbe3b6c061803503ea04840e980f500e5048685b889481b7245c47680fd1135002e1d5800f0ad605dc1d3811509d614440058ff90782079c18780da8017003c2b5856909d6144400540df819a037407b90b681bb2ac444a8735155903361a189671125002e1d58177074e04547d486e1088a0b6c17082df08ba032c06680b500160c3406dceb31dea05fc789400b8016036c76c8eb71dce3b7c76d8ee31dba04e4132818481b701bc0bf80dd1d763c147878ef91dfe3c3477d83c9006a0d7c132813a80173a4c7478ea31d323a7474f8e9b04ca002a066c11500a201543a781a8801f0e9c1d58115019a13ac28884cf0d8e1afc15d88210b22119467480b1037a06fc0a0856100de036c76386ff01be048422282db05c211747e18f651e7e3ca47ab81f5001d036e28880cd10421afc36383ab0b2233a423280b1037a06fc15d83a709d605042b084f1022a0b341a9836b0a4e3de426783ab1d663b4c0c180db02463a0c391844505b640a47ba8f47071e05c22b0c4f11dce0b3477a836b0a4f1764247863282831b1c35f859108ca06f408a81411d6e04f474741418d8e1afc2c88465037a13c408a814102ce2ac47d8800882830d0c0a08b5a868703dc07c8aa482833abc2938ead09063eb2066c51107561b1c35f80cd0b2211940e881bd11c20d0c71c40cd8ac213ac28883ab074e15ac0bb8b69019a05044704a1d893e16e20a0c0f717ae059c7478115093e16e47f0842d022203940a040cd96d2144406683ab0ad605dc2758ed902ce2f5a066c3ab0ad615842758511074e079c0668b690ad607440bb8bd711c2059c07b8e391c5e3a3c7f08c31028e3ada2b0c3a7157d13ae28883ab074e1afc2284465943a079c2c844519f6242f21a1c49f09d616e20eac6e30e19026e1d68e3a801342f434f8823073200245ea8bb70a462d9c46f853302ce126c50b873509961e4c3cd81d303aa1e943b7825f05220d0c19c90430972355423283b108a2026a004d0bd0d3e208c1cc867906fa234c46788bb0a66059c24d80fd069a132c3c9879b1f121e943b7825f05220d0c19c8f952086161c25c8d550ac20ec4228803101760022410c3ab0d8e1afc50e88210b21430e07887bea18319b43378aaca17f32cc2828c6ea17b254c425837d130142ee85c860f210142e64f38abb06f2237285bc0fd119d259e85b896701f6212285bc0fd01ee22f2490cbe90c122fda48fc91f12421824496491f8c1e181c48f50a5a14a2f72858c42b215b107c3c350ab8d7e0032840cab511ae0de44f0505b9cc62faa689cd1317d9409e47e8ca499ef185467b46cb81aa1b2a0c5c3a30315285e2998a1690771a0441d4ced8d0633b2167c60d059d174e33d85d29f97183c7e544b98a8212e21c0c463070138ae0878e2a98b70e9c62d4ff781ae420202dd02700b5157e286855e8fb31a2c3ec4fe1893e416a7edc6610c5a177c23c84710812000a22ec0cb08b9) (ReplayFast.packedGroup 6 0x5f40f5836506d2072409880e501da3b020f5c1eb083a25842f88abb20562a2c5b28f870d4a2ed424c84de923341ac4b0431b81ce05e20f5cf8112c105f64b085e70be22fc44b0831b12c217c448c8aa502fa2a040f58aba954b10744bf48318d4a20c24bfc31b12c110764b0841d0be225fa20ec41d12c217c40ea4919954a31f42808918954b142427e89028533105c1298e0b12a2324472d8ed712d6008c84b8067060610cc0268298953f15747c4878094e318641694a1d820e008a4b0cbe9143a25824abc49912ad28d60348288943b17dc4f089ab84a60d941b481c907821bbc1878289101f109c40749a184aa177a20ec3a90c0a005c05e8253083a0d941b486d7201d25de1298c9106ca11bc20444298d3e1a8466041eb9c16094c815836506d23fe422a81c903d60f04377830f05120a5c40790af08521cc44b3c0e50dc125862f58be492a74014808495184a62b1a48bc24b042a0a6a476cd330a8226aa455c5412131227636180d8912f12943c3488181ce044a41fc6cf07dd20f6283909081bf0e7c1d7901d0aae059c06f8818906f142c50e4833874a341a418c39d1a0d15ce15385728ef7155c3bd43bb82ce14dc1dd4827854e339a410c6db0ea10eee0db876f0775205e03c8960902712fc7d8475382ce12743a9839690071f0c0f88ce68fdf127c3c347c79fbe064411282150d8e1b3c0a94325863e0c9405a41a1837a04d20bdc17b03411f0672c81471da102161d58084833b03ac0ce47bf8496008a0e2c1c51b0d0bc631285a880a30144178433980a20ce2148c051052109be028826e835f01440d7409b80a2026a01cc05100711ebe02890a88d97014436547a980a2337a3d3c0511bed1e6e0288a348f3301443df478780a2397a0fcc05103f11a5e0288696862f014418b463780a218da263c051098d0ed602883b48f0b01447d3477580a2350a3b9c05118911d960288ffc8e9f01446ea473d80a23f32040c0510101116e028845a8e630144707472780a21f1a391c0510e791ac602886b0883b014420e471f80a23e8a05ac05101691bde0288f8c8047014401146cf80a23e12360c5f10d5e0f942ec864b0c9a1c7c40145fd8a7e0f94055864b0c9a1c7c3d645d999ee204a2d9c2070b6303cc0c844df8a0e255a175c167142e137c6bd40858c4a021417545a98dea183c7dc863a872710ec1c9458d87321bb22c3c0511d0915f608e8d4482f705ec0d143ef87de3fa2259c051021212ca2b3c2550bb9158607281308ab3400c0984555828e395a182ce2d02ae3afa0b8c171060a3b0a293c147028638da291c6490ca61bda287c499213113ae24c87ec89cf141c07c807e89ab126426d44c18d4640c2233c3ab010a189417640ab8c2a159a050c54108cd015630a85952079014627384eb098202ac050805500a21c9c26a44eb8eca16a441944e7898202ac050805500a220c4198828489ab0154028829b04e220c2269c61f203d13062608765106d13062608377104d13060ba883e897318246f844ab8c0e18e2246c53702c5119e27c877688c716542f282d888b30e741cf895088a318841ff854b0f31031e07780c6888b0fe428c8fb10d761af42d943cb8a8203e470b43c98b3e07ec0c94017803e005c302841d01790e4e3a383818b620e4a0c5cadb03162b8a1bdc81b16050d7e5e98bdf0aa62f121a7c83d17710d0e2f989e8851f00fc14790a6867313bc3c3866304dd0cd62ae8bd4863b19ac3368c6084cb09944d0431b8d1617c412342f98a2e151407142f19f0a034a137cdc504dd0bbe3d987ee85c30b8426b84d31ebd0b867b084d51ecd0b7e58a8bc706ea276a16dc49d17550b0e26d8d691fad0aee29b8baa854724dc4ac837513010a4633290c284cb1e8c2a18c0c846f07ec04e81f3046d096e4e489cf075e27aa123cbe917fa17d44f3421181ca427c09841f5a0fe000a0ecc4c11f69075646e837d1575074e0a3813d1c3d06fe74381511c4d06a61d3821f01810406159810106c9069e27c8f96834b1afc32180d721f5062e578855d15b906166978ca882ff19d41514177930e12346c4417186b61cc20b0cb8d0a8214fc4c94141951e2a7454f823f152904ee4aa885701fa228a09cc139027622dc27c88aa827713ec2838b36827322a45948501166103d66688cd90bca331a061cc710a0a32d204dc6671fbe03a431b409587021e1422c407f8a7e0f945bd8e3480e301c46168619151d01c630b861514e101be54d8a8f0c1a32fa006c7b70afd002e35f86c500fd0026004800b0d7e01bc0068be080df01c435f800900dd01fe19380950c8501c600490ab00e22edc3638e15001242ac5f58071176e01fc30a809a80ff42ac00480710d7e0eac03f8b6702ce1a8c0058d2901ea19bc1cc80c31801037619380cd885a0a7a03fc07f130101c635f807109ea3ec4282800911bd01c607a800900160eac1d382bb00e242ac5b38167130101c669486bf001a126c255866f07322d9c4c0852301ba1c34066904306361e4c3cd82f90f4a097c148833908ce062c6aa85550ab217f40ec81f500e1048e0eb812281eb42ac07a41238a0a1cd2090c66b1bd503d61d38009157902561d586c50446252c0dd809481bf1dc43d383110cb20c7206ec7730eea1e5c123825b0e1a062c2be8da4819b126c0b386a51e3e132c2be84cc8187)) (q (ReplayFast.packedGroup 6 0x1cec2b8851d0f030bbc0f4859b0ce6027c6108fb701da03bc3ef86e1109515c620b85710fa620bc3fa844a8c5718ac12b85dc8e7b108c147875a8e4f039408880490d9704fc0c98401098d1b261bf8936834b131c0728fdf034a0d947fc8b68834b3fbc0d2463d8c3615d2314c12b0aeb0da41b383c9200115c62cd8673184220e43b684e589ca0da22b7cfcf1f6d149646c837d156d137642888e500f2221a269c4d31886140447844d38a0e13e4480417d8a7e2632003c17d091e001a265c3e50b5912fe305843b19b912ee1478432895329641ce8b5e88f7227c8158888887f14e429d8c08883b296c1ce8b608523142427e8900824740247e78838800f001c5ec800717da048c003829111ae2d7c20e8bbf087e28b42b28ab4887f156c28489791fca1edc54f8bcc883b10742a68529021a398a20ec437173e14ec46b85090cd225e41be8ab52056296430c865a8247001c71e800717b2001c5f6869f052219a446b8b5f175e0df429c8ab5205629641ce81230c0a03cc5e6849b0996106e6788be682472d7c5d788d712f2048c5e643bf87d61cf2161c3ad0a49001e2f3800717b6179c00382c3077e2fd21e2c61720e10efe34f85e70522001c33488d916c214241df8bc10ab60df455b902b0aca296c4bd82890c2e15c21dfc8d90a1219a421b8ba10c2a14ec1be8ab70aca196c4bd42c38bce001c1608bf50d3e179c14880070cd223645b08bb10a720b0c4bd837d156e40ac3028a5b01e6185c1ce84cb09362f3a161c5e7000e048c5e74291800e06160c28be50bde2782144ce21073e0e9452341cf8042005411a41858bce17d44f140b78a86301a05ac185191d024e314841b0bb5022647d837d0315001e05a817d000e022420b849f0a1a13bc24782008113123c2b6400792c202d4144817d039e12142498089021e041c0868b8109c21e6405b8291212610cc049800700560da2148c675084a12fc2ed86670c82016a05bc10f020e1e641f5841f1342265a044c17d039e124c2428961016a0a2404484dd02fa121405a8961039e02dc62d8c290512124c0448575093e19943318d79091e0eb433a866909ea109421884bb0bb618fc31e86cb00561b242b28767073223ec14883c5077e366a148cc1d11c612a205bc0b512c205f40e784850512124c04485750942128c33286630f52008a044c42b083e0fec04482c30bbe0954367408987f610ac2d1847b0f3202dc1488a1d01121b1c82f843e858719d433386b702a50a46377910103920a420e7c17d12c202d4144848f090a120420e862b0c7e18f4171856f0a1a1c9c27a8675088e35e40018667092e128c25d84d30d9230a41cc83a903d205e40e7811b154a28d43348d3b038e1e7c40c878111f60dfc56e82c313bd1c9e20e85d506c915be0be841d0c560b8c240848512c202d433a8447000615bc33384a10e4e1ea44cb4727816a25840be8481090a107422380030c560b8c2b787270f5309547984727816a19d44b0817d0902121420e8447000618ac171856f0cce1b3c1fd84dd89ba038a2b7c6750cca168c2d085d5132e0dac070812907f61c9a20ec961016a107412a856f084a10ac2ed86650b42265c2bac4dd01a515be0be80b512c2107412a82890126176c2d08a1d132e13763638fde8127107412b82e304aa024c208841f0bae265c18380e318b6405c3d4441d8bba178433285a30b42265c20e4005800a016a254c5f513e111ee33287af1f211076406841f01c10c1e33a86cf0ccd0b8e240841c848337bc40c41e5882212a483940b7860e0b8a05ac17d09022bc423d81e504ae02dc0be84930ade090405a447b83ca095c05b817d092602d409681cd06cd079605b8af108f615bc0f2857488f705f420b85e10c5611ec20e40b782fa120405b443f9cea030205bc96102fa124c2428af10d1602dc28e82ef0512137421f8b7b000e2cc440786770cce413c859809e901f12a400a880e96f719dc05b817d0512024c2ed866708222dec7da81f296f70694806480f87a2203a21fc4dd02fa124c2ee862b087d13764b0817d09261214578868b016e147414485a30b422da42eb85d516621e6426e81a51fbe12cc8044b6986ca0da40e4802b0dde2b6c5adc6c51cd92cc60088077101f138421944dd874e08ac0608043064102de0be848116b605f420b89611662175412a867705122bc412b880f0cc609bc5b484dd1af220bc334848514ee02dc1b39009075a0e641d38c29036e3e2434682f715492da620b84f1025a10725adc17d082e17842ef862b0cca3e8469f4b3184ae105c2ed8665101d2ca630b89568d6300543584a358cf228d2578c48f02f92b8e56d836895bb276c2fa8bbe95b704c40728fde954b27ac2fa8bec946b19f464285f51415287633285a102a6265e0878a1c834b1b140d2497f8a6614e45be41a38966068a260d0750982265a4b0c2891a55246625986048f531b0c35e864289cb199427285de835f06bc06944df9922137c315891908f602d43d48a3488f715ac23d4919992218ac4a8866504a6137c20b880f9f42107226fc629082a178220ec49301690a260be81eb84a60da40f58364848f091c6408509120d091e27e8e2483d7072437783c1051218ac407417d82fa25842f885e717e105f64b085f10d16091c4bb89610bce17c45f8897f12c217c45e2891904a6) (ReplayFast.packedGroup 6 0x120c0ac823b1eea15447d683db88920f6c274430780322ed400c813f060e14fc299848318310c1e003809b027e006419981a502922fc42418669087e40ac183443f8cd229b45fb8a5f0b3213141538b64827f001c04d8019029204fc1138333157610562f58ab686670b8c003809b02921052108c6070c262a4a0d1c92d0c1a223209fc007013605243348f17042217ac160822906660e4421f81a3017a06441cc86c501e606dc09f87751f120f8409585ad06ce1a347cd8c6683473c5c0d1443f800e026c0a48211082b17ac1be88d88723181c3088c2e866710fc60f853f18a908a634f86a1199508460038f170032026c33481a50422064c114902b017a064453683990d8a03cc0ed813f04920f841ae8bb4845300640038f170452188c09f83e105c62b545768afd15ce05643a0430795922ae425f8ae685c7006454042298032001c3348a8115fa2bb451d8ad51e2e29b41088aa915ce05641ce89488423084462c853b1819084629c8c22834b1a7c3508cd483472bac55c8ac515ca0ccc57c4193923a316428488f482b32b2455c843b15cd05262cd8950819708a410b80228137001c065809b0292056429583f90a2e147c20f84a105ce0a3c108836882b3001c00c80cb013605242cd81590d6a064c6108e2b082a0c1a0c9c0070032026c065814902b2188c35a852b07f2369c885819282b336fc00341498a8a3854003409b8032026c0d282e2813734ac0658019000e026c35a86c5184211dc0c98149082240320a4c2570fa611fc318409b82b217dc4ec8019000e032c6958789045e0874435847702b217dc0d1859b02920fb439e8969154e11ac6bc87650f461cec2248a6d0136000c3c7805a81370f8410e859b0ce6308404d84970b1905660038019019634ac3c484770b3605241f6896907c22a9c2e185a702b2081c334828706fe1d94499888d11ce215c34f8a7082b3322c5078a2713fa17e40d18a07093614cc3ac87d50aba1e4c81184d90f4a05641c84477882e1f4c3ad847f1ab1105612a81938b3619cc3ad85dd082a064a0d1c1a313ee140443241a389f2141c0d1446b87c211ac215809e88d7001c2cd80190ce6199c2358fb701da0d9c3b383ad10ea219443481a30eb2157440a879288d7166c339841704de09543ad445d93da150c49d436b8a7e24e2065c019019606941b5441f824e04fc332889c88033f7c363805086d7006406582e385c6279a191c1271cd60c862ce859f132d0c2e83c845105db198433286730616039409880af03921ea2171c5eb13c508b6391813e835f1a8451141a58bee17bc5f840a5814a02cc24a41a3920617dc43341939f8a10242ac836a81ab166c20083068197001c0d2859b00321a2c4b481930d6a1b0c3628495014e035406880cb0fa6159c20b8411084a107c0938d2b0e3e08bc0d183070f010696235846f0fa5064e2cd907b0fa61d6c23782570c610066247801882e728e43058a4881e3004420086cb07e619cc0a486650cc206ba050c49f0a1602e200cc0070c3606946918775002200641fc86cf0142039e082905081430064003861b034a1dd40088d230d9e0fe40508fa50e4e0384094843106460b8a050c019000e069430d8775003e357c1fc80111a461b3c1b38027032613d43ec83ad1f4a252c2428d7918f61a2c85e8fc71e3602242a183211f79009e286847709d90066003861b034a00644a583270446033200cc0a1000e069430d877500221214073802701d6039409484930b5e0062013c1a5000e186c6918775003e028448c80e7000e186c0d28775003e1a2c24280a10ada08b428e819305de00441318353011210b4013832302e60b8a013cecf0b5e10b42aa802681cf001c0d2861b0eea04ac1b38011006a129c69183c104363e84212869681430694003861b0142002e4a583270016088c22e82ec81431a3c003861b034a1dd4008868b090a023c0f4826306a603c428e80a11f4a089c0c880e501ce0d9c7ee842d0ae3051447d8026814303c411680070c3606943ba84850141057e0158b5a81431a2c28e8011011e07a400f80a10f5e42f2050cc7b022a1a2c28e81e913123f1c85e8f1b0d3e1b840af819307c215c455680a10c3228ba050c66903561e5c2d680a101f222622b8c37d0c5d064e4d78ac305cd03c600381a50c361dd409580f11f4a089c858819281e3001c30d81a50eea04ac08a84a7114203c2013ce811cae3b3c0138ef0864319a440c881f038e09745348d690afd08b6003861b034a166c129907b0eb50696003861b0ae20c8481f859f07f20fcc6958997135e08bc116855f03490c860038d2b0c360c84117821d10d6007c3b28d2b000e0c84116822f0d161214047857103d215d428e861b043a21ac3cf86290c7a1ebe07589668c531b2442185ef10a515d6003861b1a560c84117821d10d615c431443219a56001c30d813f07fa1dcc2428e730aea39bc1d38b81064115d600385711a561ebc30d813f07fa39cc0c981a58c3606942ba47af800e15c43d7486b8e46131c0a447af8c3618a43d7480f82560c2a3efc1691fde352a3d7c61b027e39cc391479f858217bc3d7879f0a1221923d7c50310d511de0e684768f53167c0b483648f3f31542f789fa8ae3001c30d874318260fb469587650d16001c242861b0e86304c69583ed0e3e2a9c39e84811abe))) (q (q (ReplayFast.packedGroup 6 0x1cc0038b2106ee01cc46e468f893e143434784170d8e38fc7ef4853893a15746e048438a1a424a41ac3771641069e0d38c450a0e240a3a5c74b0a06142445445c38a6e300a0bec5c320fa05f226cc4d9133e14fc4c744d98a82150c605426589b209920d7c69f035d0eee1cf83ba8c6311bc318481587f226ba23dc9971fbd06161fd804901c501ce23d88150aaa0614039447b80e61554553847b102b01cc2aa87ef864e087c7208afb052d1f5658580b48e3f0eac0418d08830b1d7c0c247018ebe34f20b2c1650539197621d8a548bf301e40b3865c81e31dd400880f11a790a8e60a8c070a6a312a09fc70117b102de15180b681cf19ec2fc4073827e1c7c073807281e3089c3b940e78c36153481f83f901e2199407384c680e7123c38f813f0c3601cc6728773043a21ac00f87648e9722b42838b2c86e323bc2ab883480e71dac3ea8d79000e01cc53b866906e21d2c52584bf208d1f5638f813f000e3c5c845859d0eca34f23d4c10d0a511e7e16085e71c791d062f38e5c827f123c09f473d9762141c46c40b7816e266a2e1d07d133904fe09f85c30e3e0fe420485548e3f01cc381c0070e06179c6ff4703800e167c58e413f80e6001c38185ef0ace04fa269c4d3126d0dc658e8371156d1c0e4f183751639170e00385f5090a26246bc800700e6170c3148289000e35ac3348b1f147a1c0c57f45c393120a245d085c31af219a40e388191696397417b4093885a016a039c09300e615942aa46cb873a2d72347c4170a1a127c71f852880e7123c039468d8f52229a039c48514ee01ca32cc44d042a2462039c48f00e518f645d839d10f911ee00390891b9d11ae00f84a51f0501ce3478073090a11ac6908c1307c2089c3458007150a35ac5b68d63208e292c23d87410876353a235c00708d618a4317446b800e11ac2fac629164911ae04985550cd212146148d79036207dc0db8f890d1a001c235820705ee344c0038fbb0c522c443878b1e88d730a46bc83a9018218a40798b1b1622132c5894073812611ac1d480731a42304c1f6876480e7001c2fa80728c5f2bfc1ce8a3c8c530ddc46a88db11c222ec43e872b119d01ce314807306ea1cf44ec89e513be1cac4de46299af2001c33486290c7a1c7c317878f0da60e740d586590d1e370a049c48f0126121468a465b8d9614f42a18b2688ff11fc4d2853f132911fe2a08543182111e616f83771096150446742df92b2150458942d388f22cb429e895c8547150429f898a8127155432d8c13044e001c34582a300e6024c26983a51ba5024e334865b1abe25a469083e10d1e15546098227000e1a2c04982df0d3e1e7c40c82a31afe081c17b847f050e0b4a3cfc6e3038e1ddc53242d38d3e19a47f8871506ea3c741698b108e4f0ddc4ac465b8512196c39380070cd225f44a2895913061a840db876f0692258a32dc48f051235e434780070cd2106c0db876f0cb60ddc46d887d0f3e238232dc41b15fe2c6432d88a68f5f0ddc16647a991b621f43cfc34911751e4e2428b108f1f1e3c51f860914811e3e30686171689106e67f841a8beb2a9400385f51fe11e0605e8fdf1cea3f622fac5f51a251cf61ba89ce8e4f25344a7471f800e271c2fa8b068d97256c29d895e88bb3efc34a436b88ba15041b546759a6623b4629463d800e28fc2fa89ba8c5f001c59785f5139518a60038b450bea2732054ce41043e0c9c05445f98cfa19fc59a45c38c32182c549459f86ee2362005c61f001505fe312817e8b1b19d43f745759936154c642456786ee27222aac0071a7914ae52c8be7054e2d7a276c67905ed13a652f839d16c913662a0853f1321024e609821d1a42166c3398093077a112c33384a70c6d0c26329830889a70e944de447f9fe20bda23dccf9149511e62a08cea88ef14cc5e6446b800e2daa21fc1fb02d1035e06b832e87e30fc483c44159f6e044a1c8c39b139d0cce27a843285c703b41b3413f90c617bc46c409b80ce0a6a00cc2c10bd6064a003c0070032026c09f82e307f210241c88415066508461fc82108667001c04d813f07f20ccc204c22706450c1e36780d88423145c28f841f0942128c06541598a7641dc676413f85c6026c00c8007081217ac09f81590ef22ec20acc39115a504fe20485eb027e001c04d850702b2089c815844d0ef235e414482111e2e0c1a0acc2e3081217ac0ac8ab688130064003809b0666089c8158191089a12dc3628fa50096044c072836706d23fe412783db865e0332199c01905c62aea09fc01902b204fc47a85eb11e104fe0ac800701360b8c09f83330bd608a444f84d3124e2404113902b03221134303849901e6214c14488aa85c70df417181590bd623621c8cd6d04a61d6c23c840906c90cce00c88dc84772fdc3058ba482b3026c00c800704a635b43ad847908121d8c04d413f8136006400381490c5a04fc19981590bd608ec21f850707220e642888483096e2ae45628ae508763dd47d6847307b510fe003809b029205642f58bb08723001c04d8019029218b409f833302b217ac11d82290a0e120c1c88ab7060f089c0c8844d096e03cc3d186c51b6a16b211dc927113e11ec113902b0322113408088c710a60c6c48682a702ce3b820acc0070032026c199813f029218b418383990d5a12dc55c8af715aa2bf445185070a22) (ReplayFast.packedGroup 6 0x1fe42758d3d08122c7c69e85650de219a458d860915fe123458b44eb8f42039c03986910ff61fe43348d3d06ee167c46d859909d610246fe44eb8d42159442587c50c121d1c1f084eb117606ac3f6853d092e147c46a46f18e4e212a28dca6d0643146c19087948bfb20445ec44638a0617f200bc3a9002d01b6303806c87a3183c23141d987a207621f8c59d07e10c76334831c82f71bc401dc01110121ae435b803b007a05ea459c6a51b81131635084c4915b19ac6f244cd8d4a13323d3c3a70f4d22ae30a8d408c8b191463a48a98a72408218bc677062d228e332900a88fb1a8423e45ef8a6a29fa0efc26703bd01b62f7806c90eb14fc63947658eca11323d0c0e11a791bf64ac81d7163118f6021852081c303843458319205618f437e84f505121e841c18827073a140c5ae47a1821a1e8237ed02b01c21abc1cc8073114618a42b28827096e02f47ef84a9040e03cc3c58df90f96193437e463da0560c6407088751146121c41385070c79228e815828901c121d6815831901c21abc1cc8073051218a4243882710ea081c11384a90f1637e43e5864d1b7921d607083990179209e528839d16ad0c66070839900e640ac18c45dd8bba14041d247f186ee0e9642583a510f91d2e4ac83a51479177652983a512e513ae425839f117512e65ee8bb30b922f0a18cc2890c5212e42ee83188973094c7ef836506d2040c807431985121abc6bf86910ff21b8c25c84a90b36089c6e383e1063213ac1ce8b570eee2d62275ca510eee294a25ccd7f0d221fe431782890d5e0e646fc8597040e0c64275839d16ae12e45ac44eb8cd2294452984eb148d12e624c84b88c5329741ce8b628beb29741d2897c8bbb1a2c2ee85651f1517762ee839f0fe2140442545dd917614045ac431f96c60e7c4be42b9810a119c18f82b88a5b235429c88ce83d70c7c14b40e38332012c20140e1a0561de407181eb01c10f7e25184a10e62064216ccd130c2e1c52119c2f30a3d069e33b849f0e2e3f84083878681c7038c24780e081c7069c0718232849b3eec5dc42338c5217d20d3c0e305b21a2c71e83830c2e0932071c0e30aca34a2071c1a701c201cc3348d7905b213d44438233090a06c415a81f7163e1e2c3a3820707c2038c087810707be1e642ee41a7834e0b6620d8073056a206c59241a781c2069c119c4851851069e6bc84f500e619a40d882b503ee2c7c58d874707c214b2070c74b04a60d941b481c901c22a2c33b807321c2209c119813112a6007407280ed0b26064410382d9034e322c69c8be885b314bc50e84f519161a443fc87c505b22fa2413c74b04a60d941b481c921c20384545867700e6209c43a81a70262254c0728593034a06441038669096a06c433e81f705ae320a43ac2330e95209e3a5825306ca0da40e490e101c22a2c0398f310b4608cc56d81310d8e00440728a1d034a01440c884f507c2081c25a8fc10cfa320a3d7c07309691d2e0708e7a8e0f094c1b4867702563804398465b8752030216cc5930b42168c16c89971a4d0ee6298853d134d0c4e4cb8731018103864d580e08467094c1b283690392435464841399de63ac478880ff1cb103860708a8b00e61a2c32d8313027208cc38a83b9148908ce0398b1f1afe1a2c09c86910ff208cc57f882716350c4e0398f930625196e07087070cb60384383874b0a220ef403988750f5e3da243ac4171cb60adc039887511e6141c299890e90eb0ef46fd85070a660b344608883054e3d0a3a5c4171cb60adc1de8a8b00e628342fa85591e86250c18947079af22a2c03986690e111be63f186388cb72c4c2998b168ab3406c2ac8c93054e25fa2acc559054e2dc42988b728beb2cac29c8b388ab330dc62b444390ea233a189c67f0d221c1c3ff42db85b62ea215ac6691af206dc3b783770d1a2382126c6691af2071c3fc80730c521d2c3a285f481c31594070420588862ba2070c0e1040a147c17c86650946128408780230e621772102c2f30b46085412682b504090bce1fd83eb132e1b3c76040e1951619dc03986691af20384129865b06ca0da428681c915b643842ac81310d8e1994083819101a6081c1f083f5085e0a7418982f30c76307437c40e180e635e40708a8b0d1e35fc69484b491331e6417e40e189ea196c07045dd849a08147cc85dc8cb7094c1b283690392438479885a30cb62b6c3638a1c8cb7324482c909281c32a2c07085a3042a0bf2070c4f51132196c1f083df01c2038c11286ce87bf041c08789970d9e1e642088cef07bd038e07186c7018122861bb88db119a22ec43e839711a5227629780d91112038a296c417093e38fc296465b89ea226432d868f110d196e334889d0cb628645a085091165227633483771a2a286446d48999fd632dc444c4a1132d21ae4e283a11379031e36186b50cce3edc063485f87362d8217ec24d052e0a6c10282fd00d20cba15acf99056a29cc2f045f79bda2ad22b3cb05157515561288fc5212e3542039c555000e21ac03985eb163a001c03985f710d622242b3885e91131de400380730be221ac58d48879cc224523d4c54d0f5121ae039886b0be237f243ac5031b9921ae2aa886b00e617ac3bc859e90d701cc2fb8db88bcf33142f38cce90d32d3452182a71619219e215859088130fe420448578266412425187dc80e7)) (q (ReplayFast.packedGroup 6 0x137447f8851118a24944858d1910a5211e4238ec7028e393a423c14b02ba389a422c3bd03d20b3406f86e5109a213c42d885510921cac4234841810a345c416c8c9116e0cdc04282cd111e2324491892f0cd61b4a40ac81502ae050c71348159d72051c71848118cd62cea404c9231bfa22ba3f8c8d30aae23523f6c0af01460cba393c72713011e1676581431e111d4e4978859120a2444464892311d21d4c44745eb9a0a42622f3c5e70bd617c465d40b5816a0d7a175cca516a60bac63840918122000a23fce710785099605b826502fa08fc23f405388b221642938911116e23dc02988c885d726e41758b9680a314743c280508f83335c61e8c711c12331a3d8c6810e411dce3b8831d1b1e391440c87c50dc6071c3b9839d1729024631680908ee71dcc3d8869b12451ec63b9869b1932329c0d98c608f0b10bc14e44bb8822066425d85de8aab1e6c3c28555188d1ebe4948c650a0a32b23d4c0c312691e8685f89308f270f946374773993e1c3463245758aea184c308860f14d515d62ba8a8d0c3230aa2bac6150c2e29ba1ddc3bb198d02d605a87730bca2c2c2ba477386e232842a98c88816b1dcc2f280b48ee70dc465747718c26185c661476f91fa420c813855319191d1e54e8cd3172a32cc5a88c6f0e56336206fc879108a21ec442888301be224239cc3d709dd1cd622682191231116622c8a4d12d90eee4d88c9917120eec5a344c18cee10540f784c0804b00947ef471d936232645c4873518c11c4641c889700450bb62cd82ec8e033c440a18ed08bff1f040ae814b1c590f3e1e7847a8a4f2414488855d126902ee05d884086b7149c1ad83571d8d149e2ff8f32860b149c18246cb925a184c445468d873e214a33fc01f002a044a21cc43901810e061c0878a8c8b012c02680c08c5f216445b90651191175e5ba82a714e9170e48d811d168515be1538a7a8a37150429989a883df02f47ef804903dd13ae20b84ef017a3f7c2538fd88983175c1b442eb873e0baa246c55b0e3501fe2f2859500fd0e4e35783930b86261216fc2df173614dc4b7448b927e14cc49d42bb857625c223bc477175d11ce32284b488db19f427e84b48887110c284850717590e461c889c485a3081c16844678916021a20dc7f90ff61f14456440988da13c2165c54105950e4e30584c085bf150c29a897481cf209c28180e685b712d46028669038e22a429f8b9c859714cc4ba42b5854e2d62150c7c505961e2a13ecddf05b5039e3658a56810b2cf407388a701ce02142838b13010a142428080e704fa2c541508b1884fb0214284850101ce01cc58a8b19163620dc21b83e116220e4c58b40e781ce0ddc16f827d10fa233c42583a50c1a150415a40e786ee09f403988e11a7a039c2268207044e235c233878a86331834305887e85bf0b7c69e840901cd0b7e1bb827d00e6235c20d82df063220dc1f088e10e8e119e3e1876f0d190c6616f827d06ee21f469e80e70aca0c6442588d900660afc2478e7a85bf09f41bb887d0d420214039866911aa13f44688437119a14ec63488950aca0e940d88245114109f669e902b01cd05de2398002810b05dc4538177010a0dfc4e44177810a039a06dc82d01b503c60858105098d039e1ba8db88157340413e820b145d02160788085163d02a639c8466810b03c40398085015202ac6b780e71a7a038411386a10e9605dc58e83210cf60b7c25a40ab810a02ac054848901e201cc69e80e102ed0a862a28e1482ef19a44ac874b16222c7483a87f90e99039e07880a9010a1a8469e80e1147a2c6c4ac874b163a428429b8b16815702140788073015234f407086a1147a2c644ac874b163a183429e8d52815334f43af80a91a7a0384073800901e201cc5908b1d1636261c3ff86f50b5218942b74085810a34f407080f100e624243ff86f509562c82042c0850a9234f41d480e700e61b64055871d0a22381a055c0f101ce34f404284871626038458e867b163601cc2ec8792810b34f407086a101e201cc28d848d010a35bc3178b1916262c7433d88a8810b123428d80f11a7a0384039821f09d62c8458e867b02ee02ac15080848adf2c8484e8b10891b34f42b7861b044e12322b7c0f1015218bc28d8d3d01c21a8451e8b1916262c7458d8539214102a669e80e1015102ae58c8b13163602ac588451b9a7a1ea407340f181e21c421a4c56f022503c61a487010cfe1dc407886a10fe2376423c87ae8693039c3b887731a7a089c380851b00e619fc07886a10fe20d2425a47018e021dca3b8c7731a7a03c43b887a1133212245c147a181e234f43b98227135e0f8407080a90cfe1dc43f880730d421a4425a87f90c1a1b8c528887d0f6225123b8c227102904ee09d895511e90d262978e1481e301cc33f80f10d221fe43b887731a7a13ac1a487ff0dea01cc255434994be2ffc1a48b648f2b29445da8bb1210a2d5a078c7730c3603c23b9cdfd0ee619fc1bb887d1176238416685728f1f293c1ce8b548ee740ac69e40e781ce2c7c07387108de3089c78b416d85fe05b2275c2270c4612321e5c61b1f49039e6bf80e700e61a443fc86e30f8a35fc0398d3d063213ac58988a7162a2c741e586f1089a40ac10382270f1e173458d44eb8cd2167c1bb8599119e234424c87ed11751236672877281cf1e8407380730d22) (q (ReplayFast.packedGroup 6 0x6c42d686ed03ee12ba26ec6ab153611e223ac1431e090816016848500321964102862c805b00b40ba806980d20062237c42b015901a62268fdf044a040c034846f0bbe18b2237c30d0c6101a63cc862c805b40ac237842d08de0064016806908ea159405e828f09ba0bbc4518d950cb113761e585650cb20ef426e8085128e3d7c7ab8f691e66172c14144dd8b42177a237c019005a0ef423a80030aca19dc21986451fee0a7c1138199080501a6016846f085a01a2181c303065d11be1de84750006006433b843303321962034c46f00d100b600c8659205600b2240ce5302ae3c22016c4f5003213ac2b28481085e0f2c18e844d1fbe02146bc8d71040e03cc4a38c0f0f821254373864d0c9e4264016448189d613742408ff7122618d2275c62d09bb005400f83bd08ea000c00c86770aca225c28e44958952209c3148e090f1d11c63358470875f0ebc5e4447588ea111a0a0c773028101a624a806908650ebe58a83af16b10b9634f8dac81930324172447f8c1e18545d24479810a251c1324473801e150412642cb8a36313c29b89a285770b2c15d40f59af202143358947035606dc1558f8908e61b3466b8c7101ea41b461e44718cda36ec2eb8c5e840b1684238820482db0a7c0b6829a88e702145f94337996a323461e8e1d18e109965c48b47197e0cdc13244398e5632fa132cb890da62a3a016c84d14f5006600c83b3205600b20d2c4731011037e2c7858b203d00b600c848f003200b406f8207044e069413282ff85fe11e447b854110b10bfe14488df1f162374349880884cb0b34103851103de13ac1328931125238a44914265909e39ec404859f047e23820d2c1a5003200b423c848302c1079e65184391ce20bda0d2c0df044e079c203802d040e069414483bd04ca211c1478f8b077a0d6c17f8b2284cb00b400c80df03ce081c11381a504ca0c7414484f505fe328c1b18439991a31c44ab89b8880f101c09943639ce21b9a17fc37710f239ea132c22706c50696144800f0e2a344c4a386171f16069435385411f7613720d2c6930349079e01680df044e081c1de80190a2207bc27582ff108e01a40f3848304c9052e3168f6b02963b320f3c51109d60c741448363077a14444238d79038e206421c85510ad620940f3878501eb179c07a44398a2220b21b1c4830ae90bfe18e8289001e1c5468989471cba0c6c30b867b0b9a07dc1bb847903622c4c329883c85d724bc4648603111d037e016843900ce006414f829b0fda0bfc37b40199fbe02f417582cd043e00646d98215005a03cc2e182b7059a0ef40f4856d11f6037c7838f41054e4292189c1e90e390bae00c8db3017a00b405681751fbe087c1de822709ea07a482482eb08622052175c9991af20a24545800f0e2a344c41987b909ba0bac23f83af06c50bae0078d79133220cc3dc88191b5e11fa00cc02d017a087c113801905a5030e46f87030625006617580bd043e0a241de8019044e00b418e81e910fe15f414781ef0f0a215437e82ef0f3e26b43d780c30d02109c24284f100e237d242ac3bd03d200b405e821f044e0bac43f84310afb07bc40a4409810e1d02175c0bd044e087c01682d3017a087c14483bd044e07a401682eb03de13ac0a282ef051e1bf41ad8b1312b228f458a8d130afa2ca2175c0bd043e0a24113802d063a13d428e841710aa0a3c2ef81ef0cca02146bc8bef135a251c2a882eb08120bd454d9076905b109c27846dd8e4e0e0e0eb8be0803300b405e821f044e0064169c085135a20b200cc0bd043e0a241de8227005a0c740f48855051e0b4c21881ef10fe1e1421e86fd070600643b889ad0f5e1b7406146fd86b61bf4782487f928e09342838289001e1c5468989470636093430b854110f703e411942d3817a0a3c10f8289077a089c103802d086207bc27582ef06b60b4c5908b2310f31a4c58d485b815e1fb40b2485583d200b41de81ef109220523a0c6e50e4d1c7633585fd1b01170e46188cb117e16f445e457d83d21a7c35285fb179215f458744dd9792255c5dc447f962a255c54c8b2c834b2f140d28957176911ce2f88e7a887b07a434f85fb1b0510262fe871c876f105c7fb85da86271a6447042338a4611ca016c0bd042a0894016805d8d9e08ca016c0bd005a085410f82251fbe089c18986cf00b90c4e05e802d042a3f7c0838313093e215218dcd130e82251a05fc595102100b67ef84310a1a412405e8519005a1214113821f077a07a40428841128e2052016c0bd044a085436780bd043e089c23f8fdf042a3fac016805d820e04cc7f583bd03d2265c1f580d90ada1af47d880851082251c3b785c31e0e3d9c27f904a805b0ef405e847f005a3f7c0838215062601a4207843d08121252016c47f017a0894113821f042a098c7ef810703d20ef414489970d9e0fbc1f58b010aea227418d8d7910aa04cc2b68145059a037c47d84dd1a0e3d647748f071ca23b2440c85fb017e00b41db805c90ab103c71f447f886214347ef90490a3207a405e821f077a0a242b68085189a251c3b78d25102a378c23f893490a715b46bc81e9077a02146148841128e1dbc3c28de31eb23cac2d583ba8b8715b463f876f0b863b22317c62f126921466688cad0ab6321a427c8b5116222bc11f88b8909b31ac3698b78909302144a344dd9af2) (ReplayFast.packedGroup 6 0x39540ae8f190c5d029600c805301ea10b41d386b90cee029406b8215044e18dc2418076814b014c00c83a707d60bcc2d18215014903d600c8a8900320ef41d383a9073203d40b280850c5a31344a38de90041059607a8019075207a402983e1077a0e9c1cc83f507f215d40a580850c5a210436e8f0a82970c6c4a382cd1a2a344c20d83771212142458c40f580321b1407a82270f1103d607a8019075202144d683a7189a0ef402983e1109210f40f486b9073219dc18e843905a6076c0d581c718020924155881906c6105c72d814b02ca11ac0c88731040e325c41c4165810a26b427a8bb71fc60bda0a5c04b02261e6c71f80e5085e205207ac05300320ef41d383a907320fd41fc868f0aea02146bc89471a2e0c4c1b18c00814b064417e899680a70064544805280fb01f40a781431d0d01f6748813d1d71014e00c86c51f4a0ef41d383a90d8e0e640528053010a18b454589471bd2120c03e816101ea11e203ec085128e0ef428b8d7310ae052c3a94053814a00643628fa5077a0e9c1d486c70d720e6433b80851af22a2c4a3807d00b20c740d48215044a014c857848302c2237c0e3881903a605940f184f503cd05962888417037d014e00c81a9044a1b147d286c7074e01f402c8085014a0ea47468947077a05940978135014606f420480528353064403ec019010a251c1d386c51f4a2a2c6bc80a507521b1c1cc834703520c7403e80670f9a120c089816101d2074c1b181378a22026203ec085128e0ef4746829b053e094415987ed1f5e0cbc09b881500f906a628b81a883c73e2c751813d0e4e3b1c09786fe82cb081c1de80b505fd035e14d829f04a21fb437b40a580321b147d283bd074e0ea4363839901ae02143168a8b128e37a40108d7300b202144a383bd074e0ea4083813303d23b3478585fb028639c40b24021810a251c6bc89ad0042071c05288190d9a074a0a3c00f049a0b64239831b0466251a06bc0190d8a3e941d383a90d8e1ae41cc867701ae02146bc8a8b128e016418e89ad038e20640e98363082e051c2198e5b00ce06fe3888c2512d5051e00c83a90d8e035c1d380590d8a3e940a38225086206fa0e9c085180106fe0428947077a07a41698125016a04bc3728980830f061c42541478322035e00c86c51f4a0e9c1d486c707320d1c0428d791516251c0a381a9063a26b40e3881901ae019c3e682d3022603a404c82ef03cd06a60878107113205020a3c019074e0d1c21880d7853e0a6c12880d68283043c183410d87ba008a053c12f0e8101f605382ea80b30f7c069402d97120a9c54740259af2117423c402198d6209c6388c650dbe29ea00cc02d091e006432c802100fa06a415b8085005a0ecc4a383bd00b218b4753801f004a0bac099813d1d9901f6042802d0766251c1de8059004a412446f862d029610c403e4025810a00b41d98947077a016431680210a2240ac7b582b705d6052c0ad80251e1502d60e981be80fb3b340a38e5480b3006432c8411005a0ecc00c8085128e113481581fd1fbe043403e8779080e0ef402c80b50bc20bac1478846816b3f1405a82510ded02d64a383bd016a3e2c763835b0b120b8459b4059a0560064226814100fa00b41d98779080e02144a381fd077a19dc2188058834b0e745b34165925e232449189350ae6223a02cc54900b20a74128863105d620540f1858f08b6189a0a0c28d0bc2029c18140b59f160ef40a082cd016a237a0a0c3bd0e02050423a8ec68283251c68985f1106902d60d28f6880fb00642268fdf042a0894081865908321552016c0190cb201f43f7807d016a05d401640b587da0f2a016c019077a00b403e8021056e02d40a080850aca124c23884dd02ca0f341f49069181e35e41de8f6f1e8a39fc7b18d03040a02942e386e7059229820b2c019005a01f40428565077a02d401082b7028212141de847109ba10e46078d791eba3d1417d8d03040a1a041f2878f0dcd05062b28c4705de14747b540b5803201f40428565128e093481a848507c636cc16c84f5075e11347ef820701e612546bc84f514ee143a052cb8f152a33246688cad0e562d2203ec07d07d200b403e801900420594052821f07e20ef41f38f6f028202d42b68f6c82830fc404283bd081e36cc0a08820843f00642b2824d005a01f40428947014a00840b283f11b660ebc24c84eb1cba1a1c689866b0b2a2a2c833821f080a02f410382b906ab16542e785c105ad087e2b2824d010a251c1f88db3075e126472e86871a2619ac2ca9067003e087c15cc5e509d22a2c6bc80b50ada3d24434855906aa1faa10fcdb3075e3dec7b982cd02663b540a184d71e2a3df43aa814c8283419c7a28d030aca35e422b8d95089a3f7c451820701e613d40a0420598d615bc5bc4165843e0ae2052c02d0822099203ed025040a0f54213885b014a01f40b244eb89f60b321eac411040b40ac10284eb085a0f52275c20507a600b42ed420580321594016844d044e099410280ad205600b4132843107ab029406b816484cb16842ed4205810a251c18e8c0f00420ef47ae902b089a0a0c15b874704ca081c7a2823f1a0501a67ae85ab1e5d00b600c8659003200b403483bd000619dc1eb406987aa1962016c3bd003200b4102800300d2187431f875088732e246638b47151e318421c8ca6895f))))) (q (q (q (ReplayFast.packedGroup 6 0x2fa0decc29092a038e07184b4817f0b0405f8e3c81c7192c33d881117c9030e6148085000e01ec33b8191017a11341cc86b90122038c11e8349007a35e4334848f1312030c0db84f5058238f40f08433080a174a0d2d087069219fc00885a50f5505067ef900903de05941b3821b084a13ca053c28d0c8502962b68570812311341b49111014901ee070808500f6050405384f5034a13d424f8187068e08540838677132e06f41e780910c6d06f624f84f50cee20dc06c86b703821ce41eb820112d5069624f80bd0d721b1c0e080d907a605e42d241418282089410a80a700f613d43678187006e01ec0a08225042a1b3c05384f5010a061c4cb83ef0aea081c2b285dd000e16e444e8887048e1a7c408859501ad061e1ca8fde828302140a081798496069414b4141814e13d403d8191017a1b1c01b8140825f041c0878677004606640a0407b81c201ea052c36503221bbc097407b810a029c7c980a50c0a11340848207042a01ec0bc81868327055c20e4187890638f20bcc085014e3e4c0528605089a0854084820700f605e4241819282f3021405380a5089a081c0bc8f930c0a0854084807b02ae120c1604157847e0e2c2e2407b800e01ec35784e909521074314878f07020afc32e407b89ea001c6bc8a8b00f60a8c3cd81870aa21a5a03dc07b037902960428007014e2a2c0ab8207014a0a246bc82bb037b20442ca873c82af02140538f9309ea19dc0c880bd210e19fc35f86b90d8e169433384430352138c0ab41ad84360d9a0d4c4650b2204b42c241a58fda1bbc1b241878aea19a40e3873d103223ac0bcc8e10a0e2ee20b6c4e308c9059600880e902561a5c0abc367006a086a097c3690f9a0a52053c0e1010a029c2b28289000e35e4545812f0186120c69440c3818612d2097c289000e0b7c5458d790cd212d40db881b0cf630d40f8812f19962e446508397152d054e16b81f70ffe1f6434841518fb212d2053c0e1014d04be65d8cc517162a448428cc0814f2a2c04280a7089a081c003812f08ee054433d8acd0a662ec20a8c6911bf21fe43e285cd193a14cc631412f800e04bc3fc874d0d222f9420e82290c962042097c7c5025e13a4254869b0839029e0708a8b014d030e40d867b17e9029e04282890576001c33480c30ff21d34348864903561e5c053414b8b2a17420a3c67b1bf1030e3e286e3038e1944352842905ae16cc061412f800e19a43e281c70ca21a94350842905ae2ddc10385b10a4503fe3ca8bb281eb0b6c3fc40d785222f6a061c6a30ca60d345b840a7979e2ec446c8a1712f502965d7850711ad023e475903b10310236386835d07ca306a03bc49f07de265c3c1406991be0e0c4c0406397f20afc530405397e62e9c1f28704806f0fac4cb40258ee22a743078a8e80330694530400f80a601a400c8485001d00860108e1f02ae3a42010c151029e38c200cc2270321003e0298019074e0ea4007873b00d200dc03b8021076636c41f181e9026610bc3b3817910890086029848f006e00641d48025074e0e640104037804a014c6a680190d8e01a429483a9091e21240f4800f074e1cec1de83df02a613d405288fb0185003e029848502ea023c02983cb00d2009400c83a707520e640468037091e0ef400781e900c61c0c46f81e9014b029c03e40639ed23a9473e8f0902aa061a01bc01907520e9c1cc802500d2014c1e5808f011a098c247833b0862147426783bd001e07a405284f5006e1c0c031408d96020ca4046406380e207a41de8063102a237a031c3bd087a07a418e812f0dca0eec5db83e5132500de0f483bd1eb63a947848e53090200dc07f806301863bac37d81ad08aa29f48098eca801f003c1268947059a141c07c8146814b39e47508f03029e061a047c06900321b1c02c4069804a0064362834700d2023c6918164811f00641d48069068e0094047908702c9023e034842d00320e641d483a7004a01a41f08a8907ea014c24780a503d2130c1a383bd053e1904420808f1ed5029616c814a811f056c65c406980a6123c00c83a900d2421c1a38053135e00941d3839902da023c010c085063a1374010408f88620f8a034c053091e00641a38053135e0e9c1d486c71ae612146a680a4804b014c24780d700321afc7ea83a707520e6403483e1010a35e44d6808f040e089c18e82d3087213740128cb118d61414257408f832201a400c80d700a60ea4025867f0ef21214201406980320ea40f486bf1faa035c02983bd074e0e641e5831d00d202146bc82d309ba251c21c89ad00fa06ac09782ab0322081c1128485010a023c5d386e5136a1c3c4d1406981ae006435f8fd500a60f2c1d383a907320d1c04282d3087201a403387cd02261214074831d1af2021426e89ad087203cc5d38853013213d42658bb680d302144a381e9077a0a7c14d8815090241241db85d500d1035e00c86bf1faa014c1de83a707520e646af868f010a35e44a3848f0626035c26e83f51a2e071c60088191ce21dbc7de40d780321b1c02c80190d7e0e9c029868f1abe3f541d48347090a0296824885280a7014c00c83bd075203d41d9842d014a035c042862d128e39540d4834711be054475341a982ca421c0c84165885a05b206bc0a500320ea402980f5085a0ecc1de83a70a2e0fd41fc8575010a18b44a38de91ed6) (ReplayFast.packedGroup 6 0x3c6e74059999217a4510402594ca18643068759182d005e3098611137d003e0078059002e0094129836506d204b4870812b0e0e0244031c10f0b1901660128017001e094c1b28369025a43843838190802f009400b8fd50d7e003c12983691fbe01460729010802f005c012807b001e15b43b7825306d20d9480881c90dde007400880e515c60f04363830f00a21f1c1778f78802f0094007825306ca0da40e4901115c6005c35f86c7078202cc1878577101a1192015c981073e2d9a012c025015a009428a8025206a00ac1d4800f205615940ba8605017a03cc0818207076640441598a8b015a35e431684f504fa0164031808d09d20d7c3998bde811b15b46bc808d213215645068f4902ae0dc2046c1931f91018e254813f213101665dc8baf069e2ed47e58bb08057003c02c802b004a40d433b8fd50d660692015c025205600ac33b8107021e40441258fd5015a1acc26180be80b3009401bca891fbd0096015848500f600dc01283a9205612dc5db8bd50a66018a01bc565004b0334815807b006e009402c8037005619dc05e86c50d721b1c33f808d0692012c31e40378056029403d902b090600da052c2270641016602c807b20560644012c227004a081c14480a480b300ac1fa8058819b121401540bf821a117a02cc54b00b1029e29b84cc814b0c746518beb05962ff47df8e64811b1bc401540379a4a018a015c037015a00ac1d4800f205618140848103006e1454808824f1faa1af42d7807f06ce03ac405819e80ff4054820819e806f003c815802b075202f410a8605021203cc25b8c290aca35e403d8019063a00dc03f8c0f03b6092404686590f36103c34b820109dd023627a8bb7011a2faa03fc019040e30a4247807e806f00ac2b283a9096e01ec46f902b0c0a03cc01b87b3014900de03d802b075212dc2b28605091e00da052c019185235e473385eb176d01fe6bc8e6702f900de079807e805b1d9c46f402b805a36cc007802d005600dc84380cd049e03a4007802d006e00ac066824f014e02fc03d902b00e22bd407980bd0d7e029428881a90ad61bda074c225068e044c0748140814f00ac01b800f005a089c25b80910d8a348c7d2824f0eea04ac0b283670842086c417402b806e01ec0b0800f005a35e481582890cee3f7c0c886bf0d72081c10a8227044a01c45f5826f0b26049440881bf0926029c1b48365025a00ac3778b5a819b003c0488369068e07ba01bc00f005a19dc24f850d030e041c08780371ae620dc35b86c7017a161c10a873904021a5a01bc50d001e127c01b818680a70fe420f402d8cee00b40299035019a3f5435986bf0692004480440cd9ace014e81582891af2048c0298227063a01ec0b08d71005a081c07981c7103205f46008c95091e0d2a029c07b024605848158d711af20a240668beb063a014c247876f038e076c40c8249066e23ac0e9405380f640ac0918053019b003c05e86c5024601ec815802d0eea3e94072836701223fe4127904104360334247876f11be10b468640cd87b20332091c07b205635c40168af501e6043c0fe802d00f640ac6b88af501e60814007802d021e01ec8158123028e05e402e4123817a1b140838774805b3f7c35f8fd5205606441138c29040e35e4144807b024607dc18e8161091e1dbc0de802d038e076c1418819049223ac19b412598520a2409241f78322048c03d902b044e30a41128215040e0a2420083e1091e06f668b81259af22fac3358124824701ec8158191044e048a0bec31d036207dc5f5817d0379014e1448d7902c2014a102c48f014907f610a805d0149079e335840a83c72e9c43a8bb683a7321c6328c331c3a32b20dfc283184e17943c941bd83b606c412481f7071219542ca835118c900b66518c2d13622a3c0168b9282fb0a0c34d8cd318761c3c637402d805a32fa0a3cd4900c5014e18e805317f904967df83890d2a1654664407f80fe2ff2052c1e91a2e1164052412385be018a073c5e517e5018e5fe8beb00c62fca052c0a514c1014e5f58053176d01fe5f58f8b17e62e9c03f8bb6814b26045d38069102d01ee815807b0de20292071c52100860492052c07b096e1b140528fa481c319a425a869109b21e8c3fc87fb0725029603d8227010a0644025844d15ea0d4c345826301c2220408980e50dd60d9c1b48ff9049e41041ed848f085610b485882ef014903861fc807b81c201ea061cff906c902fe33b86b70d8e048a05bc10f107e265a03dc07b090a021405b8565017e127c03d8c290512123c06184f5030e04046bc800701ce038c2978d73006f00dc216891681c719a40d881f701c5039e0f485fd0a563bf2071c0070cee038c05e82071bc2173449385091955038e24f86b90d8e199c6b980d78b261322061c565000e07a42868f110bf617f48528679103634dc2978de6817f01ec2478085016e02fc27a8d790aca0a246148007110e035c2ca80c3040e08541128811113a1b3c01b81868187021405e86b9016e064408380bf202213d4042824b032202f4363812e817f01ec2478085016e15946bc82891852001c68a8150816f02140618207016e1814079807b091e001c07340b7810a35e406182071852001c03d8289091e02dc4c480be816f038c26c80b7028e05f2053c6c5049e3fb405340e79af230a453b81bd01ce)) (q (ReplayFast.packedGroup 6 0x128408587bf1e61059e5d5853117590246360809081fb1d143ff86f51ac902ee1f08804814f1a7c0ee829304be071c40c816701fa029c1888f95031a06e41d880ba83fb09b42e2417389ea1a62042cbe3177205cc2e48bc880ab01cc02a8085001e05f64f0837f11ad02160398e6300ab01541cc80bd010903762ae80dc81b32abc1d18972810b1f2402ac055010a003c6e8408580aa3b12018c0310e89015602a8d1500aa1854042800702fa003c05e81bf0d721b1c34f881b0c2a19a40d582ab09ea001c22180d91efe0dfc0fe88d481b3127c0e080d90b26428a10ac4fd11a105f6345817d1f8d035e06b84b4840b2ccc55941fd88da23420bec0550c2a0214003881b02f20df433486790fe20b920bcc8950a122aca06bc6a30fed015602a868b037e3f1a02ac055001e035c2a181558d92212a06bc085000e185402a80bd0d7205f434f866903560aac06b81dd04be206c1d3800f02f205541bf820b11a222ec4258a710d1a37242478bd282ab24dc431807902a9035e41b80d7038105f65c180550d3e185433481ab0556003c042800702fa0dfc46d906d119d05f6042800700e627942cb817c83ef0f941a8405585be0214003869f0c2a19a40e387e30c72123c0ea40418d3e185433481ab0556001c40d8f9315ae015471a80410a4907963f18d64831f165415582b113a617320aac15b02aa063a0e6c20f0af502461f28090836b23ac26881b48307083c3bf881107c2195c67e82f882f7141c40d40418b26254201dc6a70a4500562d1909a802713840bd80c5007e004c87c86b9007a030435b86630082034c69887f3056e365c6ce80150d6a14842248da11a22113c01d8d610306263c153896483930ffc18541bb882e07920d1c6a1097d009e24f8026833f13ec4ab412782d6103207ec39f116503d6341903281c314fc45540dd893a17ba039c0730346031e0398085004a1a2c79c80a5982633341298d6d0536033c181407380e6029406380f1024d03265248ab8818f0fe4039c0250d16031c03990371e7101ce03980c7004a1a2c3348d6b15ae3c6c29289af0a0e14fc6bc876b036209140648ab910ee2aec842889281932a0445d88db210a21f2039c0c7004a1a2c79c8ad71e3626bc1129037004a149433d80730a7e35e43b584b4818f0214012868b018e188c06484f51e720ff43ba827b037619947c9812b1dae1a5c1b3841308460734192829e8193031c1f0802500e61a2c56b8f1b0a4a14fc33d80c9044a1a4404887f90dc60d743ac834115610326012868b01ba3ce2063c0251af219a46b580c90ed60ff456b868b1e3614fc0e38819010a3ce427a80a51f263f1c11381010d8a16d40fb80c6819303841f0802500e61dac06440e1804a35ac1f08d790ed6123c53b844300e6206c07080911b31032634580c881c303d434840c995ae3c6c070853f012102e605c86f6814b032405280250d1642f478d85431e7201cc7e3867901fa08940058d6a81c31a2c78d80e10c222a0207ec7c9096a206c5c340c9804a067c11280c90fb22e0c07e80731f261f2410a84b5040a31b20cfc02501fa002c0648073033e07f2064c0fd001200940428d2b0c4640dc1fe81c90191089611d86110c0e2e8a102c09107c240da048c66901221fe434886491b450246371809083fb08140fe41738eba2afa07ec02500e631ec0b98ad70d1642f42a08f1b022a19a411285071af218b411480fd1d6908a655c889f097e226a113c7751a460044253812b0d2e0b0c1b34225804a01cc63d817314da2b5c34590bd0a82087e40d8fc682e7009463d80730d16123c4c48f1b1f8e1a7c221867902e612d210ac68b06f507f65c181fc840b314427c8d9283fb1a2c6288d93160620043bb40c78ce6031c39140f18cca03c482841c995f606ec0e441f7849636120e9cafb0393414c1b241a995b22b2c6db8ace8347188c3c440e181c228ec30c8ac8833f0f844d740e18c22184c51840a589ea014a048c309038d01ee1808330804b1d7c22686f3004a26bc0528090804b01ec04881d30d160ff401284f5014a39cc070819102ca044a070c48f05dd00961fb83e10512074c0398d79037e19e43a287f90dc60092052c06d037d0096070802514ca1d64533860b15050246144800f035e074c03980a5135e07dc0d48091033e19a40d882450346141c4ec41a390de21744368871210a21820cfc1a30a0e1fa2052c07b001e074c03983fd07ee1cec0fb8679039213d40cf8191210e044c4408165197a02920cfc19f14c907de00789ea839319e4144800f035e0dac0e484b483530a2400781af0e8a1fe40d489d9143624da036c37f11b6236403688dc83a70fe419141c9801e06a20dfc00f13d60dfc470419f8a0e067a0dec4ff1531068e0d186070d9503a607489e8835326f430689e4834b19f4396419f863221ba0c9c2a7024505f64ec89e110c6275c273893682f321f42808a5282d7003c33b843482c337845fc4147800e21620a0c0c500520ba2092cf23058903a60748bfc8247200c3c5405980b232fa03dcb9900f504361058de081d30c5453040cd86862ff205fc00f02d602f202ac3e500a902ce1d380bd043211ea00bc017138218644f940a580e635e426980e11fe6029428084f910c90296500893d140a27bc2fc89d08123122c29b854113f1023624884e080f7) (ReplayFast.packedGroup 6 0x1a2c04c90bd007231ec044800719e6185c04d80a115ae3e2c06d8895155e03e401d819e814300e4679861718f6001c33580a10fee1a8c0d58fd10556060c05b40a1807233cc30b8c7b000e0284557867d01ad026e3458099217a14dc3fb405180a20da204cc039000e1a2c3358cf30c2e026456b809b0152141c44a8fc70742083c34f81ab10223f047e8865709620d12054c09915ae0224003868b1f8e19e406c4099815200e434587f7086e3c6c29a8098815300e467980070d16026c0548ad71f16028444a8aaf205e12643fc86e30e1604f40d28f9d1f8d02a604d80890d163ce405584f5031a0fec05440b7912a140455740ab807233cc00380a1112a2abc81787f910622a8a04dc09b15ae14cc3fb409b81121a2c79c818d07ea3c6c29a87f6811300e4003868b040a022404d8c7b217a14f4679861701562b5c22180db10f62252055c03919e6081434590bd0a7a001c055817918d20322055c03919e6185c34590bd0a7a31ec003857b040e010204dc2050072026c56b84430a721dac01c8cf30c2e1a2c003821e8137026c044803901331dac04c40a18c2e0e840e6409b81120814345853b086e3c6a04cc007100a0f8409080c8811308143458fc7000e08a404c80891a1d026610285310fed023e67d816680cf003c01c80070d221fe404782bb00cd023e4ec84d3126e27ac34f8a1a80cf019c335820b148e058c4a2406d8b4e02aa033cdf90bea15ea01cc0390906019a01cc039001e37440338099091e00e41d380bd037e19e40478067040e003c00381f5042a01b439e815713cd026601c800f1ba200e40df8679011e0e9c05e8207000e1a2c123408f80ce00e4041c3a7017a08640f9804900b9019e01c800f010618946e886c30d6a06fc1d380bd0432081c0f9808f0aca055403384f5025d020e01c83a7017a0864345800f000e020c2b2808f090a2084048c02f03a60502047c039037e0e9c05e8207001e001c11f4083807206fc33c83a7017a081c00780070106023c0488099040102460f4868b05de14746fc90a51e21023e0f4868b074e02f410c820703e6001c05b84f51bf242946c88d8b02fd020e01c81bf074e02f4103800f000e374411f8039001e05540df83a7017a086410381f300ce05dc0b940678a86185433c80071bf20c7c2bd4041886e015201cc68b1e72019c01c8041091e013e2888298808300e42418525009e00e43458f39091e0102027c0390d163ce424781d500ce144424f8fc702ae081c0f580b88073019c3458f39009e094c705895106d204ac3cc80390135013e10280070d1614940278ad708c6140c78d848503aa1a2c003860f01fa3f1a027c52500ce1a2c79c850d011e020c02783270372092c837408f8d16019c21b8f1b0c2a143424f80091e72001c02a8207042608842e686970f8a15443f1909d03aa187c1938fc7011e0322033c68b00ce001c24781d501422b5c7c980bb0c1e14fc04840a18d163ce411280670a2e028402781b881430284033868b1e72382c11282530a2e120c02a822100721b3c1b480e50fb902863ec80670d16001c0508ad71f2603662ec80bb89063c6a050c067091e075430785250b2a001c05d84830142015410381528177019c28b868b1e72013c054c22503710286033868b091e07543078595000e42f42418f1b00aa150c10385cd0f8a3f1c34f81b501b22042033c007040a08a4033868b1e72094c05d81d50c1e028428e8ad71c06381c2318f1b01521b6c2a740a9840a2b5c29c82290d16147470281e9217a04540548f111d62062423640bb8d163ce419382971f8e032410386791bf102863458f3900ce041405d81d50c1e081485e853d0452001c7e3881b07320282082ce0b044a094c1d5854d009e008c1b48105033902ee102868b1e3614ec79c806704a608a400390bd00aa081c119836507460eb455f80f5155d02a60f4904b1e21019e10280070d16019c56b84631e3612141028ad70a7208a4345851d1c0a1f640ea80a90c1e07a485e8115096a3c440c48eb080cf08a43458f3901760c9c2428525000e08a43a687f90f8a16543458f391e3618543d6815307c2081c14b829f00aa092c0338431076902ee29280070e9a1ffc37a80bb03a908a66be820483d7093c0f540a18d161b6c3e4817f0d3a08a203bc61f074e02f410c81f3090e028428588370b7601dc5c083cf205a000a0fac511082e0e9c05e82190cee08ac0f9879b06721a5c095856909060c5c22381f4848f3e2c10a423f8cf2374422182159bf217645d94201874e02f410c81f30cfe07bc3d387e706d105de286849f017a012433b847b0d2e103c100833882e73dfc1bf821511a9006e3cd83390d2e006c0bb4099801202f410c822b03e61e6c20b8007201219fc0f7882f0f4e02642a883ad02e508ee09e84d4835b04ac0d6882e846711fc2bd42298cd62dbc1138d2921ad089e2d3860f1241010600780070d162b5c0ea85251e3614fc1f285951f8e2dfc0208507112a0cfc0ab40a98d161f6456b81d50a4a3e4c2ec860f0d2216540a98f1b0ffe081c37a80a8836b1f3c40c81b481b7036c1d182328107003c00381d50a4a19ec04184f502171a443ff86f5017712ac0644083809e06e439b80bb0449013e041822100ce0fec085804e844b0074125901083730efc1da418d8a3e0be433186650946))) (q (q (ReplayFast.packedGroup 6 0x7cc1d380bd043203cc6b38db30136054c0b389de82a73f543598db302ea07cc338815282cf00244ec81ef06ce0eb44f585bd13b5058e7ea86b31b6605d41d381f30ce2052c0a9c1f90e6a254c20882570c6209920a5c0bd03d207bc1b4828f060905062f98bde822f359c00485a702ea039c85d8117155a03f433580ad1b6613d455784990d06156c44a8123026304c40a781430e5e1722098c4990b0218043dd813d136d048e34f8b4f029e143a090c5f30d02063c3f2863b04f207f208bc11706f2083400481752172039c07e8db311a21a0c2ad8df311b5045e00481750b4e42ec4ec80fd0d3e36cc4ed88630722338207ec9eb08c22afa07dc8d906f22ada036c06d1ace05d407d800901f9044603c80a10322043673a8105a0221f9c21f8367015e04c207ec0ad0b4e145403c8a890f0101e622686050212040c03c40fb8012039c2d38209065a42e407d80eb0be60c5479240fb90d626f44f58863138a276430b869f088103ae6718a2e81cf277c559837911a903662c1857f209a17ea036c207001236ac03640a1a10e026e04d900100a1026e1b383651a16158201dc5571415002600e800f001200ec0ba809a80770024007801d0076026e5b3839b157900ee1d9800901ce003c3b485670f920e6457980eb075a3fe401d8ab901fa03ec7ea86bd1ace36cc04d80a11fba07140c581ed01b103f61cc85e50d9a20747ea86bb0b5100ee007839b06822d746b38db3007616f45ac40eb801e159c3b1862d01d62ae407d85e51ace36cc7b7803b01fa048c1c38aa281d70cfc075885e81fb003c2b38af301f61a042f285950d5a007433587b10d52077c5518aaf070a066a07dc00f156d03ae35685e50b9a1f1437c40e78012003c3b540db994619ac2d3806f038e20643668cd71a0611f204dc253001e026c32f81170535036606c814f1d79036674581431d29029e325859710563ef202ac56d0ede3dda004c0091b6600241d9800902ea003c2d38d67015a13d404780a7123e0152053cd790cd6089c05d80d917962ef40538bac81b3076c12481c7103235a43928ced029e2eec0d98ba881af2ef45d68ce11565034e5d980fb097102ee5dc8abf17f62f243508ce0814303ac007819d0136202c6ee40558cd6233c46d88e111a2225435085970d060152044c9071256229447c868700a901962ab8bba809f1f840fb400980ca00740508bb70176123c0078fc70d3e00745fc804f0112002205dc0bb091e019205dc0a1003a003c5fe860f178e2edc33580a99f8e2f54053c6830aba14cc17240a180ca123c03280a1106e0f840078fc7003a2ff40538bf301521a041e887c31f120784366838b0295029e05380a1814200740078bc717f218247e386830cd60cd417240a180ca003c00e8bd50a6e14d485e8f1b07ea0632032c01d014201940078d8f17e62f843358fc70d022fe430482e50aae2f52004c6090cd6071c3f181b117e62ff405482bf213a298478d800905e102ae24d85570d021a94335877b1e3e0e34394406580ca007400780a117e602ac33584371e362fe405cc1a317a901960328485003a003c5e380ab17c219ac78d861517f2328c0db87a50e322f5205bc4851e35019600e800f014219ac5fe860f0152351c0328fc6815700746a340a981ce2ff2050c2530142137c4bb80a0814f094c648884320b20d92050c00f003a19ac5fc86090d421d8c7e383ad01521d8c1d6800f1f8e00740538bf90c1219ac050876f0786121432686831e363e7c63b40a7801e00743358bfd0c1e1d8c7e383ad0d3e029c054cd8f036e3e2405480ab15be2bba055cbb719c22f1a054c91b032e2412053c69f014206dc3b78f8905e9028670582250a5e028436780230136034c1fa8d488143094c00890108137039401840998d061c82044c53317a9019e1208cec80cb1a7c38440398d0e00e202ac499067a143a020c69f02b100ee5848aac8073156c1724033987a0f94638403184a60da200ec039000e007400781bf00620554019837f137a134c30b803b13b215040bd403b80720074007803100660dfc26981550076001c020883707c2277402a89e4808300e400e800f00660dfc4de86170062134c0aa81bf0cf21a7c00389db0a0212d429b89dc80670074007803102aa00ec2bc81bf0cf21a7c01c80070cd621f44148863074a185c10580410066233c2a088bb10363f0440884b1095a195c05388d2806720dc1f080331f81010601c887d0c2e003c0aa81bf0cf21a2c0208f8b00cd010600783a50b4e151403284f5008239d40c28079813a4042032c87d0c2e19e434f8007006612d202ac537024101062418054806300740df800f0072001c2d38565089a18140798049013a0d941d6804106fe27644ee8507006101060df8041103213b2020c3a90542236a01dc01d037e1a7c0078039000e00ec0aa80410ff21d14032837f0a12277a032c87d11aa218c1d288db0a7a0432020c66b00820dfc4de83c513bd0106335887d078a235201dc01d037e003c01c80070b4e1594226860501e6012404e8365075a110c3a286990ff21fc4371837f13b21c344ee401d8072001c2d38089013200ec04d801d19e6120c30b8ad70d1642f463d85a700aa3c6c1038065160201e41f28d1d1f8100767f087170222007411c804081371a2c85e85430a823c6c21b8ad68077) (ReplayFast.packedGroup 6 0x123c02ac5ed00a901660048167003200b4036801d00b201dc0574059803200b42858fe1093e1c5c00481670b4e016405e81cf02d602746cf8365011a3fe4803800480b30074004806d02ce00640168a610a163f8438b85450d720d1c04681c1025e040410183651ff20cac80382691c2639a40ae8872805b00640368009003a00b406d81670012050400e800900da123c02ac0e9065a02c2019c5ff01be0c12016c01902ce01b4004801d032207cc1038a610c2e00b40198bf920c21f143f1848f17fa03a431d40339442064c4ea402d8b4e123c2f6402b9412067c4ff401982ce00641d380bd043208ac0f980330f3600b403686770012007402c802b00aa040c2598787188e1b5c14789e9050e190404b405580aa059c0198019074e02f4115805903e6044c0f78035082e06b2015c167006600b400c861f074e02f41158677043201640f9879b001200ac08180910f0d00ae02a816700320e9c05e820700da00744d68bf90056378202cc16700320e9c05e81f30066081c079802d00da002400e85a700aa01a4038805910e6284c4ff85051c1212144fa4069899e2fe43c587cb04921f0c0f8860911be2edc5f08c0117e614140d986810e7e382404a835480ab059c00c83a7017a08640f98177006700cc0b38019074e02f410c822b03e601b433b8009003a014414780690a3a0bbc4f4809f00aa0a2c1438e4b05ba386405384b303f212ea053c1e903de220471981451c5e060442c40698aca02ca019c03300ab01b400e805502ce00641d380bd040e01b400e856517f21e2c3e5825d11be2f846008bc7037a2602019c01d001201b406d4019805a059c0368009003a169c01981cf00d2029c2b28605096607fc0fd836506d204b400c862b078100661b483651b1e00640558ff906560b5414240a7814e00cc036801d08b2081c0048a610c2e328c3358d2503ba09840a589e880d300240b385a700f201a206dc9e900e317a45f94033803a00240368a61014e00b40b3866b0b4e02f40c8844d07321ae46518033019a0acc038806300de26b40ee826101b604640a5c28716ce0b3c5fc411983d209ac4ea8a21054e3bda06dc28113d101c6004816700da00b400e80bd089a00cc06686c70d721afc3628399032201c484387de819b02f41b283691ff20cac0af40718012029c03685a7003a328c0e084371ae6164c68b807107c227a414081e68157284c51489c313fe287c50889d50c2e02aa053c06d02ce002400e85a7019a15942268605040e042404e8365075a328c6c7806f00323784374881119ae206405340cd80da0074066820708b20462066c06d003a11640668167001202f40c886b901b6018c4d689e914c2082c0b040db82ce0644079806d003a328c22c800901b626b44f48a610c2e082c40886550b2a05fa06dc06d003a059c65180bd0d72116406680090b4e07042c9806f13d229841058d25102103360368167003a05ec034c06d003a00ce22c866b1946298430b88df17c230045e380691a4a13fc5a7402d82ce01b433b8009003a169c36d802d019a1594226860500922ff406d8735006617b42f98c470dae38045098a2914223f1485a828f0aae0002019c677089a1cd410c8207075215940198e010d6a0242019c62d1c22153c0cc8f7105f6055c01940db840e169c04e823503fe036c56385ec81b70da40968365065a03a406d8121a1aa40e206dcdd71fea3d443d087af02ae1ea2066c06d00120074066802d00da059c00e80db03e60e9c05e821902ee0482031c10700c5036e004801d00da0cb40748182816702f4028828f0cee265c2b6876f00021ac2016c02d00da00240b9402d82ce01b400e817b01b6059c01681f300da007405980508243052c46f40b3874e02f4147820703e619dc015802f0d6202cc4d6814b1bc224ba08ccd2502c1036e0368009003a02ba058c62d1ea902be6008bfd13d204845f9402d80da002400e80e9065a02bc00485a71cea01b400e81e920220a3c04e804901620d8401640b180da00741b381cb0ede3d4a057c009065a007403680e902ce02bc0c880bd0d72014433b86b104aa265c28e82ef1ea102be0b3819100120cb400e806d01d2169c0bc80af1ff2036c08780b081b70cb42d380e91fba41744288459135a0eb406d40b183d213847808e4d04fe09aa057c00900da00740b38191065a03a45b380af0566388c4f440af9e963cec1c78ee5023202bc05886331ea9060e0f480691e01016e045805a82ff1ebc84c8c6482f7159402ac2ef0a3a01520bcc5ed1e4905ce00e80cc82cf01b40048f38826314e424c86830ab604c2036c3b300d9044608881f302830e9c04d82190179045e5568379119d01b6036808f022d01b608b814100da07cc1d380bd0092086436785650e9234520a0c1410012039a0a0c1410159058e1bc88cc8283045c29c80090a32276455683790a5904863078120822f01b40048d67022e07cc1d380bd043205d40b38db3013605cc46a814102c505ce08b806d074e359c00481f3017a08646d9809b02a607bc1b383ad02ea059c079817302f217cc5e285bd17fd05e67ea86b3074e02f411581f30ce2054c20a859302ea36cc10380f30b4e058c48f82d70f9609242e488d082e7045c03683a7017a07cc6b38009043236cc04d817502ce2ed42f98163119d059e004811700da)) (q (ReplayFast.packedGroup 6 0xc45db882314f202a2018c02704220012013c00500020ecc5f54005804e001479c4027804e08140138007000a00cc018861b008a015c3ba812b06ce0da41d6823d1f8e14940648243107500c60228033000a00e40188fc68073009c29785391c2a2b5a018c0270cf21a7c0228033000e00c4027876b103622a427a8053176a00e45d840539c2a157c02986c3042e05943ba4045800a3f1c0138045000e356c5574045800a3f1c013837d008a234201cc669007100c63398e0b12d2094c2cd8d6d0062031a022c4fd000e156c3de4039838e0792019c027005b00047314027804e00145f04027806600b400280450c36015c3ba812b06ce0eb401c8027104500e653c8fc714c22fcc5fc80590dbd00ce0028abd005a001453c866f178e3f1c530869f17f218340ac80b6805b00b40028abc805b00e40028033029200b202cc52f1c2a363a016c005007200cc5fe8a6117e62fe45b385990742184c3379085054e1f6c2628fd1005901061fc80588073001401c8abc806300c40658fdb200500e63378045000a29e43398bc717fa29847e3861300722fcc129859b1ada3f6c4a94039808200e478d853d1b1e0fdc85e805981e2357202bcc1300ab094c36b8e1b0195012e3fa882e808b0014019c00117d500b629d85311b1e346c60d856307fe03c431080f3023e081c6aa8b848033156c004c57f0b7e23aa002c671000200248408db31faa1aec35980050b361d0c0168788800b000400490811b663f5435986bb0ed61afc35e80ad09ea11140ba90b90066184c07380050ce2012c8088105079208b2008c11713b100266d98175000a00246b380ad09ea3f5435f86bd0d7601147fd86710eea00443b58d79009e012c5ed8be30d0201541b48367049e0eb47ee8ff900fe1b3400c8075011620643738f170552406c2ac82d080ab1afc35e819d02521582025c08f0095013e6ec8d56809735e402581d11f1e199c2c9804f157e19bc05d8088809f35e4025804f03160154336864720ae2b2c0a1871a80ab2ae417284c50d0228da027cd790cde06c412281db0492013c07f80d30246131415a8a52809f236401c88d08097012c55f866f03b61c9412488fb177236a45eb404b8d3e012c0c587250b0219b43db8bb11f1206a2025c69f0cde2d3c0328724801305d400085f7151600246d9800117da2efc3b187d51a6a1a0c1d683c30cde2ad2004cdb3000205d45f68bd9151617dc6b38009027e2efc01c8be4808b3f5435d87430f121acc2cd867104a61d6c80283cd019500166d9800517be2f8c34f8c7b1ace266402280d711a901163098607150d00ce07589bc805b08c43b68952800b36cc0028c7b03d200b40198115008a012c6ec90a4809715b474a835f0c2635a453140458fe6184c09d40339faa1af435d83f314da0ffc0718450805b02b427a8d67133235e401685fb20964134860868303b60f0c12c83ad06ce046c13e84da805b04540f4802d0cda191c33790571a5a2ee4565813d091900b60ed8725049235a4042400598f62a2c6d98001085202b427a8bd9077217f40f4856d000a3634392401d8c5a3a5a00cc62d0cda19bc5658acf0ab6383200ac2ed023d004e33884bd0ccd0026336866f15a100163ea818b11f626cc07b89b3171632a464d8925190a075c15240018032059c00485a700260004002860503f2005439a84a508323eac00e825706ca0c3c2f1401d80ae020200ac60503f20424226809d06d20d940968120800b0004009801902ce00140f983a7017a08ac10c879b010607bc09b40058002004c00c816700da19dc004801d0b4e00143c083990d8a1afc35c86c71c020054103908f005a01140268058805b19dc11b812700ee0da200ac01d001201b40b385a70032004c00080050f02298433b86b91c021b1c362839903220054021804b13d214845fc820b03c5005600981670012169c00c8001000a04040164005834e127c7f0850b0d72023405e81cf013a367c1b2800508ce2c02000c01902ce01b400e80010aca1134302820701e631e45fc8483176e399c0274001802600640b3806d0012007400a81f3074e014405e8257051e01540f7836713d22fe401980612082086c03580010286149a019c01d00da2edc0b383a703de0d9c1d681f30cfe02f4115820700a20a3c07985a7098200cc13b8ba706663822019c609074e19dc2a3862517fa17cc01989350132241202ac167002a0e9c05e822b002607cc028825500ba006200ac06d003a328c00c80090b4e298422c806f002a00ac5fc820b176e120c02a4059976e2fe4290805590ea2e9a027c04f174d00ae439802b128100b60b38191001200740368a61146603941b38ff90656138480389e91c260a2c15e401582ce00242d380151fbe02f4028810f0139005600c80090026059c33b85a70d72040400a83471cea40443b682f8802b19dc0c880150d62265a009c01902ce01b433b8009003a00b42b2844d07521814084820701e6015410c805900e202bc36c878d0c3e1f7c01783651ff2004a02cca29143e288450889ff02ae14cc24d8a25009e12244fa405582ce01b433b8009003a169c02a809d06ca27a40388bf9176e01647fc832b0912138402d40598b4e049c2a3849701c22e9a016c00902ce00640168059040201a203bc6650cee04b47fa816c80d3169c00e800900da) (q (ReplayFast.packedGroup 6 0x2c9433680f903ae1a7c00c875f022a2a841b6801d0ec100664ac874b003228f2012c0250012008c0008b130cda009c550875f0e9628f482a85931faa2c7c36a8d6f098a0a9c57f40278012000400d895903ae009458980f9002607a419d811520aa00762cd8175003900962228008804714c40008b16803f000458d401b8002229a009c3b30013004c00440198c3230fa009c00f0025005e7ff807a802b09d41458e4280230044009c001024900460e8800102b6053c06884e1007a01f47518515001704d409980a3055900260008a2a800f13dc2ad8539093233b438d8819103e1b8c12e8dcb0e15001643e831511b9000e4e4811d13b500060028677000e002c00086630cc21ae482780bd0092002410e86b512d2105c6208cdb0e8632f400d87230006144402540018016001c00280010b361d3c3754001800e001433b800b1c02003c0008011002600540318049068e005c10c873500461c4426085151dad005e002800f0016001c00a8013009205ac04e84e480270014000800f0022001c85580bc8017001400380090026003c00b86610d7202f4024821d00620064005877c803318b402f4017800a00243af8007001e005c05e80190d8a1afc73987df0199005e009800f0092005a00cc005000e00243af800f065a004c05e844d004a1b14363801914c203a470a90870016047c15b862d005a3c9c79e8043058e39da00ccdb3000d005e10e802d0e9d004e007867703223f7c10e822f0d7200b41374009800e001400780011b660042003c005001e002400380170ebe3484009901908960cac02380928027002400b859b000a19dc0038c131a42013410e862b0ebe05d40078c210c6e066406a81d901da401401c80ef0eca3f7c1478ff92082086c35f86c7010e1d9c846859105de1b840aa8858800f0064002800f002e1d7c19680090b360144375828f00261acc01780971faa001a009c59b0cee095412b8c211f6e22240dd8012800f001c0744019800a3f7c36386b90d7e1b1400b8191043a00242cd867712a6095c00c87430e4600e4820821b10cd006600281910cee3f7c35c8009002e166c4a9828f0d7e3f54827822f043a1b3c36286050ebe0cec28e82ef03d225a43a18b010e4603b407787b502721b840a34017800a005c004800f00f200040a98010802f0004002800f002200540798017175e0ecc33a80ad09ea2cfc1a686e30f7203645ec40178012001402882550002003c0088677132e1ac43598fe6802b0004002800f006e0042009c6310fa50026002800f001211343028103020900260028009002a004c10e800f0135005600980050012005400780a0802b02f4362800f07f20052009c027000a00240c8822f043a004c00c802b091e06443af800f003e06fc241869f1f1637441448033002e184430c837f1119007e1038483003d00ae36781868033009c0028009002613d400c401f94c2328c0748ba7176e19b45388980802f0a240d78017006600aa00cc75f0512064400781050032007c2db8d7909062c04224848f065a18b4536803301d22e9c7a78f4d089e39da019c00702aa05442a18dd0804f00140048013004e14740c8822f001e041400c801f0b6e0b9c018c4e1051e030a00cc00f032204147ef86b90cee0062013c191045e08741fc8400802700240028013001e1114050401992a61f9c01c4013806e0012004c005001e0004004801182fa2faa004c00f0cee0444004809b020e041480880bd04061afc35c88130ccd0026007819103e60432002c005001200ca005c0270e4500160048f391b660014005862300123ce4073804f0032166c3a180ad07c23f5427a80fd0d66004c008853900cd006600480e71e72013c0058031015a03f427a855b1b6e207c12e9045008a07240088539003100b633986650cc216744078022804f04ac6bb803502d1002e0048001210100260028027064e0024005871f005a088c3b09037098e0a7c21784231dad002e0028027001600b6013817500a5009e002802700aa015a013c0050012015c01686230fae144c01380591e361444108877517f22edc3b0812b17aa16647d9849b0aa217ba02cc005212a015e004802d0a26014a016c00500ae01540168057800a002402b87d700b236cc81b8bfd17c2009c78d8bf918720f8429d8bd508a610ec67a879080b3001484a805780022fac6d9800880ab088c78b80728013001400483b300aa088c84a80730ec2164c78d8bc717f23f1c06e8bd480ab00241d980538002416a01cc2e30ccd009e2928bf2801300140048223004e00e4039903707f21d842c98c791e362f1c5f08bf917aa154c2f74039800a42540044027800a002423790368013000482d80011ace04fc000868b17b22efc0138bed0ab603d400483ad0ec62f92013c4f509fe02b44914005800a123c013868b1e72000473180550072149467980070cd200140298f1b0a22084456b80c90c5a14fc3fb8f7b0346141c1d0889480ab001424780270002398c00280550d163f1c33c80070216075202ac68b1e7208447c9405389060012013c02700660012027c9db155e0de4468404593ae058c555403387663ce2018c0fb13c5009e0138031006600e602a80a48067001401383b314f208444118bb717f22fcc2418f1b0a7e02e2018c031091e0012018c00507662f1c5308bfd0c26) (ReplayFast.packedGroup 5 0x40038023003a004c047801b0046007401588e1004613d400c801f002a1264001855b0019000e3ce8f890ab6005a000c001001236cc1de8003000a008400788632092002c0164003800a003c4318005001e000c0108013001e00940088eb9078e065432d81e8804b00840098005108e20543aa814d1d9200a401240218002003c013400b805e002c0d08020805f02d40ca807c805b41240c84029801e00a401d8a028053003c2a9855d1429005e00b8196803f2344002801f000d009e002825a804b009400388d2804b003c00289dc802f0d643444015802a001c4674015801e2764002c005002a005c0044015805a0054131800108d202f200bc001002a00b400280bf006200641b9830d005e23841668685017a005c056859b0fa63f542108ae0802f081c46b85f320c6236a002c02d074e1afc1318001002a070c1de801906ea00140b7830d1faa251c5b38a610c062fe2002c02d074e00540fd8263000200540e183bd002e00c400c8373059a21f40028f211e6e09fc38980c51c91005e01680150062098c00087fd004e02f200ac019002e0d5c13382750062098c00a8e2304e23cb418087d0802b00041de8019002e0d5c1368275002a00a47a54017802e00641b98001077a0b3479a4017802e00641b98025112a0a04018801904c600040198e23077a033c1968171074e0b540604033807e098c8534017802e005400c837300020b3200bc2850062098c0008016806305d4004402d804a001c44a4027874e0cb2012c263004d001e00d801906de002455f8db3155e156c08e8025005a1c6c00384970e922ab2016c01906de00240168db3155d00b600c836f157e006c00c836f0af22b042ad802d093a2ac2017c8dd06e62c82016c4ff0ead009e000836c804b13d4011c0ad0011007e00789da802b005472982731e69007628c80088037004c0008d750036004c559401b8026235400780190026317200cc01300022c6400c801f004e00240ba8009015a009400d84ff0cd6008c0008b210c1e00b428c8b128033008c00d80010032009400e83f100821d945898aa10a0a00ac58a855b0d06201c01886e302861b42012c00116490076012801900020074336866f16261594550402580022c4200ec0090046006c000801d0286056c017802500022a84004855b0d0600c42228b128063376c403402f8002006c00e815b0032008c3af8565147a2c4c30c802b162a00b60988122805736cc004401d803a009e0048001004b36cc58a401d8012008c00d800109fe156c34185810f721eec37182af088a2c4c11d870a803300242228025002607a40048023003600045888b1312b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33308 : (runProg 6 (evenMask 217) (s33308,get4 s33308 0) p33308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h32 h55 h64 h69 h76 h89 h93 h96 h100 h104 h109 h116 h117 h123 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33308 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5157 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1758,Z1758⟩,⟨(R Z2740 u55 55),(R Z6672 u55 55),(R Z2740 u55 55),(R Z2740 u55 55)⟩⟩,⟨⟨Z287,(R Z4774 u76 76),Z287,Z287⟩,⟨(R u28 Z985 28),(R Z5284 u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5801 u127 127),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u57 Z3029 57),Z7031,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z465,(R Z4871 u76 76),Z465,Z465⟩,⟨(R u71 Z1163 71),(R Z5422 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2252,(R Z6024 u116 116),Z2252,Z2252⟩,⟨Z3355,(R Z7442 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z654,(R (R Z4989 u32 32) u96 96),Z654,Z654⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5561 u93 93) u109 109),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R Z2477 u64 64),Z6313,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,(R Z5188 u117 117),Z902,Z902⟩,⟨(R u100 Z1846 100),(R Z5734 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 Z2815 126),Z6744,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4795 u76 76) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R (R Z5314 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R (R Z5831 u109 109) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7137,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4891 u76 76),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1212,(R (R Z5440 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2299,Z6080,Z2299,Z2299⟩,⟨Z3422,Z7513,Z3422,Z3422⟩⟩,⟨⟨Z703,Z5018,Z703,Z703⟩,⟨(R u62 Z1518 62),(R (R Z5603 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 Z2547 121),Z6380,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u3 3),(R Z5218 u117 117),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1893,Z5754,Z1893,Z1893⟩,⟨(R u104 Z2914 104),Z6807,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,(R Z5365 u109 109),Z1079,Z1079⟩,⟨Z2171,(R (R Z5859 u117 117) u127 127),Z2171,Z2171⟩,⟨(R u126 Z3206 126),Z7202,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z551,Z4919,Z551,Z551⟩,⟨(R u28 Z1300 28),(R Z5490 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2367 62),(R Z6168 u55 55),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3472,Z7657,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z740 71),Z5070,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5620 u32 32) u96 96),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R Z2612 u116 116),Z6468,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z4754 u76 76) u93 93),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z969,(R (R Z5245 u32 32) u96 96),Z969,Z969⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z6926,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z4837 u32 32) u76 76) u96 96) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1119,(R Z5389 u127 127),Z1119,Z1119⟩,⟨Z2222,Z5930,Z2222,Z2222⟩,⟨Z3319,(R Z7342 u55 55),Z3319,Z3319⟩⟩,⟨⟨Z602,Z4961,Z602,Z602⟩,⟨Z1384,(R (R (R Z5516 u32 32) u93 93) u96 96),Z1384,Z1384⟩,⟨Z2417,Z6240,Z2417,Z2417⟩,⟨Z3545,Z7779,Z3545,Z3545⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5121 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1712,(R (R Z5636 u32 32) u96 96),Z1712,Z1712⟩,⟨(R (R Z2664 u116 116) u123 123),Z6588,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z5163,Z868,Z868⟩,⟨(R (R Z1788 u3 3) u36 36),Z5712,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u62 Z2777 62),(R Z6700 u55 55),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4779 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z989,Z5296,Z989,Z989⟩,⟨(R u104 Z2070 104),(R Z5810 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3034 57),Z7049,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z483,(R (R Z4876 u76 76) u109 109),Z483,Z483⟩,⟨(R u71 Z1171 71),(R Z5426 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2261,Z6040,Z2261,Z2261⟩,⟨Z3375,(R Z7459 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z664,Z5005,Z664,Z664⟩,⟨Z1455,(R Z5575 u93 93),Z1455,Z1455⟩,⟨(R u104 Z2489 104),Z6328,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3999 u32 32) u76 76) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,(R Z5192 u127 127),Z906,Z906⟩,⟨(R u100 Z1853 100),(R Z5739 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2857,Z6760,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z327 71),(R Z4803 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1038,(R Z5337 u93 93),Z1038,Z1038⟩,⟨(R Z2131 u109 109),(R Z5842 u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 Z3183 62),Z7148,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z531,(R Z4896 u76 76),Z531,Z531⟩,⟨Z1227,Z5464,Z1227,Z1227⟩,⟨Z2316,Z6104,Z2316,Z2316⟩,⟨Z3428,Z7535,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R Z5034 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),(R (R Z5608 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2567,Z6408,Z2567,Z2567⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4737 u76 76) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z943 u3 3),(R Z5226 u93 93),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5761 u109 109),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2938 57),Z6830,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4824 u76 76) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1084,Z5370,Z1084,Z1084⟩,⟨Z2186,(R Z5864 u117 117),Z2186,Z2186⟩,⟨(R u126 Z3210 126),Z7262,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z555,Z4928,Z555,Z555⟩,⟨(R (R Z1336 u89 89) u92 92),Z5501,(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,⟨(R u126 Z2390 126),Z6180,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,(R Z7686 u55 55),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5089 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2622,(R Z6488 u116 116),Z2622,Z2622⟩,Z3780⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4760 u76 76) u109 109),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z973,Z5261,Z973,Z973⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5783 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6955,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4857 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1126,(R (R Z5396 u109 109) u127 127),Z1126,Z1126⟩,⟨(R Z2236 u123 123),Z5964,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3323,Z7367,Z3323,Z3323⟩⟩,⟨⟨Z615,(R (R Z4971 u93 93) u109 109),Z615,Z615⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z2432,Z6260,Z2432,Z2432⟩,⟨Z3570,(R Z7792 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5125 u32 32) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1739 100),(R (R Z5640 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2670,(R Z6597 u55 55),Z2670,Z2670⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,(R Z5170 u109 109),Z887,Z887⟩,⟨(R u100 Z1794 100),(R Z5716 u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 Z2786 62),(R (R Z6712 u55 55) u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4783 u76 76) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1002,(R Z5302 u127 127),Z1002,Z1002⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5818 u109 109),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z3092 u64 64),Z7073,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4881 u76 76) u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1177,(R (R Z5432 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u100 Z2273 100),Z6048,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3384,(R Z7484 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z679,Z5009,Z679,Z679⟩,⟨Z1469,(R (R Z5580 u93 93) u127 127),Z1469,Z1469⟩,⟨Z2503,(R Z6344 u116 116),Z2503,Z2503⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4138 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z911,Z5197,Z911,Z911⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5744,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6784,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4808 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1049,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1049,Z1049⟩,⟨Z2151,(R Z5848 u117 117),Z2151,Z2151⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7168 u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4901 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1233 u96 96),Z5471,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u62 Z2351 62),Z6116,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,(R Z7586 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),Z5045,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1568,(R (R Z5612 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2585,Z6436,Z2585,Z2585⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4745 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,(R (R Z5237 u32 32) u96 96),Z950,Z950⟩,⟨Z1934,(R (R Z5767 u109 109) u127 127),Z1934,Z1934⟩,⟨(R u57 Z2942 57),Z6853,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1101,Z5376,Z1101,Z1101⟩,⟨Z2194,(R Z5868 u127 127),Z2194,Z2194⟩,⟨(R Z3234 u64 64),(R Z7288 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 Z560 28),Z4935,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1340 u92 92),Z5506,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2401,Z6200,Z2401,Z2401⟩,⟨Z3517,(R Z7728 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z758,(R Z5106 u93 93),Z758,Z758⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u55 55),Z6512,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4765 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z977,Z5266,Z977,Z977⟩,⟨(R u71 Z2016 71),(R Z5788 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6983,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4863 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1132 7),(R Z5402 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2240 u123 123),Z5980,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3328,Z7392,Z3328,Z3328⟩⟩,⟨⟨Z625,(R (R Z4981 u32 32) u96 96),Z625,Z625⟩,⟨(R u28 Z1398 28),(R (R Z5543 u93 93) u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6280,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3591,(R (R Z7817 u55 55) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z811,Z5141,Z811,Z811⟩,⟨Z1744,(R (R Z5644 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2677,(R Z6628 u55 55),Z2677,Z2677⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z5180,Z895,Z895⟩,⟨Z1805,(R Z5729 u109 109),Z1805,Z1805⟩,⟨(R u62 Z2792 62),Z6727,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4790 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1019 u116 116),(R Z5307 u117 117),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u57 Z2086 57),(R Z5826 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u123 123),Z7091,(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R (R Z3121 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4886 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1204 u32 32),(R (R Z5436 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u100 Z2282 100),Z6065,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3390,Z7492,Z3390,Z3390⟩⟩,⟨⟨Z699,Z5014,Z699,Z699⟩,⟨Z1500,(R (R Z5598 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u57 Z2518 57),Z6360,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4319 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,(R Z5204 u117 117),Z915,Z915⟩,⟨Z1874,(R Z5748 u117 117),Z1874,Z1874⟩,⟨(R (R (R Z2899 u40 40) u55 55) u64 64),Z6793,(R (R (R Z2899 u40 40) u55 55) u64 64),(R (R (R Z2899 u40 40) u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4812 u76 76) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z5348 u32 32) u96 96) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2162,Z5855,Z2162,Z2162⟩,⟨(R u126 Z3199 126),Z7193,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z547,Z4910,Z547,Z547⟩,⟨(R u57 Z1254 57),(R Z5481 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2360 62),Z6136,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3458,Z7639,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),(R Z5056 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1578 u32 32),(R (R (R Z5616 u32 32) u96 96) u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2607 u116 116),Z6452,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨Z141,(R Z4749 u76 76),Z141,Z141⟩,⟨Z964,(R (R Z5241 u32 32) u96 96),Z964,Z964⟩,⟨(R u104 Z1954 104),Z5771,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2947 57),(R Z6879 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R (R (R Z4833 u32 32) u76 76) u96 96),Z387,Z387⟩,⟨Z1108,(R Z5381 u127 127),Z1108,Z1108⟩,⟨Z2210,(R Z5872 u127 127),Z2210,Z2210⟩,⟨(R u126 Z3304 126),Z7303,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z564,(R (R Z4953 u32 32) u96 96),Z564,Z564⟩,⟨(R u28 Z1347 28),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2405,Z6224,Z2405,Z2405⟩,⟨Z3524,Z7773,Z3524,Z3524⟩⟩,⟨⟨Z773,(R (R Z5117 u32 32) u96 96),Z773,Z773⟩,⟨(R u65 Z1701 65),(R (R Z5632 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z6532 u55 55),Z2658,Z2658⟩,Z3803⟩⟩,⟨⟨⟨Z267,(R Z4769 u76 76),Z267,Z267⟩,⟨(R u28 Z981 28),Z5274,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2022 71),Z5796,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),Z7001,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z453,(R (R Z4867 u76 76) u127 127),Z453,Z453⟩,⟨(R u7 Z1143 7),(R Z5411 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,Z6004,Z2245,Z2245⟩,⟨Z3341,Z7407,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R Z4985 u32 32) u96 96),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u28 Z1408 28),(R Z5549 u93 93),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2454,Z6296,Z2454,Z2454⟩,⟨Z3609,(R Z7850 u55 55),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z828 1),(R Z5149 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1752 100),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2689 u36 36),(R Z6652 u55 55),(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z5158,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,(R Z5709 u109 109),Z1763,Z1763⟩,⟨(R Z2741 u55 55),(R Z6694 u116 116),(R Z2741 u55 55),(R Z2741 u55 55)⟩⟩,⟨⟨Z290,(R (R Z4776 u76 76) u109 109),Z290,Z290⟩,⟨Z986,(R (R Z5288 u109 109) u117 117),Z986,Z986⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5804,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u57 Z3030 57),(R Z7033 u55 55),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z472,(R Z4873 u76 76),Z472,Z472⟩,⟨(R u71 Z1165 71),(R (R Z5423 u93 93) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,(R Z6028 u55 55),Z2254,Z2254⟩,⟨Z3357,Z7453,Z3357,Z3357⟩⟩,⟨⟨Z657,(R (R (R Z4990 u32 32) u96 96) u127 127),Z657,Z657⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6315,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3974 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,(R (R Z5189 u117 117) u127 127),Z903,Z903⟩,⟨(R u100 Z1848 100),Z5735,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2816 126),Z6748,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4796 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1025,(R (R (R Z5327 u32 32) u93 93) u96 96),Z1025,Z1025⟩,⟨(R u121 Z2119 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7141,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z517 u3 3),(R Z4892 u76 76),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1215,(R (R Z5441 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2306,Z6092,Z2306,Z2306⟩,⟨Z3424,Z7518,Z3424,Z3424⟩⟩,⟨⟨Z704,Z5019,Z704,Z704⟩,⟨(R u62 Z1519 62),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u121 Z2548 121),(R Z6396 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4733 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u3 3),Z5219,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1898,Z5756,Z1898,Z1898⟩,⟨(R Z2926 u116 116),Z6809,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4819 u76 76) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1080,Z5366,Z1080,Z1080⟩,⟨Z2177,Z5860,Z2177,Z2177⟩,⟨(R u126 Z3207 126),Z7206,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u28 Z552 28),Z4921,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1302 28),Z5492,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 Z2368 62),Z6172,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3473,(R Z7658 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z742 71),Z5071,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5621 u32 32) u96 96) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2613,Z6472,Z2613,Z2613⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),(R (R (R Z4755 u32 32) u76 76) u96 96),(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨Z970,(R (R (R Z5246 u32 32) u96 96) u127 127),Z970,Z970⟩,⟨(R u7 Z1990 7),(R Z5779 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z6928,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4851 u76 76) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1123,(R Z5390 u109 109),Z1123,Z1123⟩,⟨Z2228,(R Z5950 u55 55),Z2228,Z2228⟩,⟨Z3320,Z7349,Z3320,Z3320⟩⟩,⟨⟨Z605,(R (R (R Z4966 u32 32) u93 93) u96 96),Z605,Z605⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2418,Z6244,Z2418,Z2418⟩,⟨Z3546,(R Z7781 u55 55),Z3546,Z3546⟩⟩,⟨⟨Z788,(R (R Z5122 u32 32) u96 96),Z788,Z788⟩,⟨Z1720,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1720,Z1720⟩,⟨(R Z2665 u123 123),Z6589,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R Z5164 u127 127),Z877,Z877⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z5713 u117 117),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u62 Z2780 62),(R Z6704 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4780 u76 76) u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z990 28),(R Z5299 u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u104 Z2071 104),(R Z5815 u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3071,Z7050,Z3071,Z3071⟩⟩,⟨⟨Z484,(R (R Z4877 u76 76) u109 109),Z484,Z484⟩,⟨(R u71 Z1172 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2269,Z6041,Z2269,Z2269⟩,⟨Z3376,(R Z7460 u55 55),Z3376,Z3376⟩⟩,⟨⟨Z675,Z5006,Z675,Z675⟩,⟨Z1458,(R (R Z5576 u93 93) u127 127),Z1458,Z1458⟩,⟨Z2493,Z6336,Z2493,Z2493⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4010 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,Z5193,Z907,Z907⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5740,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2858,Z6761,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z328 71),(R Z4804 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1044,(R (R Z5341 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2136,(R Z5843 u117 117),Z2136,Z2136⟩,⟨(R u62 Z3191 62),Z7154,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z535,(R (R Z4897 u76 76) u127 127),Z535,Z535⟩,⟨(R Z1229 u96 96),(R Z5465 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2318,Z6108,Z2318,Z2318⟩,⟨Z3441,Z7536,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),Z5036,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2576,Z6416,Z2576,Z2576⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z945,(R (R Z5227 u93 93) u109 109),Z945,Z945⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z5762 u109 109),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2939 57),Z6835,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1087,Z5373,Z1087,Z1087⟩,⟨Z2187,(R (R Z5865 u117 117) u127 127),Z2187,Z2187⟩,⟨Z3230,(R Z7263 u116 116),Z3230,Z3230⟩⟩,⟨⟨(R u28 Z556 28),(R Z4929 u109 109),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1337 u89 89) u92 92),(R Z5502 u127 127),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R u126 Z2391 126),Z6184,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R Z7703 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z749 71),Z5092,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z6492 u55 55),Z2623,Z2623⟩,Z3782⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4761 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z974,Z5262,Z974,Z974⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5784 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6957 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4859 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1127,Z5398,Z1127,Z1127⟩,⟨Z2237,Z5968,Z2237,Z2237⟩,⟨Z3324,(R Z7368 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z620,(R (R Z4975 u93 93) u117 117),Z620,Z620⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z5534 u93 93) u109 109),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2434,Z6264,Z2434,Z2434⟩,⟨Z3581,(R Z7793 u55 55),Z3581,Z3581⟩⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5126 u32 32) u96 96) u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1740 100),(R (R Z5641 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2671,(R Z6600 u55 55),Z2671,Z2671⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z891,Z5176,Z891,Z891⟩,⟨(R u100 Z1796 100),(R Z5725 u109 109),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u62 Z2787 62),Z6717,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4785 u76 76) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1008,(R Z5303 u117 117),Z1008,Z1008⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5819 u109 109) u117 117),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R Z3118 u116 116) u123 123),Z7078,(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4882 u76 76) u109 109) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1182,(R (R Z5433 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2274,Z6052,Z2274,Z2274⟩,⟨Z3385,(R Z7485 u55 55),Z3385,Z3385⟩⟩,⟨⟨Z680,Z5010,Z680,Z680⟩,⟨Z1470,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1470,Z1470⟩,⟨Z2507,(R Z6348 u55 55),Z2507,Z2507⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4262 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z912,Z5198,Z912,Z912⟩,⟨(R (R u100 Z1868 100) u116 116),Z5745,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2876 u127 127),Z6789,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4809 u76 76) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1070 u69 69) u93 93),(R (R Z5345 u32 32) u96 96),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z2157,Z5850,Z2157,Z2157⟩,⟨(R u126 Z3195 126),(R Z7169 u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4902 u76 76) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1234 u96 96),(R Z5473 u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u62 Z2354 62),Z6120,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3452,Z7601,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),(R Z5046 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1569,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1569,Z1569⟩,⟨Z2586,Z6440,Z2586,Z2586⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4746 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,(R (R Z5238 u32 32) u96 96),Z952,Z952⟩,⟨(R Z1945 u40 40),Z5768,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2943 57),(R Z6854 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1102,Z5377,Z1102,Z1102⟩,⟨Z2196,(R Z5869 u117 117),Z2196,Z2196⟩,⟨(R (R Z3235 u55 55) u64 64),(R Z7289 u55 55),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z561,(R (R Z4939 u32 32) u96 96),Z561,Z561⟩,⟨Z1341,(R Z5508 u127 127),Z1341,Z1341⟩,⟨Z2402,Z6208,Z2402,Z2402⟩,⟨Z3519,(R Z7730 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z759,(R (R Z5107 u93 93) u109 109),Z759,Z759⟩,⟨(R u65 Z1695 65),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2637,Z6520,Z2637,Z2637⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4766 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z978 28),Z5270,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2018 71),(R Z5790 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6988,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4864 u76 76) u117 117),Z440,Z440⟩,⟨(R u7 Z1135 7),(R Z5404 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2241 u123 123),Z5984,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3333,(R Z7393 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z626,(R (R Z4982 u32 32) u96 96),Z626,Z626⟩,⟨(R u28 Z1402 28),(R Z5544 u93 93),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6284,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3593,(R (R Z7832 u55 55) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),Z5145,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R (R Z5645 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2679,Z6632,Z2679,Z2679⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z5181,Z897,Z897⟩,⟨Z1808,(R Z5730 u109 109),Z1808,Z1808⟩,⟨(R u126 Z2809 126),Z6731,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4791 u76 76) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5308 u117 117),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u57 Z2089 57),(R (R Z5827 u109 109) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7103,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z493,(R Z4887 u76 76),Z493,Z493⟩,⟨Z1205,(R (R Z5437 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u100 Z2285 100),Z6068,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3412,(R Z7499 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z700,Z5015,Z700,Z700⟩,⟨(R u62 Z1507 62),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 Z2535 121),Z6368,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4371 u32 32) u93 93) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z916,Z5205,Z916,Z916⟩,⟨Z1879,Z5750,Z1879,Z1879⟩,⟨(R (R Z2900 u55 55) u64 64),Z6794,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4813 u32 32) u76 76) u93 93) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R (R Z5349 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2163,(R Z5856 u127 127),Z2163,Z2163⟩,⟨(R u126 Z3201 126),Z7198,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z548,Z4911,Z548,Z548⟩,⟨Z1288,(R Z5483 u109 109),Z1288,Z1288⟩,⟨(R u62 Z2362 62),Z6144,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3469,(R Z7641 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z733 71),Z5058,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1579,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1579,Z1579⟩,⟨(R Z2608 u116 116),Z6457,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨Z158,(R (R Z4750 u76 76) u127 127),Z158,Z158⟩,⟨Z966,(R (R Z5242 u32 32) u96 96),Z966,Z966⟩,⟨Z1957,Z5772,Z1957,Z1957⟩,⟨(R u57 Z2948 57),Z6892,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1110,(R Z5382 u109 109),Z1110,Z1110⟩,⟨Z2212,Z5874,Z2212,Z2212⟩,⟨(R (R Z3315 u96 96) u127 127),Z7316,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u28 Z565 28),Z4955,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1349 28),(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2407,(R Z6228 u116 116),Z2407,Z2407⟩,⟨Z3528,(R Z7774 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5118 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1703 65),(R (R Z5633 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2660 u116 116) u123 123),Z6572,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3805⟩⟩,⟨⟨⟨Z268,(R (R Z4770 u76 76) u93 93),Z268,Z268⟩,⟨Z982,Z5275,Z982,Z982⟩,⟨(R u71 Z2023 71),Z5797,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z7005,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z456,(R (R Z4868 u76 76) u109 109),Z456,Z456⟩,⟨(R u7 Z1146 7),(R Z5413 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2246,Z6008,Z2246,Z2246⟩,⟨Z3351,Z7419,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R Z4986 u32 32) u96 96),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u28 Z1409 28),(R (R Z5551 u93 93) u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2455,Z6300,Z2455,Z2455⟩,⟨Z3610,(R (R Z7851 u55 55) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),Z5150,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1753 100),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2726,Z6660,Z2726,Z2726⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z859 u89 89),(R Z5161 u117 117),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1765,Z5710,Z1765,Z1765⟩,⟨Z2744,(R Z6695 u116 116),Z2744,Z2744⟩⟩,⟨⟨Z293,(R Z4777 u76 76),Z293,Z293⟩,⟨(R u28 Z987 28),(R Z5290 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5806 u127 127),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u57 Z3031 57),Z7038,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z473,(R Z4874 u76 76),Z473,Z473⟩,⟨(R u71 Z1167 71),(R Z5424 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,Z6032,Z2255,Z2255⟩,⟨Z3372,Z7457,Z3372,Z3372⟩⟩,⟨⟨Z661,Z5002,Z661,Z661⟩,⟨Z1448,(R (R Z5564 u93 93) u109 109),Z1448,Z1448⟩,⟨(R u104 Z2485 104),Z6316,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3644⟩⟩,⟨⟨⟨Z35,(R Z3986 u76 76),Z35,Z35⟩,⟨Z904,Z5190,Z904,Z904⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5736,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u126 Z2818 126),Z6749,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4798 u76 76) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1027,(R Z5330 u93 93),Z1027,Z1027⟩,⟨(R u121 Z2123 121),(R (R Z5837 u109 109) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7143 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z4893 u76 76) u127 127),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1220,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1220,Z1220⟩,⟨Z2308,(R Z6096 u116 116),Z2308,Z2308⟩,⟨Z3425,(R Z7520 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z5020 u127 127),Z705,Z705⟩,⟨(R u62 Z1520 62),(R (R Z5605 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2556 u117 117),(R Z6400 u55 55),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4734 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u3 3),(R Z5221 u127 127),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R (R Z1919 u69 69) u109 109),Z5758,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u57 Z2933 57),(R Z6816 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4820 u76 76) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1081,Z5368,Z1081,Z1081⟩,⟨Z2183,(R Z5861 u127 127),Z2183,Z2183⟩,⟨(R u126 Z3208 126),Z7223,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z553,(R (R Z4924 u32 32) u96 96),Z553,Z553⟩,⟨Z1313,(R Z5495 u117 117),Z1313,Z1313⟩,⟨(R u126 Z2386 126),Z6175,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3491,(R Z7659 u55 55),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5075 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R (R Z5622 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2617,Z6480,Z2617,Z2617⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),(R Z4758 u76 76),(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z971,Z5258,Z971,Z971⟩,⟨(R u7 Z1992 7),Z5781,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6937,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4853 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1124,(R Z5392 u109 109),Z1124,Z1124⟩,⟨Z2230,Z5956,Z2230,Z2230⟩,⟨Z3321,(R Z7351 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z606,(R Z4968 u93 93),Z606,Z606⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z5518 u32 32) u93 93) u96 96),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨Z2423,Z6248,Z2423,Z2423⟩,⟨Z3547,Z7783,Z3547,Z3547⟩⟩,⟨⟨Z799,(R (R (R Z5123 u32 32) u96 96) u117 117),Z799,Z799⟩,⟨Z1729,(R (R Z5638 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2667,Z6592,Z2667,Z2667⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z879,(R Z5165 u109 109),Z879,Z879⟩,⟨(R Z1791 u3 3),Z5714,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u62 Z2781 62),(R Z6705 u55 55),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4781 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z997,Z5300,Z997,Z997⟩,⟨(R u104 Z2072 104),(R Z5816 u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u28 Z3080 28),Z7059,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z485,(R (R Z4878 u76 76) u109 109),Z485,Z485⟩,⟨(R u71 Z1174 71),(R Z5428 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2270 100),Z6043,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3378,Z7464,Z3378,Z3378⟩⟩,⟨⟨Z677,Z5007,Z677,Z677⟩,⟨Z1459,(R (R Z5577 u93 93) u117 117),Z1459,Z1459⟩,⟨(R u104 Z2498 104),Z6337,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,(R Z5194 u93 93),Z908,Z908⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5741,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6762 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4806 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1046,(R (R Z5342 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2138,Z5845,Z2138,Z2138⟩,⟨(R u62 Z3192 62),Z7159,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z538,(R (R Z4898 u76 76) u117 117),Z538,Z538⟩,⟨(R Z1230 u96 96),Z5466,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2320,Z6109,Z2320,Z2320⟩,⟨Z3443,(R Z7537 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),Z5040,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R (R Z5610 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2581,Z6424,Z2581,Z2581⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4741 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z947,(R Z5233 u93 93),Z947,Z947⟩,⟨Z1924,(R (R Z5764 u109 109) u117 117),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z6837 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1088,(R Z5374 u109 109),Z1088,Z1088⟩,⟨Z2188,Z5866,Z2188,Z2188⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7264 u55 55),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨Z557,Z4931,Z557,Z557⟩,⟨(R (R Z1338 u89 89) u92 92),(R Z5503 u117 117),(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,⟨(R u126 Z2393 126),Z6188,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,(R Z7711 u55 55),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),(R Z5098 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,Z6500,Z2629,Z2629⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4763 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z975 28),(R Z5264 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5785 u117 117) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6978,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4860 u76 76) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1128,Z5400,Z1128,Z1128⟩,⟨(R Z2238 u123 123),Z5972,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3325,Z7379,Z3325,Z3325⟩⟩,⟨⟨Z621,(R Z4977 u93 93),Z621,Z621⟩,⟨(R u28 Z1396 28),(R Z5537 u93 93),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6268,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3585,(R Z7795 u55 55),Z3585,Z3585⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5138,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1741 100),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2673,Z6608,Z2673,Z2673⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,(R Z5177 u127 127),Z892,Z892⟩,⟨(R u100 Z1797 100),(R Z5726 u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u62 Z2789 62),Z6719,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1017 u92 92),Z5305,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 Z2080 104),(R Z5821 u109 109),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u123 123),Z7079,(R (R (R Z3119 u92 92) u116 116) u123 123),(R (R (R Z3119 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4883 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1195,(R (R Z5434 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u100 Z2276 100),Z6056,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3386,(R (R Z7488 u55 55) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z683,(R Z5011 u127 127),Z683,Z683⟩,⟨Z1471,(R Z5584 u93 93),Z1471,Z1471⟩,⟨(R u57 Z2509 57),Z6352,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4274,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z913,(R Z5200 u109 109),Z913,Z913⟩,⟨Z1871,(R Z5746 u127 127),Z1871,Z1871⟩,⟨(R (R Z2877 u117 117) u127 127),Z6790,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4810 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z5346 u32 32) u96 96),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z2159,(R Z5852 u127 127),Z2159,Z2159⟩,⟨(R u126 Z3197 126),(R (R Z7172 u55 55) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4903 u76 76) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1242 57),Z5476,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2356 62),Z6124,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3454,(R Z7603 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R Z5052 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u32 32),(R (R Z5614 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2592,(R Z6444 u116 116),Z2592,Z2592⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4747 u76 76) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R (R (R Z5239 u32 32) u96 96) u109 109),Z958,Z958⟩,⟨(R u104 Z1951 104),Z5769,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2945 57),(R Z6855 u55 55),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1103,Z5379,Z1103,Z1103⟩,⟨Z2198,(R (R Z5870 u117 117) u127 127),Z2198,Z2198⟩,⟨(R u126 Z3301 126),(R (R Z7292 u55 55) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4944 u109 109),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1342 28),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2403,Z6212,Z2403,Z2403⟩,⟨Z3521,(R (R Z7732 u55 55) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z769,(R Z5113 u93 93),Z769,Z769⟩,⟨(R u65 Z1698 65),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z6524,Z2652,Z2652⟩,Z3793⟩⟩,⟨⟨⟨Z247,(R (R Z4767 u76 76) u127 127),Z247,Z247⟩,⟨(R u28 Z979 28),Z5271,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2019 71),(R Z5791 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6990 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z441,(R Z4865 u76 76),Z441,Z441⟩,⟨(R u7 Z1137 7),(R Z5408 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z5988,Z2242,Z2242⟩,⟨Z3335,(R Z7394 u55 55),Z3335,Z3335⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R (R Z4983 u32 32) u96 96) u109 109),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u28 Z1403 28),(R Z5545 u93 93),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2452 u127 127),(R Z6288 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3595,(R Z7839 u55 55),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),Z5146,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1749 100),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2681,Z6644,Z2681,Z2681⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z5184,Z899,Z899⟩,⟨Z1817,Z5732,Z1817,Z1817⟩,⟨(R u126 Z2812 126),Z6733,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4792 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5310,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u57 Z2095 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3124,Z7114,Z3124,Z3124⟩⟩,⟨⟨Z503,(R (R Z4888 u76 76) u127 127),Z503,Z503⟩,⟨(R Z1207 u32 32),(R (R Z5438 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2291 u76 76),Z6071,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3413,Z7508,Z3413,Z3413⟩⟩,⟨⟨Z701,Z5016,Z701,Z701⟩,⟨(R u62 Z1509 62),(R (R Z5601 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2541 121),Z6372,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4390 u93 93) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z5209 u32 32) u96 96),Z917,Z917⟩,⟨Z1885,(R Z5752 u127 127),Z1885,Z1885⟩,⟨(R u104 Z2907 104),Z6795,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4816 u76 76) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R (R Z5350 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2164,(R Z5857 u117 117),Z2164,Z2164⟩,⟨(R u126 Z3202 126),Z7199,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u28 Z549 28),Z4912,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1291 28),(R (R Z5484 u109 109) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 Z2364 62),Z6148,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3470,(R Z7642 u55 55),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5060 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5618 u32 32) u96 96),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2610 u116 116),Z6460,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4751 u76 76),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z967,(R (R (R Z5243 u32 32) u96 96) u117 117),Z967,Z967⟩,⟨(R u104 Z1963 104),(R Z5773 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2950 121),Z6897,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1114,Z5383,Z1114,Z1114⟩,⟨Z2219,Z5890,Z2219,Z2219⟩,⟨Z3317,Z7328,Z3317,Z3317⟩⟩,⟨⟨(R u28 Z566 28),Z4956,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1352,(R (R (R Z5514 u32 32) u93 93) u96 96),Z1352,Z1352⟩,⟨Z2413,(R Z6232 u55 55),Z2413,Z2413⟩,⟨Z3531,(R Z7775 u55 55),Z3531,Z3531⟩⟩,⟨⟨Z780,(R (R (R Z5119 u32 32) u96 96) u109 109),Z780,Z780⟩,⟨(R u65 Z1704 65),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6576,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3806⟩⟩,⟨⟨⟨Z269,(R (R (R Z4771 u32 32) u76 76) u96 96),Z269,Z269⟩,⟨Z983,(R Z5277 u109 109),Z983,Z983⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5799,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u57 Z3021 57),(R Z7007 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z459,(R Z4869 u76 76),Z459,Z459⟩,⟨(R u71 Z1158 71),(R Z5416 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2248,Z6016,Z2248,Z2248⟩,⟨Z3352,(R Z7432 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z652,(R (R (R Z4987 u32 32) u96 96) u117 117),Z652,Z652⟩,⟨(R u28 Z1410 28),(R (R Z5559 u93 93) u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2461,Z6304,Z2461,Z2461⟩,⟨Z3613,(R (R Z7852 u55 55) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),Z5154,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1754 100),(R (R Z5650 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2729,Z6664,Z2729,Z2729⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3873,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z5162,Z864,Z864⟩,⟨(R (R Z1787 u3 3) u36 36),Z5711,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u62 Z2774 62),(R Z6696 u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4778 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z988 28),(R Z5294 u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5809,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u57 Z3032 57),Z7044,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,(R (R Z4875 u76 76) u127 127),Z476,Z476⟩,⟨(R u71 Z1169 71),(R Z5425 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2258,Z6036,Z2258,Z2258⟩,⟨Z3373,Z7458,Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z5004 u109 109),Z663,Z663⟩,⟨Z1449,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1449,Z1449⟩,⟨Z2487,Z6324,Z2487,Z2487⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3998 u32 32) u76 76) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z905,(R Z5191 u127 127),Z905,Z905⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5738,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2821 u117 117),Z6755,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1032,(R Z5335 u93 93),Z1032,Z1032⟩,⟨(R u121 Z2125 121),Z5841,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z3182 62),(R Z7144 u55 55),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4894 u76 76) u117 117),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1221,Z5457,Z1221,Z1221⟩,⟨Z2310,(R Z6100 u55 55),Z2310,Z2310⟩,⟨Z3427,(R Z7521 u55 55),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R Z5030 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),(R (R Z5606 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,Z6404,Z2560,Z2560⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4736 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u3 3),(R (R (R Z5222 u32 32) u93 93) u96 96),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z5759,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2936 57),Z6818,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4821 u76 76) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1082,(R Z5369 u117 117),Z1082,Z1082⟩,⟨Z2185,(R Z5862 u127 127),Z2185,Z2185⟩,⟨(R u126 Z3209 126),Z7261,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u28 Z554 28),Z4927,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1331,Z5497,Z1331,Z1331⟩,⟨(R u126 Z2388 126),Z6176,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R Z7684 u55 55),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z746 71),(R Z5088 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R (R Z5623 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2621,Z6484,Z2621,Z2621⟩,Z3778⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4759 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u28 Z972 28),(R Z5260 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1995 7),(R Z5782 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u123 123),Z6942,(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R u121 (R Z2964 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4856 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1125,(R Z5394 u109 109),Z1125,Z1125⟩,⟨Z2233,Z5960,Z2233,Z2233⟩,⟨Z3322,Z7366,Z3322,Z3322⟩⟩,⟨⟨Z609,(R Z4969 u93 93),Z609,Z609⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z5519 u32 32) u93 93) u96 96),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z2425,Z6252,Z2425,Z2425⟩,⟨Z3566,Z7791,Z3566,Z3566⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5124 u32 32) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1735 u36 36),(R (R (R Z5639 u32 32) u96 96) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2668,(R Z6596 u116 116),Z2668,Z2668⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3877,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z882,(R Z5169 u109 109),Z882,Z882⟩,⟨(R u100 Z1793 100),Z5715,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u62 Z2783 62),(R Z6708 u55 55),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4782 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z999,Z5301,Z999,Z999⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5817 u109 109),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u28 Z3091 28),Z7064,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z486,(R (R (R Z4879 u76 76) u109 109) u117 117),Z486,Z486⟩,⟨(R u71 Z1175 71),(R (R Z5430 u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2271,Z6044,Z2271,Z2271⟩,⟨Z3382,Z7475,Z3382,Z3382⟩⟩,⟨⟨Z678,(R Z5008 u117 117),Z678,Z678⟩,⟨Z1461,(R Z5579 u93 93),Z1461,Z1461⟩,⟨Z2499,Z6340,Z2499,Z2499⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z910,(R (R Z5195 u32 32) u96 96),Z910,Z910⟩,⟨(R u100 Z1859 100),(R Z5743 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6775,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4807 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1047,(R (R Z5343 u32 32) u96 96),Z1047,Z1047⟩,⟨Z2145,(R Z5846 u127 127),Z2145,Z2145⟩,⟨(R u62 Z3193 62),Z7167,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4899 u76 76) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1232 u96 96),Z5467,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2348,Z6112,Z2348,Z2348⟩,⟨Z3445,(R Z7538 u55 55),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),(R Z5043 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1566,(R (R Z5611 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2582,Z6428,Z2582,Z2582⟩,Z3741⟩⟩,⟨⟨⟨Z87,(R Z4744 u76 76),Z87,Z87⟩,⟨Z948,(R (R Z5236 u32 32) u96 96),Z948,Z948⟩,⟨Z1931,(R Z5766 u109 109),Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z6852,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1098,Z5375,Z1098,Z1098⟩,⟨Z2189,(R Z5867 u127 127),Z2189,Z2189⟩,⟨(R (R Z3233 u55 55) u64 64),Z7287,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4933 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1339 u89 89),(R (R Z5505 u117 117) u127 127),(R Z1339 u89 89),(R Z1339 u89 89)⟩,⟨(R u126 Z2394 126),Z6192,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,(R Z7722 u55 55),Z3505,Z3505⟩⟩,⟨⟨Z754,(R (R (R Z5102 u32 32) u93 93) u96 96),Z754,Z754⟩,⟨(R u65 Z1692 65),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u55 55),Z6508,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4764 u76 76) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z5265,Z976,Z976⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5786,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6980 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4861 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1129,Z5401,Z1129,Z1129⟩,⟨(R Z2239 u123 123),Z5976,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3326,Z7384,Z3326,Z3326⟩⟩,⟨⟨Z623,(R (R Z4980 u32 32) u96 96),Z623,Z623⟩,⟨(R u28 Z1397 28),(R (R Z5538 u93 93) u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2449 u109 109),Z6272,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3589,(R (R Z7796 u55 55) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5139,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1743,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1743,Z1743⟩,⟨Z2675,Z6620,Z2675,Z2675⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z5178,Z894,Z894⟩,⟨(R u100 Z1799 100),(R (R Z5728 u109 109) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u62 Z2790 62),Z6720,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4789 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5306 u127 127),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2083,(R (R Z5822 u109 109) u127 127),Z2083,Z2083⟩,⟨(R (R Z3120 u92 92) u123 123),(R Z7081 u55 55),(R (R Z3120 u92 92) u123 123),(R (R Z3120 u92 92) u123 123)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4884 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1203 u32 32),(R (R (R Z5435 u32 32) u96 96) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u100 Z2279 100),Z6060,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3388,Z7490,Z3388,Z3388⟩⟩,⟨⟨Z689,(R Z5013 u109 109),Z689,Z689⟩,⟨Z1472,(R (R Z5586 u93 93) u127 127),Z1472,Z1472⟩,⟨(R u57 Z2512 57),Z6356,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4318 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z914,Z5203,Z914,Z914⟩,⟨Z1873,(R Z5747 u117 117),Z1873,Z1873⟩,⟨Z2878,(R Z6791 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z334,(R Z4811 u76 76),Z334,Z334⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5347 u32 32) u96 96),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2161,Z5854,Z2161,Z2161⟩,⟨(R u126 Z3198 126),Z7184,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z545,(R (R Z4908 u32 32) u96 96),Z545,Z545⟩,⟨(R u57 Z1248 57),Z5479,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2358 62),Z6128,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,Z7634,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5053 u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1577 u32 32),(R (R Z5615 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2596,(R Z6448 u55 55),Z2596,Z2596⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4748 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R (R Z5240 u32 32) u96 96),Z961,Z961⟩,⟨(R u104 Z1953 104),(R Z5770 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2946 57),Z6878,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1105,Z5380,Z1105,Z1105⟩,⟨Z2207,(R (R Z5871 u117 117) u127 127),Z2207,Z2207⟩,⟨(R u126 Z3302 126),Z7298,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u28 Z563 28),Z4949,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1346 28),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2404,Z6220,Z2404,Z2404⟩,⟨Z3522,Z7772,Z3522,Z3522⟩⟩,⟨⟨Z771,(R (R Z5116 u32 32) u96 96),Z771,Z771⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R Z6528 u116 116),Z2655,Z2655⟩,Z3801⟩⟩,⟨⟨⟨Z259,(R Z4768 u76 76),Z259,Z259⟩,⟨Z980,(R Z5273 u117 117),Z980,Z980⟩,⟨(R u71 Z2021 71),(R Z5794 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6991 u55 55),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z452,(R Z4866 u76 76),Z452,Z452⟩,⟨(R u7 Z1141 7),Z5409,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,Z5996,Z2243,Z2243⟩,⟨Z3337,Z7399,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R (R Z4984 u32 32) u96 96),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u28 Z1404 28),(R (R Z5547 u93 93) u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6292 u55 55),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3596,(R Z7849 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),Z5148,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1750 100),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2684,(R Z6648 u116 116),Z2684,Z2684⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,Z5185,Z901,Z901⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5733,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u126 Z2813 126),Z6739,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4794 u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5312 u127 127),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u121 Z2112 121),(R Z5830 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7124,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4890 u76 76) u117 117),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1209,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1209,Z1209⟩,⟨Z2297,Z6076,Z2297,Z2297⟩,⟨Z3415,(R Z7510 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z702,(R Z5017 u117 117),Z702,Z702⟩,⟨(R u62 Z1510 62),(R (R Z5602 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2542 121),Z6376,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4462 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,Z5216,Z921,Z921⟩,⟨Z1888,(R Z5753 u109 109),Z1888,Z1888⟩,⟨(R u104 Z2912 104),(R Z6804 u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4817 u76 76) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1078,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1078,Z1078⟩,⟨Z2166,(R Z5858 u117 117),Z2166,Z2166⟩,⟨(R u126 Z3203 126),(R Z7200 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z550,(R Z4913 u109 109),Z550,Z550⟩,⟨(R u28 Z1299 28),(R (R Z5487 u109 109) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u62 Z2365 62),Z6160,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3471,Z7656,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z739 71),Z5062,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5619 u32 32) u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2611,Z6464,Z2611,Z2611⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R Z4753 u76 76),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z968,(R (R Z5244 u32 32) u96 96),Z968,Z968⟩,⟨Z1975,(R Z5775 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6923,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1116,Z5388,Z1116,Z1116⟩,⟨Z2220,Z5910,Z2220,Z2220⟩,⟨Z3318,Z7339,Z3318,Z3318⟩⟩,⟨⟨Z599,Z4959,Z599,Z599⟩,⟨Z1358,(R (R (R Z5515 u32 32) u93 93) u96 96),Z1358,Z1358⟩,⟨Z2415,Z6236,Z2415,Z2415⟩,⟨Z3534,Z7778,Z3534,Z3534⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5120 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1706,(R (R Z5635 u32 32) u96 96),Z1706,Z1706⟩,⟨(R (R Z2663 u116 116) u123 123),Z6580,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3823⟩⟩,⟨⟨⟨Z270,(R Z4773 u76 76),Z270,Z270⟩,⟨(R u28 Z984 28),(R Z5281 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5800,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u57 Z3022 57),(R Z7008 u55 55),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z461,(R Z4870 u76 76),Z461,Z461⟩,⟨(R u71 Z1161 71),(R (R (R Z5418 u32 32) u93 93) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2249,Z6020,Z2249,Z2249⟩,⟨Z3353,Z7440,Z3353,Z3353⟩⟩,⟨⟨Z653,(R (R Z4988 u32 32) u96 96),Z653,Z653⟩,⟨(R u28 Z1414 28),(R (R Z5560 u93 93) u109 109),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6308,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3620⟩,⟨⟨(R u65 Z847 65),Z5155,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1755,Z1755⟩,⟨Z2738,(R Z6668 u116 116),Z2738,Z2738⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33308 ok33308)
