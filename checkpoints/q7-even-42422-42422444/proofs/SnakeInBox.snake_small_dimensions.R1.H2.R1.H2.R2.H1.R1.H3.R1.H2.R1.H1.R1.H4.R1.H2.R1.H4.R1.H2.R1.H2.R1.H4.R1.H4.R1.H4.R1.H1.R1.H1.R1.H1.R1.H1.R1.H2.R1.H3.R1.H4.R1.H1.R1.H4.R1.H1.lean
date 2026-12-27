import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s24370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060401204) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 119858310856748) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964805) (lf 7674737328758622568468) (lf 48933166964805) (lf 48933166964805)) (lf 25233924184)) (node (node (lf 1155085) (lf 125358016593931) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 8486403093894271664182) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 7305658338692754096160) (lf 16040714439) (lf 16040714439)) (lf 3326231)) (node (node (lf 10403111059) (lf 112162401124406) (lf 10403111059) (lf 10403111059)) (node (lf 837769598262853778) (lf 1035937872303800392) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1585318751787155488) (lf 7453277332776530870314) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3318163)) (node (node (lf 103914654638235) (lf 1116992771199516712) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575583) (lf 7674611221371986198536) (lf 12953575583) (lf 12953575583)) (lf 130307900334283) (lf 13691486347))) (node (node (node (lf 1204363) (lf 100064618528822) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1035927976698888244) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 1044926383081701398) (lf 128107132035209) (lf 128107132035209)) (lf 16577847519)) (node (node (lf 385041) (lf 136354072559627) (lf 385041) (lf 385041)) (node (lf 8707709974640019669132) (lf 9150639002936354357302) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794259) (lf 6494001601647080685604) (lf 1794259) (lf 1794259)) (lf 3424553)) (node (node (lf 10256632915856606773254) (lf 119860190478408) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 125358956118102) (lf 135802102669479) (lf 135802102669479)) (node (lf 8634112179769926238370) (lf 8191246178216592326704) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375473)) (node (node (lf 2080595991) (lf 125358016593960) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 1071957875511640072) (lf 106115691389105) (lf 106115691389105)) (lf 1067481769849749676) (lf 3489988619))) (node (node (node (lf 4630814725) (lf 102260353220619) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 1035937872303685684) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 7969930271034297679894) (lf 129207314800843) (lf 129207314800843)) (lf 3318163)) (node (node (lf 1695879) (lf 100066027552808) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 1026922976333447226) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 936849888569327652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3359031)) (node (node (lf 14564139159) (lf 1035953269090599012) (lf 14564139159) (lf 14564139159)) (node (lf 1414162721943142426) (lf 7674476113383164837896) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400242012120989734) (lf 972891881070067792) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539321)) (node (node (lf 14966841503) (lf 112161729183788) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 6272586616372495335436) (lf 5033730115) (lf 5033730115)) (lf 24696963120) (lf 128651921014824))) (node (node (node (lf 1630343) (lf 1053947873035026443) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 1035953265466703924) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 7674611231267590848538) (lf 5436465223) (lf 5436465223)) (lf 3326221)) (node (node (lf 9731940489) (lf 1053936881274535980) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544912) (lf 1053954475876499520) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122060489244874) (lf 855785095410728998) (lf 122060489244874) (lf 122060489244874)) (lf 3178821)) (node (node (lf 1269787) (lf 1116987273641295912) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 828750301493461000) (lf 12953559197) (lf 12953559197)) (node (lf 136904835915977) (lf 7969930297422576746566) (lf 136904835915977) (lf 136904835915977)) (lf 10470121512)) (node (node (lf 2886000675) (lf 8633913990591875072044) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 7453376395475658784780) (lf 47834058006599) (lf 47834058006599)) (lf 8121147495) (lf 119858310512651)))) (node (node (node (node (lf 286739) (lf 125351036878859) (lf 286739) (lf 286739)) (node (lf 29140078338053) (lf 1035947772606201900) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964745) (lf 6125039690877872898070) (lf 48933166964745) (lf 48933166964745)) (lf 1153058410315186360)) (node (node (lf 1206988890263601156) (lf 125353386082390) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 95119232770189) (lf 1026932877441138742) (lf 95119232770189) (lf 95119232770189)) (node (lf 663625) (lf 7305703374689027883040) (lf 663625) (lf 663625)) (lf 3293467)) (node (node (lf 1220629) (lf 1053942378832674870) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 1035947774485250120) (lf 169328347742228) (lf 169328347742228)) (node (lf 6778806339) (lf 7674755355251759988778) (lf 6778806339) (lf 6778806339)) (lf 3391845)) (node (node (lf 103914654638221) (lf 900825483422728232) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 7305703361494888349704) (lf 12819325103) (lf 12819325103)) (lf 131407411765419) (lf 125354795655268))) (node (node (node (lf 1597587) (lf 1026920777309929483) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 119859250151476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874296258696) (lf 1044931880639922198) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 140753999085790)) (node (node (lf 647215) (lf 1053967666190827620) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 8412580091001303466042) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 6494019616045590200356) (lf 14698569875) (lf 14698569875)) (lf 3244331)) (node (node (lf 84023517546408279781031942) (lf 14631403676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 1053967664244621398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 195719848542244) (lf 8191291214212866113584) (lf 195719848542244) (lf 195719848542244)) (lf 3482023)) (node (node (lf 6375596055) (lf 136347495612456) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 7674737322161552801800) (lf 106115557171377) (lf 106115557171377)) (lf 7449927759) (lf 102263909990440))) (node (node (node (lf 10000375941) (lf 1035930175722176523) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732491784) (lf 125358016593972) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8634058124478226456714) (lf 6272613645666841002010) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3383707)) (node (node (lf 7600842271574581133446) (lf 13691486248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 8634103149472806371386) (lf 12819226791) (lf 12819226791)) (node (lf 8120901719) (lf 1044939578160955428) (lf 8120901719) (lf 8120901719)) (lf 3440955)) (node (node (lf 12416360585) (lf 1117021360918298730) (lf 12416360585) (lf 12416360585)) (node (lf 105015911276699) (lf 7674512142180183867400) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407277777095) (lf 127558248497246) (lf 131407277777095) (lf 131407277777095)) (lf 3383707)) (node (node (lf 1297071879269629968) (lf 1035922479140732972) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14161600707) (lf 828753600296828940) (lf 14161600707) (lf 14161600707)) (lf 974899) (lf 819749699241558060))) (node (node (node (lf 79791760605864921497911300) (lf 109960223178824) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 1117021358502264884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989323) (lf 909828290133966874) (lf 6375989323) (lf 6375989323)) (lf 3260687)) (node (node (lf 10805715081) (lf 105563585773620) (lf 10805715081) (lf 10805715081)) (node (lf 105564995960976) (lf 1053962172457893952) (lf 105564995960976) (lf 105564995960976)) (node (lf 1826911) (lf 936849888703545382) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 120407194837147) (lf 13690634280) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244527) (lf 7969714090555602108424) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108541542600) (lf 1044953874094030918) (lf 128108541542600) (lf 128108541542600)) (lf 10470088756)) (node (node (lf 12013838499) (lf 8412580083304722071596) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 675621312529612820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7986798647) (lf 1053936877918584843)))) (node (node (node (node (lf 1106053) (lf 136348502523956) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 9150611975841031946284) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 6272631657866327261206) (lf 48933703852041) (lf 48933703852041)) (lf 1941693)) (node (node (lf 95118293049477) (lf 136348502523990) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 1035927976699150390) (lf 130304007577765) (lf 130304007577765)) (node (lf 941365585509941392) (lf 891800691847757856) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244321)) (node (node (lf 1220755) (lf 1116994972639232058) (lf 1220755) (lf 1220755)) (node (lf 11437512784544503578662) (lf 9150639012831959007304) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772459235) (lf 891813893100847152) (lf 15772459235) (lf 15772459235)) (lf 3359079)) (node (node (lf 846764701413228684) (lf 1035933474257109032) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7084410014100092207262) (lf 8781442887394336833544) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1062978719843958954) (lf 128653330538602))) (node (node (node (lf 1409359877) (lf 1116992772206690358) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 119859652853812) (lf 127005875298467) (lf 127005875298467)) (node (lf 1486230763019452426) (lf 891813891356016662) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 135255903944894)) (node (node (lf 1302673) (lf 1117018061242564708) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 8412616119798322495546) (lf 4228243499) (lf 4228243499)) (node (lf 14497235092) (lf 792723698934480932) (lf 14497235092) (lf 14497235092)) (lf 3440941)) (node (node (lf 10134659209) (lf 136353133330552) (lf 10134659209) (lf 10134659209)) (node (lf 136902151184567) (lf 1053968771272491110) (lf 136902151184567) (lf 136902151184567)) (node (lf 1062977070778040484) (lf 127556101013566) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3424627)) (node (node (lf 10805829783) (lf 136354072559656) (lf 10805829783) (lf 10805829783)) (node (lf 7121298999747529801888) (lf 7969930263337716285448) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 131407411994799) (lf 9060401192))) (node (node (node (lf 1105927) (lf 1116994970222805003) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 14630436916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 7453223280784909303834) (lf 130305886871693) (lf 130305886871693)) (lf 3260681)) (node (node (lf 3288473613) (lf 136349911810088) (lf 3288473613) (lf 3288473613)) (node (lf 4362477615) (lf 900825484362317888) (lf 4362477615) (lf 4362477615)) (node (lf 16711885001) (lf 828759099599880230) (lf 16711885001) (lf 16711885001)) (lf 3277119)) (node (node (lf 14563942537) (lf 864785690750451752) (lf 14563942537) (lf 14563942537)) (node (lf 855787295844221082) (lf 6493929528659879837704) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135805726941383) (lf 7969930293024530235454) (lf 135805726941383) (lf 135805726941383)) (lf 100064618266635)) (node (node (lf 10805813393) (lf 7379517379178834346028) (lf 10805813393) (lf 10805813393)) (node (lf 1017928978064261315) (lf 7453277316283856453644) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 2023651) (lf 864785690750451723))) (node (node (node (lf 106507) (lf 1026930675263766600) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 8412553067204515938358) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 8191264180520473935898) (lf 14027448523) (lf 14027448523)) (lf 3227925)) (node (node (lf 14027071633) (lf 14631010356) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 9150639008433912496192) (lf 3959857203) (lf 3959857203)) (node (lf 122610177917086) (lf 1071957877524906022) (lf 122610177917086) (lf 122610177917086)) (lf 3342663)) (node (node (lf 120409073901723) (lf 126450682724392) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 7674584199774221926408) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1925227) (lf 1044957173836922968) (lf 1925227) (lf 1925227)) (lf 100066028249142)) (node (node (lf 15235080355) (lf 900814489246040108) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 828753600833699860) (lf 127007486189767) (lf 127007486189767)) (lf 16712130743) (lf 102263641554996)))) (node (node (node (node (lf 1597573) (lf 864791193073483830) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 900819985864507444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 1044925283570057238) (lf 128107668906183) (lf 128107668906183)) (lf 17249001663)) (node (node (lf 6346382602072256233604) (lf 126458467762187) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 1053962171786805302) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912656949392) (lf 1044949473497317408) (lf 114912656949392) (lf 114912656949392)) (lf 3211559)) (node (node (lf 1220741) (lf 1026926278626541632) (lf 1220741) (lf 1220741)) (node (lf 105015777091763) (lf 128657491853418) (lf 105015777091763) (lf 105015777091763)) (node (lf 15504007363) (lf 1044939578966261808) (lf 15504007363) (lf 15504007363)) (lf 3391851)) (node (node (lf 2214846491) (lf 109956934729768) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 936849886690279432) (lf 175926223028256) (lf 175926223028256)) (lf 15906726061) (lf 136349911810059))) (node (node (node (lf 2483134469) (lf 112162669387834) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 112163608395828) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 7674737329858134196246) (lf 120410282221763) (lf 120410282221763)) (lf 3162371)) (node (node (lf 1433739) (lf 1117019160754192486) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 112162668986426) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 7969786163542802956324) (lf 52232775720983) (lf 52232775720983)) (lf 3391797)) (node (node (lf 12416458903) (lf 125358956576868) (lf 12416458903) (lf 12416458903)) (node (lf 1531963) (lf 9150639028225121796196) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 936857586492899398) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 12819095707) (lf 819749693805723692) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933327044768) (lf 8191327221019652587528) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040911023) (lf 125353386082344))) (node (node (node (lf 581639) (lf 105558888153099) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 125358956118068) (lf 129204227498147) (lf 129204227498147)) (node (lf 129756131049612) (lf 6494019610548032061466) (lf 129756131049612) (lf 129756131049612)) (lf 3195149)) (node (node (lf 5435957257) (lf 900814493943660588) (lf 5435957257) (lf 5435957257)) (node (lf 4362477609) (lf 8633977051981774651456) (lf 4362477609) (lf 4362477609)) (node (lf 122610245066955) (lf 7969786164642314584102) (lf 122610245066955) (lf 122610245066955)) (lf 3440961)) (node (node (lf 972865490509791368) (lf 119858310512680) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559227) (lf 8191029983444245594120) (lf 12953559227) (lf 12953559227)) (node (lf 9076843046387410583718) (lf 127556636950596) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9060401163)) (node (node (lf 864779649745649808) (lf 7379535393577343860780) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11953940559313576148996) (lf 909828289194442764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1859763) (lf 900814492802809900))) (node (node (node (lf 1155211) (lf 1117002668079775816) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 918844287360761910) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893198023) (lf 828752502127362080) (lf 13893198023) (lf 13893198023)) (lf 3211543)) (node (node (lf 5570207763) (lf 136349911810100) (lf 5570207763) (lf 5570207763)) (node (lf 12282388643) (lf 1053954476413370440) (lf 12282388643) (lf 12282388643)) (node (lf 729169) (lf 8191246172719034187814) (lf 729169) (lf 729169)) (lf 3342667)) (node (node (lf 8043618172539944263818) (lf 864791188308672552) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575611) (lf 747672309497905160) (lf 12953575611) (lf 12953575611)) (lf 1630363545428901930) (lf 109961632866376)) (node (node (lf 1351717) (lf 8633977040986658373676) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 127555698065428) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2039929) (lf 105557411659787))))) (node (node (node (node (node (lf 286725) (lf 5771788299) (lf 286725) (lf 286725)) (node (lf 29139809902597) (lf 1026915279752052780) (lf 29139809902597) (lf 29139809902597)) (node (lf 40136939708425) (lf 7969885233938512265236) (lf 40136939708425) (lf 40136939708425)) (lf 141303956300009)) (node (node (lf 9887652990688889487364) (lf 126457528238091) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 8633977046484216512566) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 7674593220167616217120) (lf 16040845519) (lf 16040845519)) (lf 3162395)) (node (node (lf 14161207443) (lf 119858982518838) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856932) (lf 1053952271081717832) (lf 169328347856932) (lf 169328347856932)) (node (lf 1859683) (lf 1044931881982099498) (lf 1859683) (lf 1859683)) (lf 3490145)) (node (node (lf 86322065875085) (lf 112162668757032) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309487) (lf 828759097586614280) (lf 105015911309487) (lf 105015911309487)) (lf 130307900137643) (lf 14631010439))) (node (node (node (lf 1335435) (lf 100061329932299) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 1116992771199516724) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906121) (lf 792716002353086486) (lf 128107668906121) (lf 128107668906121)) (lf 16577847487)) (node (node (lf 647185) (lf 136354072715384) (lf 647185) (lf 647185)) (node (lf 8707709976289488437388) (lf 7379562422871689527354) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 828753601907441700) (lf 1728707) (lf 1728707)) (lf 3457321)) (node (node (lf 10256777031044682629126) (lf 1026930676673052744) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7010591510958326464662) (lf 126458467762262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 1044943977012838448) (lf 1876069) (lf 1876069)) (lf 3408241)) (node (node (lf 4228112411) (lf 128656551526440) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 7674701293364533772296) (lf 106115691389089) (lf 106115691389089)) (lf 1957999) (lf 100064618266664))) (node (node (node (lf 9463472261) (lf 1026922978682372154) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 1053952271081603124) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 8191291199919214952470) (lf 129207314768067) (lf 129207314768067)) (lf 3449251)) (node (node (lf 1433759) (lf 102265050841128) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1026940574290968634) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 999900283352629284) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3522871)) (node (node (lf 10805747849) (lf 1053967667600113764) (lf 10805747849) (lf 10805747849)) (node (lf 11584834533905444192282) (lf 6493920521460625080328) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 131407277777123) (lf 127557308973136) (lf 131407277777123) (lf 131407277777123)) (lf 3187075)) (node (node (lf 1318945) (lf 94563771777068) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 7453178237092054122508) (lf 5570601027) (lf 5570601027)) (lf 202317522141232) (lf 136348502523944))) (node (node (node (lf 1122313) (lf 1116998269764829248) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 1053967664244621364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 8191120065332397817882) (lf 6376005711) (lf 6376005711)) (lf 3162383)) (node (node (lf 10805715085) (lf 1116987276057837612) (lf 10805715085) (lf 10805715085)) (node (lf 105564995961004) (lf 1053947873035206720) (lf 105564995961004) (lf 105564995961004)) (node (lf 122060489244826) (lf 101166210383910) (lf 122060489244826) (lf 122060489244826)) (lf 3195205)) (node (node (lf 1270031589404983306) (lf 102258474123304) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12684992669) (lf 720650711733633032) (lf 12684992669) (lf 12684992669)) (node (lf 136904835899593) (lf 8191291226307494019142) (lf 136904835899593) (lf 136904835899593)) (lf 94568470077484)) (node (node (lf 3422871587) (lf 7379562415175108132908) (lf 3422871587) (lf 3422871587)) (node (lf 56630687899719) (lf 8191264172823892541452) (lf 56630687899719) (lf 56630687899719)) (lf 8121147479) (lf 1026915279751708683)))) (node (node (node (node (lf 548883) (lf 126452897726516) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1053962171115716652) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 7305631311597431685142) (lf 48933703852101) (lf 48933703852101)) (lf 1153058410315055288)) (node (node (lf 95118293082253) (lf 125351037157387) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 1117004869988712502) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858317001) (lf 1044931881311010848) (lf 114912858317001) (lf 114912858317001)) (lf 3490079)) (node (node (lf 1243022085866012676) (lf 119859250954298) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1499191) (lf 1117012567778066504) (lf 1499191) (lf 1499191)) (node (lf 6778806307) (lf 7969903260431649685546) (lf 6778806307) (lf 6778806307)) (lf 3424613)) (node (node (lf 103914386137229) (lf 112163071459368) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 7674638242969750470664) (lf 12819325087) (lf 12819325087)) (lf 1071986469458690250) (lf 125354795688036))) (node (node (node (lf 1597603) (lf 1035927978913873974) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 1026922976333217844) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769480) (lf 8781442895090918227990) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140753999085758)) (node (node (lf 81605370723245044590002182) (lf 1053967664244621323) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 918844287629197370) (lf 4228259887) (lf 4228259887)) (node (lf 14564352149) (lf 7010528450110397169700) (lf 14564352149) (lf 14564352149)) (lf 3309867)) (node (node (lf 12282159251) (lf 125358017052772) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 1035953273251348580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 195719848296484) (lf 8191327243009885143088) (lf 195719848296484) (lf 195719848296484)) (lf 3539313)) (node (node (lf 6375858207) (lf 125358956118056) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 7969885227341442498568) (lf 106115288670369) (lf 106115288670369)) (lf 7449927727) (lf 105562176487464))) (node (node (node (lf 11074117765) (lf 1053944576446644282) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 126457528238132) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 7453205266386399789082) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3178761)) (node (node (lf 1187857) (lf 14631010344) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 9150620990736868098106) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882121) (lf 8191327236412815376420) (lf 66526426882121) (lf 66526426882121)) (lf 3473723)) (node (node (lf 14563844233) (lf 94561490010152) (lf 14563844233) (lf 14563844233)) (node (lf 105015911211163) (lf 7969660047360073564168) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407277777063) (lf 130857454469230) (lf 131407277777063) (lf 131407277777063)) (lf 10470088715)) (node (node (lf 10805829789) (lf 1053936877918650412) (lf 10805829789) (lf 10805829789)) (node (lf 15235342531) (lf 7453232280287582666764) (lf 15235342531) (lf 15235342531)) (lf 811059) (lf 819749693805658123))) (node (node (node (lf 9731907717) (lf 109960491614280) (lf 9731907717) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 7379535399074901999670) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 127555698114586) (lf 7449731147) (lf 7449731147)) (lf 3293455)) (node (node (lf 11879456905) (lf 109961632350260) (lf 11879456905) (lf 11879456905)) (node (lf 105564995944592) (lf 1117012567241195584) (lf 105564995944592) (lf 105564995944592)) (node (lf 6376054863) (lf 972878685722574886) (lf 6376054863) (lf 6376054863)) (lf 3211591)) (node (node (lf 102814874558611) (lf 5771788328) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244511) (lf 6493992579054663139336) (lf 35738356244511) (lf 35738356244511)) (node (lf 1117020816129425608) (lf 8191327260602071187536) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 10469408779)) (node (node (lf 15235063971) (lf 8633941012189639344172) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 6493992585651732906004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7986667575) (lf 1116987273641295883)))) (node (node (node (node (lf 1138821) (lf 136347495333899) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 9150620983040286703660) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013063) (lf 6493992586751244533782) (lf 119311039013063) (lf 119311039013063)) (lf 17181802684)) (node (node (lf 112710479093893) (lf 125358956404836) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 1053942375477067830) (lf 130304007577741) (lf 130304007577741)) (node (lf 941365585509941392) (lf 936836688792551456) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260709)) (node (node (lf 10537312403) (lf 900825489059938368) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578646) (lf 14631403606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789635) (lf 936849889374634032) (lf 15369789635) (lf 15369789635)) (lf 3424615)) (node (node (lf 846763051944411276) (lf 1053947873035026472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 855785093397463048) (lf 1581121) (lf 1581121)) (lf 1071985919098699946) (lf 128653330300939))) (node (node (node (lf 2483101701) (lf 1116992771199516683) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 1026926274868150324) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 127555698081814) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2105593)) (node (node (lf 1433745) (lf 1053968763756265483) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 8486403096093294919738) (lf 7449468971) (lf 7449468971)) (node (lf 1720468) (lf 7305703376888051138596) (lf 1720468) (lf 1720468)) (lf 3457325)) (node (node (lf 12416376981) (lf 14631010390) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 1117019166055792742) (lf 16711622839) (lf 16711622839)) (node (lf 127558718603428) (lf 108863999754308) (lf 127558718603428) (lf 127558718603428)) (lf 3252619)) (node (node (lf 12819112095) (lf 1035953265466703912) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545776) (lf 8191291192222633558024) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16040943823) (lf 5771689995))) (node (node (node (lf 73735) (lf 900825487650652224) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 125351037157428) (lf 102816082665643) (lf 102816082665643)) (node (lf 129756332400842) (lf 6272640667264605274138) (lf 129756332400842) (lf 129756332400842)) (lf 3293449)) (node (node (lf 5435957261) (lf 94568469397548) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 981894682815037504) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777865) (lf 792724798446108710) (lf 1777865) (lf 1777865)) (lf 3350935)) (node (node (lf 14564139169) (lf 900814488306286632) (lf 14564139169) (lf 14564139169)) (node (lf 855787295844155546) (lf 675614715459846152) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 131407143297191) (lf 1044953873557159998) (lf 131407143297191) (lf 131407143297191)) (lf 102263641554955)) (node (node (lf 12953329821) (lf 819749695953223724) (lf 12953329821) (lf 12953329821)) (node (lf 55530236715075) (lf 1044931879968833548) (lf 55530236715075) (lf 55530236715075)) (lf 2023635) (lf 900814488306286599))) (node (node (node (lf 221195) (lf 1026930675532202056) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 7379562420672666271798) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1044946174559731738) (lf 14027448519) (lf 14027448519)) (lf 3277077)) (node (node (lf 14027202705) (lf 125354795368500) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 112163608510536) (lf 3557187603) (lf 3557187603)) (node (lf 6376071249) (lf 936839987327434790) (lf 6376071249) (lf 6376071249)) (lf 3162443)) (node (node (lf 120409073868947) (lf 128649974415400) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 1044925282630533128) (lf 106115691405495) (lf 106115691405495)) (lf 61030076604459) (lf 102265051471930)) (node (node (lf 12013887651) (lf 981894681472860204) (lf 12013887651) (lf 12013887651)) (node (lf 927851487757353094) (lf 747678906567671828) (lf 927851487757353094) (lf 927851487757353094)) (lf 2023655) (lf 102258474123275)))) (node (node (node (node (lf 1204359) (lf 864791188308672523) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 100061329932340) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147913) (lf 6494001593950499291158) (lf 128106595147913) (lf 128106595147913)) (lf 17248936159)) (node (node (lf 7526974222789667537028) (lf 128657491288170) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 1117012566570106934) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1044953871543894048) (lf 1728595) (lf 1728595)) (lf 3227943)) (node (node (lf 10537312389) (lf 1116998271174115392) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091751) (lf 136354073247864) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007331) (lf 891809487940780080) (lf 15504007331) (lf 15504007331)) (lf 3441003)) (node (node (lf 2214846487) (lf 119860189790248) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 972878683709308936) (lf 175926222913568) (lf 175926222913568)) (lf 15906676941) (lf 136349911965816))) (node (node (node (lf 4630618117) (lf 112162668757003) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 109956934729780) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206375243971) (lf 7969885235038023893014) (lf 129206375243971) (lf 129206375243971)) (lf 3195139)) (node (node (lf 1695883) (lf 1117021359509012586) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 119860459159610) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 8191147092427720228900) (lf 48934106488855) (lf 48934106488855)) (lf 3424565)) (node (node (lf 14563942551) (lf 126458468204646) (lf 14563942551) (lf 14563942551)) (node (lf 34638576050203) (lf 9150639029324633423974) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 972886383511928902) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 14966579355) (lf 837764092583641132) (lf 14966579355) (lf 14966579355)) (node (lf 9445602263833815416992) (lf 1044953869933281288) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1076488969238724782) (lf 125351036780555))) (node (node (node (lf 1122439) (lf 119859653435456) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 126458467762228) (lf 129205167038635) (lf 129205167038635)) (node (lf 129756332400780) (lf 828755800259641370) (lf 129756332400780) (lf 129756332400780)) (lf 3244301)) (node (node (lf 3288604689) (lf 112161730035756) (lf 3288604689) (lf 3288604689)) (node (lf 4362477585) (lf 9150485886046581620800) (lf 4362477585) (lf 4362477585)) (node (lf 122610245066907) (lf 8191147093527231856678) (lf 122610245066907) (lf 122610245066907)) (lf 3473729)) (node (node (lf 972878684649324680) (lf 1026915279751708712) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685107373) (lf 6272586614173472079880) (lf 12685107373) (lf 12685107373)) (node (lf 9076870067985174806694) (lf 972891874627551300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 126452897726475)) (node (node (lf 1335331) (lf 918836590108164140) (lf 1335331) (lf 1335331)) (node (lf 11953940559313576148996) (lf 127555697999884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1728691) (lf 112161729118219))) (node (node (node (lf 1269899) (lf 14631403655) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458380) (lf 900819986804178998) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 7305649331493499338784) (lf 14966972619) (lf 14966972619)) (lf 3227927)) (node (node (lf 1812127763) (lf 837769596718497846) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 1117004871196672072) (lf 12282388627) (lf 12282388627)) (node (lf 729121) (lf 7969930279830390702118) (lf 729121) (lf 729121)) (lf 3359063)) (node (node (lf 8043618172539877081226) (lf 900819985864507432) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372703) (lf 7305658325498614562824) (lf 106115691372703) (lf 106115691372703)) (lf 1630361895557480490) (lf 109961632350219)) (node (node (lf 55528894275619) (lf 9150485875051465343020) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 891794094777991188) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 206716307161176) (lf 109960223064116))))) (node (node (node (node (node (lf 548869) (lf 14630838324) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 1116987273641639980) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852103) (lf 7969930269934786052116) (lf 48933703852103) (lf 48933703852103)) (lf 136904835801273)) (node (node (lf 1206973497100812292) (lf 128656551526411) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130304007577771) (lf 9150485880549023481910) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 6494019613846566944800) (lf 1712209) (lf 1712209)) (lf 3195163)) (node (node (lf 12013756563) (lf 1026920781068402742) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856916) (lf 1117002666804428872) (lf 169328347856916) (lf 169328347856916)) (node (lf 6913040483) (lf 127555698245674) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 103914386186389) (lf 1026922976333217832) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911309471) (lf 7010555456314998652936) (lf 105015911309471) (lf 105015911309471)) (lf 131407411962059) (lf 14631010315))) (node (node (node (lf 1597579) (lf 119858982346806) (lf 1597579) (lf 1597579)) (node (lf 56628540137507) (lf 900822184887795764) (lf 56628540137507) (lf 56628540137507)) (node (lf 972891882211819656) (lf 7305703369191469744150) (lf 972891882211819656) (lf 972891882211819656)) (lf 16577716415)) (node (node (lf 253963) (lf 1035953267681312868) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 918839889582620730) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 7305658340891777351716) (lf 1728659) (lf 1728659)) (lf 3522857)) (node (node (lf 10256777044238822162438) (lf 1035937875927810120) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 128657491050582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 55531981545509) (lf 8781541988576371720240) (lf 55531981545509) (lf 55531981545509)) (lf 3441009)) (node (node (lf 6375596059) (lf 136353133035560) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 936823494653018120) (lf 106115691323553) (lf 106115691323553)) (lf 7449960551) (lf 102263641554984))) (node (node (node (lf 10000343173) (lf 1026922976333217803) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732508196) (lf 1117002666804314164) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8043708269824413548682) (lf 8191327228716233981974) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3482023)) (node (node (lf 1695903) (lf 105563585773608) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 1117012566838542394) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 127555698196516) (lf 1777753) (lf 1777753)) (lf 3359035)) (node (node (lf 12416458901) (lf 1117018062383415396) (lf 12416458901) (lf 12416458901)) (node (lf 105016045559979) (lf 666607516205088776) (lf 105016045559979) (lf 105016045559979)) (node (lf 128108608643239) (lf 999917876880851032) (lf 128108608643239) (lf 128108608643239)) (lf 3219847)) (node (node (lf 4362346527) (lf 119858310578220) (lf 4362346527) (lf 4362346527)) (node (lf 5033746499) (lf 7305631306099873546252) (lf 5033746499) (lf 5033746499)) (lf 24696717360) (lf 136347495235595))) (node (node (node (lf 9740061023700435124228) (lf 1116998268757737483) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 1117018059967332404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 8781415875692177211418) (lf 7449747535) (lf 7449747535)) (lf 3211535)) (node (node (lf 11879456909) (lf 100066027552820) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 1026940574693621824) (lf 97318457409680) (lf 97318457409680)) (node (lf 122060489179290) (lf 891813892429758502) (lf 122060489179290) (lf 122060489179290)) (lf 3227973)) (node (node (lf 10404224882845061103626) (lf 105557411659816) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1564735) (lf 7305631303900850290696) (lf 1564735) (lf 1564735)) (node (lf 1117020816129425608) (lf 1044949476047454278) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 94568469331979)) (node (node (lf 11208532131) (lf 864785692227010604) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 8781559983183671934988) (lf 56630687883331) (lf 56630687883331)) (lf 8121147447) (lf 1035922481355735084)))) (node (node (node (node (lf 548899) (lf 126450682724363) (lf 548899) (lf 548899)) (node (lf 55528894275589) (lf 1117012565899018284) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120437257) (lf 1044923084546768918) (lf 44535120437257) (lf 44535120437257)) (lf 2105581)) (node (node (lf 112710479126669) (lf 126452897726550) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 119858981945398) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 891813892027105312) (lf 114912724066449) (lf 114912724066449)) (lf 3178785)) (node (node (lf 151734014066692) (lf 1026922980091658298) (lf 151734014066692) (lf 151734014066692)) (node (lf 34638307581975) (lf 9150611991234194735176) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181492323) (lf 1044953872214982698) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 720662262378037388) (lf 119859652853800) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819292335) (lf 8191147077034557440008) (lf 12819292335) (lf 12819292335)) (lf 1071986469458690218) (lf 126454307283046))) (node (node (node (lf 7158066364012550996100) (lf 1053942377423388726) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 900825483422728244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874766045320) (lf 855785094336987158) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 140753998954686)) (node (node (lf 1187979) (lf 1117018060974129252) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 900822185827434554) (lf 7449485359) (lf 7449485359)) (node (lf 1769682) (lf 828759099465662500) (lf 1769682) (lf 1769682)) (lf 3375405)) (node (node (lf 819742003734659206) (lf 126457528680550) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 1053967671760863332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 130307766132901) (lf 1044953872617635888) (lf 130307766132901) (lf 130307766132901)) (lf 3359091)) (node (node (lf 86441664369572614550798358) (lf 126458467762216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197695665) (lf 8191246156226359771144) (lf 141300197695665) (lf 141300197695665)) (lf 16040943847) (lf 105557411561483))) (node (node (node (lf 11074183301) (lf 1053944574500093963) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 128656551526452) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 6272631660065350516762) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3211529)) (node (node (lf 1140957193) (lf 125354795368488) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 9150639005135377612858) (lf 16040583343) (lf 16040583343)) (node (lf 8120901705) (lf 1044953871812329508) (lf 8120901705) (lf 8120901705)) (lf 3162431)) (node (node (lf 14564139157) (lf 819749693805658152) (lf 14564139157) (lf 14564139157)) (node (lf 102816351084699) (lf 5903633718300100444168) (lf 102816351084699) (lf 102816351084699)) (node (lf 135805324288199) (lf 7674737351848366751806) (lf 135805324288199) (lf 135805324288199)) (lf 9060024331)) (node (node (lf 106113677910173) (lf 1116987273641361452) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161633475) (lf 828755799320117260) (lf 14161633475) (lf 14161633475)) (lf 679987) (lf 837764097751072812))) (node (node (node (lf 900799099506311300) (lf 119860190306376) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 918836590779252790) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 7453340374375221149722) (lf 6375989319) (lf 6375989319)) (lf 3178773)) (node (node (lf 14026940553) (lf 13691486260) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 8634103152771341254720) (lf 1466419) (lf 1466419)) (node (lf 14967070927) (lf 999900283486847014) (lf 14967070927) (lf 14967070927)) (lf 3227975)) (node (node (lf 120407060603027) (lf 14630158376) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211759) (lf 828752500516749320) (lf 35738356211759) (lf 35738356211759)) (node (lf 136355080093896) (lf 1044953874765119568) (lf 136355080093896) (lf 136355080093896)) (lf 10470121524)) (node (node (lf 11476983971) (lf 9150449846254446313516) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 1044925283435839508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2040055) (lf 100064618266676)))) (node (node (node (node (lf 1204357) (lf 837769595309211702) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 9150638997438796218412) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035271) (lf 828752501456273430) (lf 128107132035271) (lf 128107132035271)) (lf 17249001711)) (node (node (lf 112711552835717) (lf 125358956118027) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 1026940574022533174) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912791199888) (lf 7969885240535582031904) (lf 114912791199888) (lf 114912791199888)) (lf 3309861)) (node (node (lf 10537312389) (lf 112163072213056) (lf 10537312389) (lf 10537312389)) (node (lf 11437512780695877238806) (lf 125358956970084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789603) (lf 127555698294832) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 846764701413179532) (lf 1116998268757737512) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356162593) (lf 101164197117960) (lf 35738356162593) (lf 35738356162593)) (lf 15906726117) (lf 128653330571370))) (node (node (node (lf 4630585349) (lf 864793387331960843) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 1035933474257109044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416455883) (lf 936831191234412566) (lf 120410416455883) (lf 120410416455883)) (lf 2105537)) (node (node (lf 1695889) (lf 1117019160485757030) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 8633977048683239768122) (lf 4228243495) (lf 4228243495)) (node (lf 1769620) (lf 7453277329477995986980) (lf 1769620) (lf 1769620)) (lf 3522861)) (node (node (lf 14563860629) (lf 125354795368534) (lf 14563860629) (lf 14563860629)) (node (lf 16711688377) (lf 1117021365079048298) (lf 16711688377) (lf 16711688377)) (node (lf 129757741858980) (lf 114361557975108) (lf 129757741858980) (lf 129757741858980)) (lf 3375481)) (node (node (lf 14966595743) (lf 1117018059967332392) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545760) (lf 1044949471886704648) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040943791) (lf 14630838312))) (node (node (node (lf 188423) (lf 112163071459339) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 126450683002932) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260748) (lf 828753601236353050) (lf 114362968260748) (lf 114362968260748)) (lf 3326217)) (node (node (lf 2214731785) (lf 819749700650844204) (lf 2214731785) (lf 2214731785)) (node (lf 3288703017) (lf 8412616123096857378880) (lf 3288703017) (lf 3288703017)) (node (lf 2040025) (lf 7305703377987562766374) (lf 2040025) (lf 2040025)) (lf 3375425)) (node (node (lf 14564139145) (lf 112161729118248) (lf 14564139145) (lf 14564139145)) (node (lf 846779546229620890) (lf 7305586267904576503816) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9076870068535266394310) (lf 936857579513495620) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 105562176487435)) (node (node (lf 106113677893777) (lf 981884785868062764) (lf 106113677893777) (lf 106113677893777)) (node (lf 1459221259681833026) (lf 855785093665898508) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 2023603) (lf 900814492534374444))) (node (node (node (lf 352267) (lf 1035937874518523976) (lf 352267) (lf 352267)) (node (lf 11068262641749675245580) (lf 981890284097372214) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966989007) (lf 1044953871141240858) (lf 14966989007) (lf 14966989007)) (lf 3293461)) (node (node (lf 1543675923) (lf 126454307012660) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 119860459274312) (lf 3959873587) (lf 3959873587)) (node (lf 6376071201) (lf 7674737338654227218470) (lf 6376071201) (lf 6376071201)) (lf 3195211)) (node (node (lf 6862900449933387776138) (lf 136347495333928) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 6494001586253917896712) (lf 106115691405487) (lf 106115691405487)) (lf 1630363545429098570) (lf 102265050841099)) (node (node (lf 15235113123) (lf 8412616112101741101100) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 792714902841458708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023607) (lf 102263909990452)))) (node (node (node (node (lf 1335431) (lf 900819990092513334) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 119858981683252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668971721) (lf 828753600967917590) (lf 128107668971721) (lf 128107668971721)) (lf 17248936127)) (node (node (lf 7527046280383705464964) (lf 128657491050507) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 9150611981338590085174) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151171) (lf 1044957170078826528) (lf 5839151171) (lf 5839151171)) (lf 3309863)) (node (node (lf 47832446984211) (lf 112163609083976) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 1117018065604640868) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772442819) (lf 936845484885573680) (lf 15772442819) (lf 15772442819)) (lf 3539307)) (node (node (lf 4228128799) (lf 1117002666804314152) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421881) (lf 999900281473581064) (lf 106115691421881) (lf 106115691421881)) (lf 15906676909) (lf 94567060045864))) (node (node (node (lf 2483200005) (lf 112162669420602) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 119860189790260) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 8191246163922941165590) (lf 129207314784459) (lf 129207314784459)) (lf 3227907)) (node (node (lf 1302663) (lf 94568469332008) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 1026932877709574202) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1044931881579446308) (lf 52232641372183) (lf 52232641372183)) (lf 3473717)) (node (node (lf 12416376969) (lf 128657491460202) (lf 12416376969) (lf 12416376969)) (node (lf 1414164371814629418) (lf 5534653800828964536328) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13208400242012121219142) (lf 127556637884486) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473785)) (node (node (lf 12819095703) (lf 864785690750517292) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 7453160222693544607756) (lf 1597507) (lf 1597507)) (lf 7449747505) (lf 126452897726504))) (node (node (node (lf 1237127) (lf 1026926274868150283) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 128657491050548) (lf 129204361715875) (lf 129204361715875)) (node (lf 1695823) (lf 7305676349792728727578) (lf 1695823) (lf 1695823)) (lf 3260685)) (node (node (lf 5436088337) (lf 119858311430188) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 119860459208768) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245001371) (lf 1044931881713664038) (lf 122610245001371) (lf 122610245001371)) (lf 3522881)) (node (node (lf 972878685320429704) (lf 1035922479140667432) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12685107357) (lf 7674539163777948139528) (lf 12685107357) (lf 12685107357)) (node (lf 136904835916005) (lf 127557308121156) (lf 136904835916005) (lf 136904835916005)) (lf 136348502523915)) (node (node (lf 2617548835) (lf 981886984891351084) (lf 2617548835) (lf 2617548835)) (node (lf 1459221259681832964) (lf 1071957875780075532) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 135255098540210) (lf 94563771711499))) (node (node (node (lf 1400971) (lf 14631403531) (lf 1400971) (lf 1400971)) (node (lf 1351104630041640972) (lf 981894682143948854) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 1044925284241145888) (lf 16040714443) (lf 16040714443)) (lf 3277079)) (node (node (lf 10134659219) (lf 864791194482769974) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 119860189904968) (lf 12550824099) (lf 12550824099)) (node (lf 663585) (lf 8191291208715307974694) (lf 663585) (lf 663585)) (lf 3277145)) (node (node (lf 88521223397525) (lf 119858981683240) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575607) (lf 7674593206973476683784) (lf 12953575607) (lf 12953575607)) (lf 131407546245323) (lf 13691486343)) (node (node (lf 29140078370853) (lf 119860459044908) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 936830091722784788) (lf 1646665) (lf 1646665)) (lf 25233924214) (lf 109960491499572))))) (node (node (node (node (node (lf 155659) (lf 14630158347) (lf 155659) (lf 155659)) (node (lf 55528088969221) (lf 1026940573351444524) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535120453641) (lf 6272586621870053474326) (lf 44535120453641) (lf 44535120453641)) (lf 1153058410315186392)) (node (node (lf 1206988890464952330) (lf 136353133035531) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 103915460059301) (lf 119860459126838) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465225) (lf 7453250305681208459296) (lf 5436465225) (lf 5436465225)) (lf 3277083)) (node (node (lf 14161240211) (lf 1035927980323160118) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 1026940575230492744) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7181475939) (lf 7453340383171314171946) (lf 7181475939) (lf 7181475939)) (lf 3539297)) (node (node (lf 103914386186381) (lf 1053944574500093992) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 792708305771692040) (lf 12819325111) (lf 12819325111)) (lf 131407411962027) (lf 14631010443))) (node (node (node (lf 1335443) (lf 1026920779659116598) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 112162668757044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044949476249747592) (lf 8191147084731138834454) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040845503)) (node (node (lf 385035) (lf 1035953265466703883) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 981890284365807674) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 1044926384021225508) (lf 14698569923) (lf 14698569923)) (lf 3195179)) (node (node (lf 10256777044239291965446) (lf 1117002669220626504) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925142) (lf 136354072559702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 195719848542276) (lf 7969930285327948841008) (lf 195719848542276) (lf 195719848542276)) (lf 3457393)) (node (node (lf 4228112407) (lf 14630436904) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744801) (lf 127552476184584) (lf 141300197744801) (lf 141300197744801)) (lf 7449960527) (lf 102258474024971))) (node (node (node (lf 11074084997) (lf 1035930177937129530) (lf 11074084997) (lf 11074084997)) (node (lf 1333091880732508168) (lf 14631403572) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8634004080183119200394) (lf 1044957169407737878) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3547567)) (node (node (lf 1695919) (lf 109961632350248) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 8486529196882861523002) (lf 16040452267) (lf 16040452267)) (node (lf 5973401673) (lf 1071957877390688292) (lf 5973401673) (lf 5973401673)) (lf 3391803)) (node (node (lf 14563942549) (lf 1117019161895043174) (lf 14563942549) (lf 14563942549)) (node (lf 105015911276715) (lf 7305577260705321746440) (lf 105015911276715) (lf 105015911276715)) (node (lf 135805726957799) (lf 127557845844056) (lf 135805726957799) (lf 135805726957799)) (lf 3416479)) (node (node (lf 4362346513) (lf 1026915279751774252) (lf 4362346513) (lf 4362346513)) (node (lf 13624729795) (lf 7010501415318493364236) (lf 13624729795) (lf 13624729795)) (lf 974947) (lf 94561490010123))) (node (node (node (lf 9740205138888510980100) (lf 112163608944712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695816810634) (lf 1117019159478976564) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5302214727) (lf 7453277323980437848090) (lf 5302214727) (lf 5302214727)) (lf 3244303)) (node (node (lf 14026940557) (lf 102265050841140) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 1035947773948379200) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120410617757850) (lf 909828290939273254) (lf 120410617757850) (lf 120410617757850)) (lf 3342661)) (node (node (lf 102815008792731) (lf 109955995041832) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244535) (lf 7674566185375712411656) (lf 35738356244535) (lf 35738356244535)) (node (lf 136355080093924) (lf 8191327255104513048646) (lf 136355080093924) (lf 136355080093924)) (lf 94568470110252)) (node (node (lf 11476967587) (lf 981890283426283564) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 1044953870201716748) (lf 56630687948871) (lf 56630687948871)) (lf 7986798679) (lf 1035922479140667403)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974415371) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 8486529189186280128556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 6125057705276382412822) (lf 48933166948361) (lf 48933166948361)) (lf 2105533)) (node (node (lf 112711552868493) (lf 126450683002891) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 1026920777310191670) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199944) (lf 127555698163744) (lf 114912791199944) (lf 114912791199944)) (lf 3211553)) (node (node (lf 10537312403) (lf 1053944577855930426) (lf 10537312403) (lf 10537312403)) (node (lf 11437260579116744491030) (lf 9150620998433449492552) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15504023779) (lf 101166881472560) (lf 15504023779) (lf 15504023779)) (lf 3539301)) (node (node (lf 846764701413228692) (lf 1026926274868150312) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819292319) (lf 1044931879700398088) (lf 12819292319) (lf 12819292319)) (lf 1071986469458493610) (lf 126454307012619))) (node (node (node (lf 872488965) (lf 1053942375476805643) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 112163071459380) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 101165136642070) (lf 1663051) (lf 1663051)) (lf 140753462083774)) (node (node (lf 1187975) (lf 1117018059967332363) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 981894682412384314) (lf 3154468903) (lf 3154468903)) (node (lf 14497235092) (lf 7010555471708161441828) (lf 14497235092) (lf 14497235092)) (lf 3391789)) (node (node (lf 10805764245) (lf 128656551936106) (lf 10805764245) (lf 10805764245)) (node (lf 12953526455) (lf 1117018066544164964) (lf 12953526455) (lf 12953526455)) (node (lf 129757943210210) (lf 891817192172601406) (lf 129757943210210) (lf 129757943210210)) (lf 3391859)) (node (node (lf 10805829787) (lf 128657491050536) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 1044943974328483848) (lf 141300197630113) (lf 141300197630113)) (lf 131407411994831) (lf 109960223064104))) (node (node (node (lf 738671712145571973) (lf 1116994971229945914) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 90067113590792198824411146) (lf 136353133035572) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 6493992588950267789338) (lf 114912724082829) (lf 114912724082829)) (lf 3227913)) (node (node (lf 2214731789) (lf 128653330300968) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 918844288031850560) (lf 1450033) (lf 1450033)) (node (lf 1549304248486510664) (lf 828755801064947750) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3244351)) (node (node (lf 12416458889) (lf 837764092583575592) (lf 12416458889) (lf 12416458889)) (node (lf 855787295844221098) (lf 6124994647185017716744) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 128108608413863) (lf 8191246185913173721150) (lf 128108608413863) (lf 128108608413863)) (lf 9060122635)) (node (node (lf 12953329823) (lf 6863008545114027376684) (lf 12953329823) (lf 12953329823)) (node (lf 15235375299) (lf 7453250294686092181516) (lf 15235375299) (lf 15235375299)) (lf 1666396739890462770) (lf 837764092583575563))) (node (node (node (lf 1138699) (lf 119860190339144) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 981886985562439734) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 7969903251635556663322) (lf 7449731143) (lf 7449731143)) (lf 3195157)) (node (node (lf 11879587985) (lf 10469687348) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 9150620994035402981440) (lf 3691421747) (lf 3691421747)) (node (lf 14967070879) (lf 127555698212902) (lf 14967070879) (lf 14967070879)) (lf 3260743)) (node (node (lf 120409073885339) (lf 125351036878888) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356211743) (lf 7305649318299359805448) (lf 35738356211743) (lf 35738356211743)) (node (lf 136355080077512) (lf 1044957173300052048) (lf 136355080077512) (lf 136355080077512)) (lf 100066028216374)) (node (node (lf 12013854883) (lf 918844286689673260) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 6494001592850987663380) (lf 127007083520195) (lf 127007083520195)) (lf 16712130791) (lf 100059182432267)))) (node (node (node (node (lf 1335429) (lf 837769595577647158) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 864791188308672564) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614601) (lf 8191093041535610290198) (lf 114912455614601) (lf 114912455614601)) (lf 17249001695)) (node (node (lf 112711552966797) (lf 125358956437604) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 1035947773277290550) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912791167120) (lf 7969930276531855818784) (lf 114912791167120) (lf 114912791167120)) (lf 3162407)) (node (node (lf 1286293) (lf 119859653607488) (lf 1286293) (lf 1286293)) (node (lf 11437512784544503480342) (lf 126458468597862) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15772475619) (lf 1071957878195994672) (lf 15772475619) (lf 15772475619)) (lf 3359083)) (node (node (lf 1302559) (lf 112163608395816) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 891813890416492552) (lf 175926223028272) (lf 175926223028272)) (lf 15906726093) (lf 136349911933048))) (node (node (node (lf 1409392645) (lf 900822189115768890) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1053947873035026484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509478091) (lf 999881586957123606) (lf 129206509478091) (lf 129206509478091)) (lf 17249018049)) (node (node (lf 1302667) (lf 1117019159478976523) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 9150485882748046737466) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 7674638258362913259556) (lf 52232775721031) (lf 52232775721031)) (lf 3375413)) (node (node (lf 10805764233) (lf 136349911810134) (lf 10805764233) (lf 10805764233)) (node (lf 136352328261814) (lf 9150621013826612281444) (lf 136352328261814) (lf 136352328261814)) (node (lf 129757943210148) (lf 15570763844) (lf 129757943210148) (lf 129757943210148)) (lf 3408249)) (node (node (lf 10671579287) (lf 1117021358502264872) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595480224) (lf 8781587002582412951560) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16040911055) (lf 14630060043))) (node (node (node (lf 319495) (lf 105562176667712) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 128649974693940) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697804) (lf 7453232287984164061210) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3178765)) (node (node (lf 3288473609) (lf 837764099160358956) (lf 3288473609) (lf 3288473609)) (node (lf 4362477613) (lf 8486403099391829803072) (lf 4362477613) (lf 4362477613)) (node (lf 16711885001) (lf 7674638259462424887334) (lf 16711885001) (lf 16711885001)) (lf 3408193)) (node (node (lf 828750302433935496) (lf 94563771711528) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 855786745484361882) (lf 7674521149379438624776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076870068535266394278) (lf 972886377069330500) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 109960223064075)) (node (node (lf 12953329809) (lf 8412535047308448284716) (lf 12953329809) (lf 12953329809)) (node (lf 1459205866317692932) (lf 891813890684928012) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1859795) (lf 900814488306286603))) (node (node (node (lf 614411) (lf 1117002667811340360) (lf 614411) (lf 614411)) (node (lf 1351106279510458404) (lf 8412580088802280210486) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040730831) (lf 6493992592248802672672) (lf 16040730831) (lf 16040730831)) (lf 3162391)) (node (node (lf 1812111379) (lf 128653330300980) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 1026932878649098312) (lf 12550856883) (lf 12550856883)) (node (lf 6376005665) (lf 7969885243834116915238) (lf 6376005665) (lf 6376005665)) (lf 3244363)) (node (node (lf 8043492070650799079562) (lf 837769590141796392) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 828753600028393480) (lf 106115691405471) (lf 106115691405471)) (lf 1630363545429098538) (lf 105563585773579)) (node (node (lf 8338730055520019054755) (lf 8486403088396713525292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 1044931880505704468) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577781943) (lf 105562176487476)))) (node (node (node (node (lf 1597575) (lf 112162400952374) (lf 1597575) (lf 1597575)) (node (lf 125355869642884) (lf 1026920777309929524) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013001) (lf 8191102048734865047574) (lf 119311039013001) (lf 119311039013001)) (lf 17248805055)) (node (node (lf 253969) (lf 136354072682616) (lf 253969) (lf 253969)) (node (lf 8707709976289488486540) (lf 9150620988537844842550) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 6272640672762163413028) (lf 5839151123) (lf 5839151123)) (lf 3408169)) (node (node (lf 47832447049751) (lf 109961632464968) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 1117019165116268646) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442787) (lf 7674737344151785357360) (lf 15772442787) (lf 15772442787)) (lf 3285391)) (node (node (lf 6375612447) (lf 14631403560) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421857) (lf 127555697967112) (lf 106115691421857) (lf 106115691421857)) (lf 15906480301) (lf 9060122664))) (node (node (node (lf 4630683653) (lf 102260353220615) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 1026930672914726964) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439491) (lf 1044943975268007958) (lf 120410416439491) (lf 120410416439491)) (lf 3260675)) (node (node (lf 1433735) (lf 10469408808) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 1053954475473846330) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 891813892295540772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522869)) (node (node (lf 14563860617) (lf 136354072854648) (lf 14563860617) (lf 14563860617)) (node (lf 1414164371814629402) (lf 630578719186059272) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400242012121219110) (lf 127556906319946) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506553)) (node (node (lf 14966579351) (lf 900814488306352172) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 6051225687487578062860) (lf 4765294659) (lf 4765294659)) (lf 24696963152) (lf 126450682626059))) (node (node (node (lf 1368199) (lf 1035933476472012864) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 136354072559668) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465227) (lf 7453250302382673575962) (lf 5436465227) (lf 5436465227)) (lf 3293453)) (node (node (lf 5436219409) (lf 1026915283510263852) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 1026932878112227392) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410684874907) (lf 8781442903887011250214) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 972878685320413320) (lf 1053936877918584872) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953559213) (lf 6125039683181291503624) (lf 12953559213) (lf 12953559213)) (node (lf 128108608659657) (lf 999917870841004100) (lf 128108608659657) (lf 128108608659657)) (lf 10470088744)) (node (node (lf 2885984291) (lf 8412553061706957799468) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 7453340366678639755276) (lf 1630279) (lf 1630279)) (lf 2023543) (lf 119858311258156))) (node (node (node (lf 1663115) (lf 14631403659) (lf 1663115) (lf 1663115)) (node (lf 1351106279510409228) (lf 8412616117599299239990) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 828753601639006240) (lf 14966972615) (lf 14966972615)) (lf 3293463)) (node (node (lf 10403094675) (lf 900819991501799478) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1026930672914841672) (lf 12550824083) (lf 12550824083)) (node (lf 5973352481) (lf 8191327237512327004198) (lf 5973352481) (lf 5973352481)) (lf 3342681)) (node (node (lf 88521223397517) (lf 1035927976698888232) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 1044926382142177288) (lf 12953575599) (lf 12953575599)) (lf 131407546245291) (lf 13691486219)) (node (node (lf 24741763391493) (lf 1117004869317623852) (lf 24741763391493) (lf 24741763391493)) (node (lf 44535120453701) (lf 127553281490964) (lf 44535120453701) (lf 44535120453701)) (lf 206716307161176) (lf 13690634251))))))
set_option maxRecDepth 524288 in
private def p24370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a72388c2af1c151c362088db080d3014c034406580a60192033c05300cd089e02b8226811301c4044425180ea09420b1c07302c50596039816487d701641f5408380e2020a1f4c05907d10fb602c83ec8457015c115422d80ae08b2094c0550251048e02a8122824b0154092412780aa049a090c055024110c603b8430810b01c4042408780e2021a219c07708651c2e39d87308e0b1cec38946a18e761a82379c73b0e151abe3a386ae8c7b1ccc31e46718e6619c2331c7430cc518e63a186388dbf1d0c37946dd8dbe1b7235fc6df0d7d1ad636f86b48d4b1b7c35241ad8e0a06b2381c7050e051c0639487148dff1ca438645cf8e92173a37ec7490e2d1b9e3a487108da71b4c37f46e38da61b9a34ac7010d291a2e38f86fc8c771d1431d463f8e8a1b8a2e7c72d0b9d06b634581ac801f18fc007463d8c7a003a31dc63b001d18e631c800e9bdb17bc6f64dd180fa37426e5c07d1b95373603e8dcc850f01f41434d9580c23652222c07f0889027603c809c846b017c11a444780fe111a225c07f089508e602f8238846f017c11b423b80be08ea135c07d04d5098e03e826284cb01f4132426780fa099a6c4c07d1b1109a603e82689b1b01f46c643f580c20fd2096c05d0259026e03c809a813301e404c406d80b601b26c0c07b1b0105de03d817682eb01ec0ba43f780c20fda1fcc06107f136a61e38da89b3b03b46ce4e69859a385a337c64d0e8a19bc0864e678b36184a732c51d0059398e35e86b38e521aca707c0d71c1d39862cf829a9cbf167c22943fb80c20fea72ec67b0d9d1a6e1ad8352892703c424943b98d361ccc36743b18772183c1d846f98da61be272dc6570d071d0c3414e5981ea048272bc2a11cab03941744e53840a361a6c5c07d1b15394602d804700d919a623f855a815719a40554e4f81e611cc0644e4d81e611d40644e4b85820ba2339c71f0ce53926374864a9c8f1cac36f86dd073539166de855a8deb1d1437a444980fe1122700c0ab1c02048a226c07f0899390e02f82bd0191390605a80c705c9194e18686529c7f02d41744e0d9c1a020a704c053024537c605880c305c9198e33180aa845337c4114472f8e8e1cbc2e74df780a608fc01980648d3b035412082a90ca7014c32987010d3a089c00480031bed194e02986530cfe3822368c71f0da137e600780ab1bf218ea355c7010d551b9639986e49c7b086c71dc1e7053d1bc636986f09c1b38340554e3980960a2471bc1e70429199633280aa9c6b388c1cd4e3381ca0b82718c053019a020c0338e2f8c9e196a127c33b049d38960618e249c5b01d41274e2b848a1a8c39e4e2985a60e6a363c7470d8d19de33b87430cda0432713c05301aa066c0e481210cf61a42712c0b105d1197e35587010cbd388e39c86d89c431af4351c7290d451b5620a84928d8b1b143a486d51c3f0b641cb47398e761ce2335c66b0155387617883048c9319243624e1b85e20c0a70cc2f1067e1b143a487350bf9385e23b80c88e4f02c405b87268d4f09440558df90d4d193e399864e9c1f015c1208e0e9c2b1d243624e13860638466f485fc9c1f00c403246598e8a1962705c07500ae078470582510d321d143534e0d8cc61d0c32b46678cce02aa376c7330dd9382e0f082289c13019400081209b3b011c6ce4e0780fe381623880c89c0738040554dff9bfe02aa33dc7330cf5380633d87330ccd37fe334867d0241081e3a1867683ff07fc1038203138d37f602a803301aa37d60328def815637bc32546878e3e1a1a34bcdf50d2d37ee3a186968d0b1d1434246e98e861ba26fcc7450cc905e603d81789bef048403286771beb1d0c3254df38e8a19ba10fc07d043d369e03f8da68c83190434e47198e8e1c626f8c69d01561904335421f858a099a10bc217002e087a6f7c7430cc51c9e02480988c8b19143934ddb803200ac10a46c381d60b920bdc07b02f5191e32386c283e3376c36241ef83de07c42ee4dcf86c2373a6f6c4d10ac2181a6f5c10902b137566ea86c49bd31cdc35cc7470d71379e25084ac8c871ce432186d9072d379616783969bc712842574de19b5600b2324c6490da9377e1cc83131bbb1b54360c7490d81376e3a486b69bb30bbc11183108e631cc42e74dd78bda18aa6eac7490e691bee3a486fa9ba70d441a982fd04c91aee39d86ba9ba307d416382649b9f075404681909b9b0b141314dcb858609926e4c59b08a512662cb843d08a5123e24780b50931371e31986089b8b07a40f383549b870d441aa807d03ce0b14132428783ce0a1c1314dc188fe36826dfc37906a1365e1e38d969b7b01fc23c83c7089936ee1ad83549b7302c405a84f09b6f06fc27846cd8e861b326dac6351b670d7c3094db1880a2eba1f9c06107e536be377867d8e3e19f26d6c0bb018200b26d5c1e903d617726d4c06108f20fca6d3c47b0899369624180c89b4711d46d0c1b509e1367e05780bd03b1367602d842100d9366e2f6860a9b3311d424b4d9780fe11e42224d9588e6105c1f94d938b3e36461b186129b1f0d843094d8d8afe362e16382669b1307b41314d878bfa14a46c2c7370e131d1c3844d838b3e184a6c0c10702ed17fe2f285fe9aff128c252802c9afb0b5c2e24d7b85ea0d9c19e4d79899213345684d778992133453d4d7585ae09da6b9c2230489) (q (ReplayFast.packedGroup 6 0x5ea2c2c47d0b0a0f3c2234f4b82c20cfa774c3591dd13d2639b87090a4d1d262f98628885b10a43a4842c9e8f141c2934f358bea0df479a4f458b9217f277dc1b31df53d0e21e84589e83143c6424f3d8b4a14342ba4f3b86c6167c04b829e9e732ddc671840319c93afe6678ce70ae633c2754c6f30e49384e31b8608993f34145ed82711a2932162af852e902f18dc40b4c1180fe01ec272481789aa182a3cac6351ccd1d9e03c807b193e313c3c340218e6e1ae470e40138042004c79d87668f030c14011c6bf0e8217ea009c023102e004c79c8ea90f29004e009859f0f01004e1af8079002601f4011821b0541205e40b83ad178f0d7c76b481786be1fd603c807d053e0a642ce8f308f531bfc35e479b85de0c123cac35f0edb01e403d819280430cd43cd80210eda205a3b8c07900f6045c0c9476d8f5217943fa81fd0ec30bbc709439d8d76386a010c021073a3cec1d183ab0ed90e7601083350f363cec1ce87951e7a01f43b887610bca0b542fe8c850e7a13f475f4795978e09343ca4bc78f02165c31a8612977f1ae470d439d873a0ea43b6c26d0026008c10a80b9046a01e403e87710ec21db40fe8bbf18220cec5e38271195d3cfe28385289e7b09b47954cab8e7217f264fc1d3022e0632608ccab18220c3464f479b9e761e6a627c07f00f63a42626c07900f606425dfc07900fa01ec5df8c4d04e2313a79dc36100f201ec0e981909e730d8403c807d00f60a641d581909e6f16746da4021816e00840964f358c6a18b22a1c5430bb93cce14f80b9015a0ba2798c0130046086a797c5e5062617ec323c6470e813cb624b84569e5702e405682e49e530b0c0f682369e470af47914f2783e607d42ee4f258bba07d41aa4f2383ca08da790c0f3092918e602b81dd0c713c7e27a84ff17653c7606b80d9196d3c6e0d980c89e3303bc78bc1b501913c5624083f89e270aec172428185760a04788c1e704c53c3e0d982bf074a0e42786cbdb006e2fe2785c52b1e1336142fe4f079df6032403d83549e0b3ad42bb4f038b823c06322873c9d433a841f443178b26165c222430f861e172418b465f84e2020c32f8e2c9dff1a1c32e80849dfb00fc0864efb80fa0b140644ef98b2e163277bc10502f5380602a8e009deb1464779c5f70bb93bc60db8eef820204b2701c19b1c06049a776c1b906960b141c842eb86963732171c2eb01660b8a775c6bb0db13ba61b982f7069d3b9e04b81949dcb14142944ee38c6e184a770c0ff02e93b7e07384949daf16743094ebf8c8a171245bc0e7013922ce03880751d8d229e04b889982de064a447c4a10965220e36486bb1c39203612d8dba8f7f14442c5478f887a13823adc16f09c5185e3df88990942185c36487390d7618cc45b84b3095a0424262880d1dae0c1230bc88f0e6e1ae43ad88a70c2e176c17684b302120c14406475b8f7e223c39b878f0e323afc44c861b1d7222cc3df860d0eb601bc441843d0942139c2c5816d0a3a147c0168edd823612ca30bc7bf0f1e226475f86170eb601bc25084b30bba046c0898edb8a2a144c016488f8f7e18cc45b888f1db3178c26485fa9d7f3afc44c4ed78b9217ea76ac4a109c13afe03980750f1e1284271816f1d7d3b4e0b78ed18942138a767c5d309c13b3603b80750af13b2e71183989d93045c2574ec785ae09ea75bc59f10930d6c30947e784b616323dfceb700e601c403a878f0c260d8c1ae880d0fce212417883410f7e1b2a762c14d031d1efe359827d03fa1efa761c3590c253b0612d834e9d7f21244068ebd85e20d0275dc1e704c93ae603b80751d613ade03b807100ea220c2cf85970b361f9c45988a70a0e15ec38e86b504fa08043df4eb58e721c6a759c62506a13ac6283857a9d5f01e407180c89d5b005410a4eab8c22114a347c1c90d1e020a754c04d04353a9e01b8055019e020c38b82070cad3a9628b858a9d2f034474b4ea3806a100c1f58ea19c92019a085c03d02152f965f2853b17c13a7e2cf84589d3b136c6c04e9b834e0c340904e9981fe06bc0be81749d2f00ec0414e718b2a39c274ac17502f2041c2704e93808e108c0364e658a3e3992748c4a109cd3a3e29085dc87970f2c1e485dc9d1b0afc1d08e869d1707746fb8697044d3a267318276821707f40854e8781e60ba2742c05d037a0322741c3a90c253a06017840d00ce38be71780849cff165c2c84e7d9bba0e5a73dc5110a5d39e60e0839086ef0ddc0644e4d857e07047264da58382369273bc3bf07d103f607e812c9cd306f402e8e688d1f19643474e7588fe0fea6d2c2cd1b4939ce23f83f89ce314442c84e6f88fe0fca341c68302c5094601780cd04a10cf6178833c9cdb00bc0324e6b88e60fca72cc3030d721b5c1cb4e4f9b56086a14bc47309210a5614b82950c2504a625e81289c631cc43334e19838213c26d8cdb10721003e339800e9c17007410a421d9b560872704ce0f1bfb00c43374db1859a18a26cdc3bf07d51d2623983fa853b166414d4299853a184414c47478b2e184a3a2c1c90e621a423a1c4610cc51cee2cc829e84a3020c32f82508e67196c398c67102190cae3198d9a86470c8c2ea832a8d9f193c367422980ae08a2396c5e51c311ca60cd8dfc849f01d4127471f80e238c238bc19b1cb11c560308e4e8e27066c704469d8336) (ReplayFast.packedGroup 6 0x10145da4759898e1d641d68f688eb3184c0a287591ed12ec62048ea28eb30ff47ac805b0742358c3ac8b69080a0cd46948f5e96d3016c5b484f717611d66236805f00ba01442038409192e33ec6208d5101aa12f43ac8cba9ac70ff47ac80611e3e358c19a8d289e3f13a4030805b16ca3c7c5d54f5f88122ed25ddc05b17753a8e2038d6c9d1b1ea42954e8b847e3a2a5cdc06100b62e5c5cd8405173108a611e82289cb338443cd4e03817e02bc1724dc78b32111a6b5c16f05ee0d42649c5f51ec5008e0118e1c992332442038c929ad3168c2df4d678e6e1ae43cd4d4d861a3532623c06100be33dc6238cf49ac735942088d689abf0ff47ac4bfd8bf6173c39a4b4b969610145a444c787fa0304057805b09122ff426384971691356e11187c2898f0474263848917fa0ff406080af00b6356c24b8b989ab705345fe8d4f80b6030405783fd0912125c5d84d458a1e14c269acf6f16fd34ae2b7856d0a1e14d2694c0bf015e15bc2ce82e497fb2ff4694814d19f1194e15a86529a5334a4204840309120ff406080af092e356a694c11d098e12241fe80c1015e018424b8d609a431ae41844bfd89120ff406080af00c22ff424b8c0097fb12241fe84031eb22ff267cc48907fa01847ac8cf899fb125c67ccd3919b7100c69a4ccb887a162a65dc30d056a380a263c4cd098e224265bc59f012e116a652c3c50861311639b8c3d8d720c0a61bc2051c3500860108600983f0c346ff4c098e6602125dcc68b172d2d162f68dc6914b0d747b6411d89aa047242fc03500ce0f6431f864c8e1b01843868407081a2fea386c06100b62d1c1ff8b448d17101c2068d328c0f3b5c10d442b8bda181a08ecc4508560474030805f00b6004400e8bb919fe359c203868b047e35146658d710666302410d468b890a018402d868a88570474242806100b610ac3d884c70d1710943d7442b88560cae19a832a885710ac2f883330c66182a215c11d090a018402d8011003a1a2c386842b0ac6158410d8c37114a217c10280af017e0ba4030805d1966304c25d8f7296df0bbc72c470d8d16047405f80af00c2016c008801d0e1a086c60f840508222dbc11e82e91711307e38688530ff6207443884ff05de081418186b90dae303e16c839a8e1b018402d8c090e1a207411188750bde3d6a604c4891879215e1df8ea28d17047424285f9017e02bc030805f00ba016c008801d181210ac2b1821b05d2307c3458b4f16ea12ec42b468b983e1184623805f00ba03646528c0f0976133c3458004994b017c02e82430066306c03384bb0ca21a2c2674c1f80c2017c02d8b7b194a090c66a4c09823a311c06080bd00c2017c27f8c0919ca33e465b8c809813030405e805f00ba21a425d8c1d183e302465bc4f1028a378a623c06100be016c202841116f5047626a811d188b030405e8c439bce13c25b8c4c70f6108965b88c430aba0892621c4c71ee52dc661e82258022007410d80bf015e018402e82e916e208fc1208cb3182632dc25d82251ee530f62ae85631ebd2dc605780bf05d2016c008801d043630f45b58b71044a217e621822305b2217a621c2d9103130f602d823d1716089461b8205114b209c11188a4986f1fb4111880a984f3b9460bc7a906052eb61df83d696b30efc5c6479d86ca0cb2198c0c1015e158c24b4225818202bc2b08496823b3ddc19a84d500c21e746b3805f19fe01746228d6b06622d647bb80bf00a20ccc5d6874d0f46047c08e8c170bda18cc3038f690ac234ac3de8d5f0552035c11283e707ca00d46fc4c1789aa0cc47ba8b58975b09047438d2a8f3b13541988b5900ba1e7462187ab1eea01745ac8c4700ba018461e840900be307c05f8011003a158c743821b186e309c60b8035077e035c6fb8b8d8c9a18fc1eb47ab866a3dda3cecf77066a017c0308331097633e46b184d516b23ddc05f80bd06662e343d1830d1a9e0e442f686330c523da469087ab018202fc05784c70f5e37b424a85bb05ae165c424879c971b017c0308cf9017e09047438d2096b3018402e805b17722d6425d8bac86633ddc02f85ed0c6618b41988cfd1d1a336c3d8833510af0b6442b43318f623ddc1988335017e02bc120823f05d217b426a86330c0e004400e8d2919763d642b1821a866317b426a86330c0e18b47bb805b17663d647468561171a1ec444682d90446215c19888209eef13541954f7580ba018406080af092e35ac6218d63081212ec4344f73911a208411187b09ee30e4c7b44f6f847a2e3a773c3631dcd3db60b7818e9ed71ae41824f5d8c723d743314f69817e02bc1744f6786f20d641db4f6589e218b27b1c05f00ba0e1c17b832c9ec3090411f8cac9ebf207411188749ebb0db41884f5b80c2017c28785589eb3030405784969cb7017c02e837d0645001632886ef080e0fa4002806684530aa41144ddf8342068c6ef465d86b60d420d2c0d3034a021472d865c9eaf0efc20083e88d5710c41eb86898dca1bda343c48107e9197e2d785170aa9197607b816284e317d4315424f89b605ea0b2c1ef0469002619d8271049e059400080090cbd093e34486870d561974127800301052e061ae861296bb01d40398b8106962d727aac1ab05720dc232fc2a70cbd3d4e1e785dc8207040c0964f5181c201b27a7cecb0c013d360c8819501fe))) (q (ReplayFast.packedGroup 6 0x1e8403880750d5a09e45a282010aba20223f7c579102601dc79e8eb90c2e20242ae859d168a1ab43e345798f421834039807700ea2ecc5db85790b4630243f785e50bfa1cdc35786c71762203c2d2857b0c2e172c2f9862b06ca0de41a187f2976301c403a8c048af301dc0388075176217042bc87c70e46203c357859517f530263068be8980b16642ca87c717f720241008278976f1c6c39c8bfb0bfa17943f74bb3976e203c5d9871b0e7217f42f18802976701dc03880751d7215ec40485c70b3a17f460287c68d5b01dc03880751766204c13d86b10d5a1ce437e85fd0b8e15ea602c7370d5e09ea600c3790c552fee30687190e4617042d18be986fa09c25d9c60d00ee01c403a83350ff209ec5d986ad0d661bf436d8f3d072e185c1b285ef0c552ede3d0807700ea16642ca82e30f8e202410b82011952160c65a4bb380ee01c403a85a317621f1c13d86ad0dfa15e4407857f0afa0b8c6804bb18b3a1664404880f1d721c6439185c0974b08047724ba3857a08ea5bec027002a086a5bcceb50bf52da628885950a6102a605483ec862f0c5c2c64b5d8b8a3c043004b5788fa0b1c2c485ba8ae734fc6a585731a091cc6203873096a703ac1744b499d521702127c107049d2d060dd8ee0967f146c01648df878210c2431c1ed1b951d7608384df02f51d560dc831d1ddd1d462cb851d0876162a3a7c74f0ea2234c10288de8ea307f410088f28e9f22f4466820b117d1c3612d829a8d1f074c1b0863507691a362e885d703de0af411b43ad8bc214147a485fc844b08941d68d5f00ba1c342018407186908a60ee822887c3190c30043a989ba05da143c345050d08966af83ad10c6016c3478b49044a2fa41d4868d09122d04154815316ae036c0cd80f507c23a6c33d869103910f865a9860502a62d5c0cd80f500a21d5419781c907c2016c5d180730eba2d743a8874f0e5a1d4a3aac19b01ea01443aa83e103911a3602d88630d1e0eb45a4822517d2054c5ab8395167e11bc230846d176e1a345d14b3f80b6218c34783ad169208945f483a90912054c5ab8b410552036c0cd805b00a22e9401f8b3f05b21d3259fc0f51c611a363138bb287c31a44346867b0cc60f84091468f90c608945f48153075a0ea41fe805b1abe2d5c5a9819b0c0a34a47018f691a5609b41c9828f167e00dc067868e9683017c02d8b4116f1218e6af83ad080e100c1d4822517d2054c02f886316d233ca5b8c4031ab92da620184071aba066c06a83fd0806101c07a80510c0a2da468e8e0f04820aa4325864f0e9a199c10383e10e25218e201806119211c1e40083e3101508961d48225075a00c407a8b71075a2df41fe822508120ea420380f517d2042402f805d00b604740ac81c30a021c1c36e8d5f176233ec5fd886316d2349c707864b040e3a6c1cc4bfb80be33ec1d58d2704821f0a5bec3a9044a0eb42038031081203d4084805d00b618040ac873f03861c0c2808b718cee19ba112c3ad00be016c6a784050976357c5d88b7d099a0eb42028be911220cd4199822516e12fa667c805b1abe12245cc4bc580ba056a337c1a9097a048a1d6c3ad00c20ff47ac84891a71131e7118600875b0eb426380611abe054c337474585ae0e6a398cd59081a3592337c66f0822103c6aa466f9aae10346b04653834e194a0c4c1890c250eb626383a900c21d146468bfb191219bc7018293075919be030805d181603d402f8c8100622f1406687310cb6020c1368be918f619bc6fb473180c2017460580f500621cc25fdc3a90e8a131c030805d181603d402f8e0919011d166af874517f52ffe16b820e97f7131c1d4806100be01742448cf51872347c5fd8e0e97eb03d4086474597ea0ff41d484c7180210445ff80f51ee21d125ffc06100ba30ec5ff8c3e8e8b0354018819b0e8930066af84c70752018402f805d1a7233d461c80f51ed20e4c1d08d4d1c4d2ffe3028b6897f703d46fe4bf5875204245f9c05d00b6055a5f4c0111c152eae01b80cf0109069601f81a4975300dc0678c08898f0ff406080af092e131a5b3c52f16c7175c25944c780b601842448ba887530ff406080af092e0ea4030805b098e2e5c5ca83ff1731131e1d484c696af018402d8b6316ce0ffc5b24b5380c2016c5d78ba707fe2ed2263cbe9098d2d061ff8b7c967f2d041ff8b3e96932e1c1ff8b8a8e1b017402d8b5307fe2d5a263c05b0e1a2d221d4cd5f1756103426383a900c234e40a68c0097d305341d44bbb84e6020a5d5c061098e34cc1d4814d17f52e6e287852e96971cf430044c7880e0ff406080af00c233f426383fd0752100c5cd805f029a2fcc5ff860516d22d2c5fa4b9b80ba30bc0a68be896d334a41d6cf69075a3a0a5a3c24d1af51d661ae81768753131c1d48d5f17361d645a38bab028a2da25d5cbab00b610140a28bba9757018402d8ba909e62eaa5a3cb9b00c201746028c471882104461c8d1f09722d1a620c0611ac2051427b8c94980b017c02e8409080e33ec6208b4b1a4d300e2fe8de906092d2e25e8b4784821ec21d4c3a91abe1d660308759168e300c2088c00968f10242038c048eb3018402d8b4b168d0ea63ac8d5f07522e6a5ddc4f516cd0ea61d48f688eb30ff406080af0eb2125c5cdc06117362eec20484071a812eee69d84111a712ec602d8bb11776) (q (ReplayFast.packedGroup 6 0x35c27e4cbff069d3ede26a842a9edb122451c4f2f899228ea528ca5f09922942745c11309651126224861588f63db2154cfd70c2a0aa45234e318a1a16942bb4a1b8bca178c50d46159f36166c7e7835d0bae176c7e886149ba70d441a9807d17fd32ee03d807d06a5325e2418da097ff0bf417f802c8c3f0ad474542a99fae3ebc154861f1fb119d61a9835100fa17546e942a98c3e19d47e7835d19760d940e0837909e2117456e887d022e12d42628bff1f922c6c54385e50bfe3cbc64b87370e6a1d0402a80f5038e071435c86c10dba3c7c1888397007a0aa4718461f8cea0d747db861f19763e6a33ac6751f353f667e78fd89d073a0c7e54fd98966042425684c517fe3f2618286bf0e822c6c2ff8a8697ff0bbc5434695891235f233acfc90ba63f2c7e781171f5e12d42628b1b150e2b742f285fb0e6a1b0439b86b905de175c2e985230f023c7c0fc803d0a6a183431683651e5e190c18880f5047a077408686750d2a2ffa7e4c5db0bae3f3c1ae859b0c2b14d430a8dc29b7f36fc22c4e9388e2113230ac59b09463f1430a844d1b92116407384968c2b045c25a8ef11f6e18cc2eb859b0a5e14d42e98fcb016a18547498fc908b13f3e1ae82f7070e17d47d6834f02ce3f641328fcf1e4d3f661c382f7069e031c16384f11a9d3f5e2508f9a9ba718d41bc8dd306a63f56163862a9fa70bdc1c385f51f220cb265dc5db0ba60d3c1a881bb09e2031c2418cbb0c1a18aa7e8c5db0bae0d742cd8fb70a6a187c6e1834f037632ec06384f09f9f176c2e9835d070e0d3c431832d0d5a05047cf4fcd869e30ec2ee4fcb8c6a0de431646158b36045c25985d70a5e14d425184b51f6e18d430a844d1de202d42388e9308b63f260bf8e0a9f8f13242668af29f8b045c7e1c4d309693f060ea83b69ee7045c7b945cd893617346ac4f7986e63de27dfc1fd06053ef62ac85571f7712041f94fb98b363d027dbc59b17013ed608487809ab335642594fb39b5608527d8c35d0d621b641cb839b06ca070c1a781950496020413d4faf89aa3e7a30ac2f71a9e389c23e8615079a11327d6c2f7070e0d427d5c24b1f530bdc1c3834e9f4f07f478f4f6d88fa3d463198f5096af0d645ab86351ed930f66c387370b9630f27d2c5c9182d3e8e08484c519f333e43004fa186ca190a7cfc11709693e763d48ee49f37045c2594f998bee3e5e28d85dc9f2b082c10289609f27012407280989f23218c1a74f878bae174c7c34f8f830612ca7c6c35506a20b141324f8b841625627c4c4cd15fd3e1e118855a9ed717ec259873702123daa7c2c5d9069d3e0e35d830797660c1a7c0cd850bf53dfe084879a8453134c25740db81b608a27bec4a1009a12ca7bdc6bb1e3d32ee65d82649ef30cbc35646438c8617f2784cf091e8d3d4e1678f529eeb0b4c5b74951841608144a84f7383a6065265dc51519752ff61778bfc9ee3092c1504f6f81c602627b6c379176105c60b8838b09c6174c3164f698dce1cd27b1c5050bc2361a510c5e1144137961b28de49ebf1ea41844f598416382670485fe988b082c1778c450bf53d4e0e1839a9ea317b43144f498bc217f278fc2ef060530261ae8c089ddf0f347a94ebd86b23b8a75ac5d309c53a761778e9c9d470b3c14d4e9d83f20c0a74dc2051dc93a0e2ea8be89d0311c42234e27870e17d43164e2385ee3bd25d8cbb10c59383e6dd834f037205da705c33702ad38261778c449c0711c425684a3094211326fec471092d37de2f7855a9bd302d42264dd79c3a0c141778a70964b13245924dd18b9615ea6e5cde90c0136fe226847108b5185623e86151ea611326c4c0290899359e1b38c969ac718cc6404d61844a21da429c22510a5357e69585369a67030c0628d329abb058475e4d5982120c12246c48d0191355e71a85fa8dfb1bf43904d55839603226a7c3871a9d354631a86289a9f17d43184d4d8be6143c2ad4d4188fa0b1c6994d3b8be6156a699c26b005611325bcc5e116f23cf2080c1b7020205da694c0f1092d349e622860096af0de45ab4d1f8e6e180268ec55d173533f638c87230b7d33ee2838578898f131c1cd4cf99a421cda67aceeb073533ce00c821a96af18d45ab41f19d7a07c470d453d87c614f265dc1e70a6932d62ad85570ac20fca654cd670bfd325e76585fe992b084c29a4c91844a1fea646c2bb05d11de61128778991307b4161826a96af18bc31685f316ad32062f6862c983f015460f4009855600225ddc0db1775001606c80048e631214398470d8b321c3263dc0d30109020e01b8082914f0d744534c4781a63a0238fc02f0e3d237e22f88de875306ec1d44817866a205a38bc0550e2d2fa61ac8dbe8f7f18d45f4468d8b2a1efa127c1bb049d15162a2868c850f0b14143442b8c6610aa620c0431ea130fe0dd8e9c9877161c6e84c398c66375a61ac2c31b1130be4478448981705bc2724c0982de301627185db06a92fee03980751d792ede24182c701912ece08484b2976317541a7480f841609f23ffc7ff0fc616543f447ff8b3a166445547ef82120c2238ec55d0c12155c164831b0a66079411a46ad85ee0c922bcc2050a5109e63d0827905aa15e213cc279101e165c3ff42798fde1c7435a86ad04f2185a356c7ef0e321c8c2d285c084f309e42bcc7c70b3e1ffa13cc5791026) (ReplayFast.packedGroup 6 0x19a002c005080e19f4389800b00023a8267accf51c39419616f82dd0191418e1bc83b705be19d2640c5ed0c520b3464050618be616e43154f019e0217f282fcecb0bf9417621a84e09e330b0478c505b87020dfc06450598b1a30d42ad505780f201fc22c505581c20272068c5130a5d00260688008a0a717642e883268d0b1a1432650518bee1562827c4a1094a05ea826c16d021e064a0d9c2fb02f506360d9818c8f3b1e74321504b849a09da775c1fd1dd541261378396a08f128c2595033849640ca822c07b00fa0d52821c60f032941060e08350a07f1434126857a980b05b4602503d85760b042c64c7b807631ea81dc1b902f53ab60138eaca07303d40915037879a111281ac5d70a6940ce2d1858ca0630b2411b4eeb9ae23bac70d502f8872114a815c4a902da40ac816cfdb09cd40ae27084e3088e05b46d6416982d2138a7bcc22516da1eba7b0c5f7200617725b6cf7916da3d84651427585a609d2814c1fd048940960fe8e1aa0070be48124f79a0063de2812c2fb0059124623a8490a04308943d7501b859608da801c243047a2dda7f8c24119dd3f566bf802d022612ba7e9c1950326072c0bd4fb1812e115a7d2c5db06493de66688f6117053dd62ae85ef0ab13c962578153032935560e88d549e4306440a381929d1b0ccc1924e3581160642602c4a909c52d4e1b38b6e853f0d8c288859904b6163414f816f180a189c1a9429f8b322d4c14f83630c2618cc58d4b5386ee14442cc825b0b2201fc2c68363012e325479d843b05420b0410882e9015e03bc016816b03210a7e2cc851104b616442c6847d088a0ddc2fc852f003e365c2d183631c6a02cc045829f059e3c845a985ad0ada10942628f030c01394e31185dc9c6b14442cc825b0b1a164423e807f06c616d4064838b1c690dde2cc8db486eb0dd41bb4e3582ce0d4a622c5e310d12ce67468302964b092c5924b2d82de139a594c4a309592c96217857a95fb284c1058a669527141c2ba4a638bc6190a29ec5a50a7922c61ae838b02ce0d422f5c3891faa0d3a154c5eb1f5e0aa44588b391526298c5964a9389922ca2531c2a91f5e17ac4588b3914c62a4c81548b1988a22c42ea8b24916331142f5902b055222c47bc8a94916322c42f582a9188a40ac2f28b21099217ec39b87190bd60aa41ae837915fa0d3c2f9824b1c622caa622c2a91fae22c42f58ae5140e2c844d584c91c6922c62f58faf05522cbc15485eb1f5e22b4458902b0baa400c58e4b4b8bca17f259fc4c51d912a4e17b82ed0bb612cc08487810bc617945494b25a0422bf631a835d06f219d47e58ff10c5517ae2f585db1f3529467d285289403146459f46ad969614a22f5d02b0bd61ab426484cd1f8a2bf2356cfaf0bd61ab48158a011ef240a45288a0b188a2a62528c5071ca640944ac4a0194a229744e2835d0c6a0de47bc834f143a092c2ff87370e121c647c685a30c5617cc80d8a5a8d5b28041ae83871fa617d408b86ad028212d2500cf250bd640ac8148b2514162754500850705de13245fe878109362eca592d02904162c942838d86964b40a454c8b2518893c962f58faf205627145288a31143a17fc769c73d0e82191436e8e8985ae35f427e839a964f1aec5d983088bd717ac7d7902b141a0d74593820b17d218d41bc8f79069e2a6c17781d31d1117ae08b85ea964f3ebc8158a5e8bd717ac7d78b2702de297c5068b3515d626c428382d31f621bcc2bc4b2786ba3eb22f5cfaf1da605bc52f8a0d166a2bac4d88a9b164e3c9428382d30bd63ec2769cfaf06ba0d44769836514be283457589b115363c947ba502b82de3b4a792cf7b14bd3b4e1ae835109423b4c3128f24a053178c2f28a8c9d13092c1a583b7059e3a2418150278d5e1b5a5a5c6ff169536166c2860097fb17945fe50258416408e2fd8d859b0a3cfa808c47509e1400e0b784a12006139c76e9010a0430d740b78674a00b128480b4f9182ce4012356c2f71f221ab25a4c2d916923cfa80fc70f0e121b7439183971fdb3fb42e050058c66320480284f09f17024c0ca45eb85de17ac24d8f829ef708147c5470b84163dea2f5c2ef0bd61c2a80ec161031d406e5d2896ca0330b642e05017822e13542574f8d8a0e15da3d4c2050f513c967928f8ca02b07f44d950138666182a808c43917fd1ea678f87a91e7d403e1058c17982e3cfa806c3030b9614a2723ce470b89402e75485c4a013143450750078a1a17a42d282230a7d40163198c3909063202801c35d1f1a0d542508f26a00311ec2784fff88fa3bbc226448d89161232748c16f1d213ff610282ef184d3fee4f382011319059616581649ff3135c2b1842a9fef12245ae4e3585ae3fcc30084fd1c693fd632286da8e3b143c38e4ff385b22d727f8c1671fdf120c2784fed8b460d9461c4feb85b2278a780cf010b893fa616b82d513193f9e16a85c09fcb0b545ae4fe39be61baa7f0c4e902393f7e16c89589fbb0b5c2e04ec582a63b12390c6e70e4119d61bc86749fb711ec2234e2d83fa26c2354c1df0c7a1aa47164fd98a1e14ca071c18f0326038c04e4f799dd2218c2fa8f789a3f133468f4ef38a1e3bca782cf050bf93f462cd8019012636fa7e7c2d504ed3cb617785e5062135c61698396817701e403f80ad01763cb26b6c5f5066d326e6b68c9b09ee)))) (q (q (ReplayFast.packedGroup 6 0x3d447268c3887530f04219868907b1010e0219054820b166412d8353069e176408283a90b2114de2cd85369063174c7d2482d8b76120c316482b858e09aa413c5e9044641ca40fc47307f120666628d15047a33ba40ac63520b618b2402ce6b003201b23fbc9b512ea082c4b047f183fa080453247ed8522085a190c23b046e0c840f747df81f6048a3e6c36103211f2679382628f6b06e41a58e948f2f3c9c6e647918bf215ba331c2b50cc51df601780668ee717942f18a7a8ec70bd419f4757837605d2161c07500e62f0211ac6e30cc107b60f682c304691d2e23c83c707f515162a28f230a691cfe1e78532835b16540d6470380aa015c18a46d1887a139a342c2cb047519ae33585c714a119ae61e85fc879f175c27184e7079e3f6a31cc5971dc50dee0e7837b0761140622184e089d7082470d44c199fa15d225fc44f1dbd127e29d8d3c893b06bc03d80f11c090f9e0d7817487cb00c407b80d502c61a14033430f835212e481c422988da3d5a113c467078a0fa20fac26704c607d42c541c5877e10041eb41ad8a2216320abc32f1cb5007e00f86d68253178c01140df840a309a055c109111d021e2ce8f408037145c3f340018bda006c00084c500ba016c0438d9f1ada0572043c0010ba62cfa001c5d50ba605bc3ad835d1d6500060008003023a41f2001c001000617b444840038bda00042fa801b0be622d42e983371062227c27480bf017a018402f805d000630c4672830d035a0e443ad87968007017c02e84bd1ab63072000c01b00021fdc2ef885b0bea20641878852800300040e285f50bbe17ec3a086dd0e6e1ae42fc801b104a0bbc78f878103f2042419b805f00ba016c0ab81c307360b3c5b687b4800307142ef801b0002000c177878102120c2c0e185f900ba016c70540038ba6177c11280030bea1df2000c5d301be13a427181c50bbe17ec39b86c70e96006c00040038bea2072000c5df0bf61d0436e839b05b2000427587b0800317ec3a086dd07360b6c16c874507320aac0d587370d72089402880ab0cca1b4432c8087000238743c082ef06e1000602881ab0cc6192c3358641015619f4339805f00ba016c0948001000600f40188f1f1bfe089c5a741298356018402f805d00b601a41148b4d16ca2d7c18680f5025108a605e80af00ba016c0ec817f17ea2cf20e2c0df09d2174c2fa87ed0bfe1cdc3638805038a0d9c3f8875b0ed107163b4875b0fe2138c17a8f4a835b018402e8c2d097a34ba06fc5f50be6177c2fd873f0ee61d8c39a86fb0d821cdc35c82250452324440e88750eae0bbc78f878107ce06b41f287410dba1cfc38181c70a02037c1cd41ad838a047c1b78ddf03590f9e07a849f09810f9601e822500c2017c02d8051021a19b4339865100ce0f9425f8b7b093a18e21f2c3e707ca3d72114c5d30f2208a43b447918bbe174c00d877d80ba016c2698ec91b3e1dbc0ac82ef1f691dce00d85df0ba6017402d87f71032214c17784d31d92367c6f587808ec717d42ef85fb0e6e1ae42e98801210620821a8c16f06ba0d42383c22510d10c3e26982ef1f6a378a00fc6c70ff5006e187907f018202f431a8cff0e0e13c400f801b20f217545f485df0be617ec39b87190ba61df4273842f087a36d43b9878d0f2240fc3b1401b8e0e189483f830f0be617d467f80bd018213c400f877d0c22177c2ea85d3017e02f400d801d0b2e167c132834f02ea139c21787c905de3daa3e4c82b16f220b200fc5df0be617d42fd87370e1218d41b08613003e20ac3e687c9103e166c413820b1dc91f362cf881e803f0d8431a86130bbe17cc2fd87370d7217542e9801f165a1f7c3e6859f10711f363e68f591086166c41c47df8d72174c5d98e1c8ea7174c259401f86c20304057801f002210bc26e8be90ea63874084819308a2371c04e47539096211a383c5df20fe0c3c2f985f519fe17ec39b86c70c6a174c3a987df09c2138c83c842f02c21c1c31783650ff6211c40a884b96f2212c2cc85950f9a3d6442147df8fbe0d843c147df8bea18d4309882510f60bbc2cb859b0b3e226c449900f0fbd1d4e11285d3017a006c741875302ee21b4114c11704511d4e2e98b5709c11d2e3a58bfb0eb61d4a841c22510d2134c840cf7f096133fe2e984c509591fee178833e8e0f030405f857d0b750c3e400870720fe13a431a84c90bbe17ec39e87350e021b043fd90830bea1fb42f9880b0bbe0c5418785cb06ca18bc2d1853e8ff7177c2f9880b0bea1fb427484bd210213242fd87350d821cf438087fb06ca0de43f88cf785ea0c423fdc6350c5e168c2a04707a0fe2004264806100be420c3838cf709a63242383c5f30e0e1fec400907f0992420c06080bd00be134c6218cfea10717d43f685f310164206111879ea0ff17b483ec22510ee174c83dc4d3095941e605e801b1d86184c1b08174a0ef134c6f350758d720bc42e685ce972f2ddc29d8b96800b12f4002507385ea0d9c188507180c2017c02e90518bee41442ec832c9d830d6c7604f758a1e018402f8f74a0df16745b18534a0db1f9c12d8f848fcf16643f34bbb806e2eea835c0971d3d41a62cf8c949a8316246a050678b3614d2386c35b0e193d0e2cb8f428107033c0414c818c6632026ffc0551bfd377e0cc8dde8e3b17bc38e4ea1833640e2389c40d006a) (q (ReplayFast.packedGroup 6 0xb2411d47d794ae293452e8a690bc613242fd88f70e821b744b98a37168a121427e8cb70fad2d1652e8a69099225cc5a28a36a00b0b3c24285c494bb23dc8028a5c9487290c1544fed89aa404a521c59f1701272e0b08ed092e725cc3d58a6889b7176c2e98fcb09b62fa24b9cfed14ae178c2648635149a23dc2fd83610e7a184c322859f139625cc24484d3148525ce2e282d512e53fb67f68a5ca0c718d41ac9062a1c71cdc3638762916b18d445a501d856e08b27f6c8f709423b227edc16109cd3dfe2688de69ebb046425841f7846207da081c4511fb503f608180fd095d3c0e78185fc9d7b042480e4e958a1e419a5a2cff312e51f5e3a289ca843b12847be821c8fa73d243a1c73720ea1cd237fc59b08721162353c43d0c1a16442c785d70c36138231cc4ef09ca13840dc85d30c61170e27284e11d2a174c2eb8fcb1a9e18c477685928ac313b42d98d508a8316b475285930b3230d218ac5170a3609aa123c0750d4d080e08489bf21c227441018fb70f56278c70e86bd0d6e19143608953137e209c4fb8561040a091a101c9d912a6080c7ae8b4484073dfc35e86450dfe26fc87089d1040615841028f3f13f2091c4f1835906290db613081f6862b18e44f74247937e0b647f68b6e84073dfc35c86d70d6e1b0435e86450e021a8c4df90e113a20bbc3e987d713ee15a411185e9200e0c5418889f9034e0d942ca8ebd13c60b641b6839b1ae6091c61c820301aa168c03385410b861d0c3254f7f937e43847bf89d09ebf3d7c77250e186663dda84bc32706520b2484b50df85b2345245ac8b50c5915862ae856113e943762cb8b80a1b70de445a8fcaa12b165484a4b578c6a0d645ab50d985ea1cba86bc6450d7908d601d83d7046a0212806c20b0e121ae480650d5a14e175c36850d3840a255a59cc2f116714346250843d214b2d0425942898a22429c2cd90951e86079c02582892149433e2a58684916b18d41da83b3116a18aa866c3cb07e5432e1648e78a19317cc3164db19b6218b21f4c6eb0c9a0fa40518066a18f013402581929c1f0d6c12d8e21053e383a862c0ff02ed06be07f81af02ed026e024809a9997165c6654eff8a3e429a0b1c03b019e3bfc0b150c38696093a10cc027002a0862860cedb0a6542fe2cc825b06b60a8285eca5912da27145d28a5a9c5717f416c8e2aa1770d8c0c7433b9a62341419d8c6a8eb31d641a750b98bc617845914f1780fe11ec78b50b78c1a18441d950b586b20ed2859c1bb200106ce17b81b2a163174c2ed8326a037406c2c650af8b4a16fa856c59d0a6942ae2d181ac8e7f2da439f50a98b32096c2c850a7887a39fa852c0990166039c24c8264a147114c22c90a181ce026284fc09308b13ec62cf8fb0a13b17642e883249e370b3478d4e8186c20eda0c6c1b9031922de22788b700323a02789c0e505063c4a84dc4372133165c7524069845600cc034509783de08da6cdc46107fe366a84ac5110a69424e23b84969c2f03cc70b4da79b4e18c2848c65d10c60d5a2c3c6230b0e1772847c4151cd5423616080c905d2120c79a508b88ca0ae43334e178582385a844c0d500cd421e06280b1092d4216793826a87db1a0437883eca1070f24259507f882636a25b2c4d9062e2d9234bc2cb090216ea034c69700d1237e32586df11bd41f61e38d94a0f311ec5b2505f847a09bc388454791061fea2a1c5470a8541561b1808b0329411608b8ee0a0170d6c8054693833612ec09346738ce61a4a820c48107f540fe00583e888c73314677823f173d00166748c7f19da30746728b7708c60012805cdbb03720d3a7dac96512a2263a5d3c40707fe2e9a6eac07f00fa01ec1ab85db09cd17fe2ff8dd51af53e9603c807b0f993e0603c807d0e753dae1ac90448aab17542ec85549ebb05342154f578b36415a7a5c07d00f60bdc6dd4f21817202dc3b383909e3301f403d8f048d3701f403d869a9e0b0d641a94b4d8be6145c5a64ee385d20a6276fc02b00520c025b1cb6320cd3ace2f98f969d4700a42538e9f89ce1d5c2704e83811e0d6c2cf82a301e6116a72dcf811e8d39361ad8e4d04ae3f22726c02d02e6374a724c4391d3d3886288802904b60bfc3f38e711b7611f40b984449c1701f403f8e70992b167464a4e0584b60d6c3868dff8542039404d4deb8a2a08448334ddf8b3a025c65b906b1c06377c6df8117208d377e04b835b1b9705bc7904dc788fa13826cfc0f50249078e0ee81e3060508ae0ee823f04551d862f287609adb172c1814d5b9c92089a69ac6e90dc134be0d390388e2703643894cff8bca417a0e2c03f038933f62fb832c99ef0bc461ec24d068130c62cc85170b1930b66778c33061a34c2605c50d0b4a3c125bfce2120511b9e17785e904463efc29f86e70d6d2dee28b85ad0b192de61b38d7b072e092c7514b6d84023cfa5b2c3cd09b211325afc1091c3a13146e54b5786f20eca5a0c4e7168213825aac20b0cd52d3e12b8dba969b16b42aa4b3d840a19aa532c59b0a5d29462d687be92eb18cc6f645318b3a14c238ec6330e3a30e245ac4831e31227e2d68f509137402c2954893887a302a448c1bb208121ee2f985ad0aad212e1118cf68483090469a8b728483212c120823f1979212e653824319b9211e029805500b22d52421c23d16fd20e630881908d13) (ReplayFast.packedGroup 6 0x2fc298815b015e0ccc40882f11926213a298c1d902b602bc19980bf10220c14188c1091f8502fe1868051015e214c02f805d0622202c16c80bf0a621cdc3a086dd072e0d9419685d90d720c0c7df81f9215a1f92298c5fd0bc6223222fc5e10f110c46429830d05b23d243a086dd03b202bc02f805d072e0d9419685db20f50c360ec805102b602bc19987c30f3e1ef42f085fd0e6e1ae418681f91c36324c3d2430d8bc217f439e864500c2016c2699095084a443c3e0405183b202bc2fb80510abe3d6a028c15b015e01441998853061a22b43dc82d90c86178c444430d90a60c3416c830d02b602bc028833310a60c444088205072e1b5c1b4c7090d7235b42bc431190a60c340288b3d14c62002186c15b015e1e7c19987c3192644343d287c105b6178c3d842db8a0e1d0c2fe4051815e17dc0ec815b0666214c030805f00ba01441b28cfd20e20bb42ec82f70abe156c2d1830d0e9a1f0c3cf87a50f721ec41b4836b0bc619ac2fe8f03180607ec106910d0e6e1cf416d87c10e32191454985071e1216fc1e0845f0e5e03e46fc430d90a60b6402f80af0bee018402e836519fa17642ad85a302b60ccc1888811061a2002188c05f015e17dc030805d06ca33f42ec855b0b46056c0ec90710abe0ccc886831111762cf445443118b821c8c3848cfb115a2224186c5e31e0507660ad80af06660894429806100be35843d78c9103b20814438830d0bee143c2ad82d90b463114781430d82b602bc1998d61044a1ebc64881d90ada0894102887103fa1f542ce81f910a6017c02e805b108614c46a285d90ba221d419685e11f4107660ad80af19220ccc6b082250f5e076418688751e921cdc35c8e1b192620da186c2250bee3d6c59e887083b3214c0ad80af19220ccc6b082250f5e15b416c85f7017e0c0c35f8741188a17f205fc05f00ba0bb42e4879c815f0764112876f10ee1ebc40e80bf015e017c02d830d06220ba41204311844a207464882ef0f5e004400e81f904363c7c7ba86b710ea1b042f4822306220d947f08d62861b324411287af10a6004400e8869061a07e410d8f1f1eea1af443a86a305b235ca186c15b0c0a08943d78853017e02bc030805f00ba0ba416c830d040a21c47ba882510e90c3602f805d18262dbc1868ca08f13169478147698b463f720ecc1d900c2016c269842883b307640ad8563066d1d7e1778f9883b33f143c48fc503b2056c19b89750ed21e347fe875e97e70d8c04b859f054521b604f8066904b088c60d8cd5097633623bcc505203e14a23b7cc1702b5076626981d900ba016c0ac81170edd07660ad814502a6378c412415b82b602f4057805d00b6134c5d7815d022e076206bc0d501ae355a0adc8531eee3584112805f00ba056c19183650ef2070c4348ecb1db11de65f981170ef1056e4368225103a017402d815b02123ddc6b085e51cb23242436c2252226051c447886ca2273ddc6b08225103a179426285fb0e6e1ae45f981090f363242663ccc7197d3de602f805b1ef144462f28f02998f14ec663510f890a42ba886c06100be442e28b90db8b5a34ea42dcccb0bae1e3a429c85320ee216a71ac1d51c693fb62cc825b101a0d4c2ec86130c3a1f9a5e2c4a11b012ed61ac83791976436a410c5e30bca20825b8c4ed1da125fe82d88b48e631cc45da8b711ac915562f085e512fd05962ec85d50bb615640b28554975f016c5e247c98b16164416387c8974f0b1473d47318e622e9c5d74d9b89122aaa6b7c5ad0e392d9e2cd8b66909717c47f645a7a00e1c842e044878b4e121c2df464786ce212c3238f48993b327427f8d6e9a6b0efc6cd8d3507b143f62788630824f12ec87e8126a06f03fc26e81b2978701c403b8bc28eb3136423d9036836706cc3ac817a87db0fb4091510986b60d3a883c07500e201dc5e751059afe12ca258cde10961440e01f83daa20300fc1df83daa1ff12a4253802c932b066c090496192c20b5c4ca50fd88de0fb287dc00b07b543e674380c721d5302e2f08c0aa1ef42a423e87e6a1eb166428f82590b1943ce1ad825b0e751d663ac8356976f01f45db50f186f230361ac834e8353067c0d48c0c993343c48798c989843015402b8c20a1e713cc64d50f189ea326a24fcd4b093e33ba2c0c5d70b02139a877c4bb044d43b66d787dea1d703cc24b50e98c6a0de474050e784b606b27cec0970b3e36fa61bc2051f3a30da872c1f91c3542ce0558e1ca05710f484c5013a19a156a73ec4ad0bae419a00fc161003d209e1b38e7d104d3f060dd81789f3317946014f5d8b5a3a92792c0e91ca13a8e2af8d44803f007c1cc4e6d88fa11122d8c5b11d49305e2fc8336980f0334736476386ce1d8a5adc205182d1a7662c8c4918a6301c34e8b5a9cf717542ed90849bc3044408c802c8a83145c2a04a43a1ba290a1f2c19907c932d60cd8126994b10e4751410586b6041252ec3611f81210e12188428347009c52e4009834600225dcc467194921ee2698f5c8d2f03cc84945538aa61a5a3bec51710f512fe066877c86f711c425f4229896e08a20d7c32f06f505f60be81ae968b165473d42c380e20b0a534c5ef1969297600a902a94af045c792467586b219d20b8c4ef02e1293617c8f98946f13748594973809a37823efc1a10fbd23de5dc8d388593046c0898a008477))) (q (q (ReplayFast.packedGroup 6 0x129425081170e5a0d8c54090bb15ba070c7a78365096a3b1409d90b08f47180439a8737022e1dcc3d18a3d0e5a19ac540852520ea2aea3d1c6010e6e1c247a383ad0a56149c0fc85030f461ed45698ad715b21e3621e878c8f6b07e430087410dba1cdc36382e70f6a211c5aa87bd13f1211e50c80af137d1ed653589d91eb228923d1c6010e821b7439b86c704860d8c53c8af915562b3c2cc8b788c773e6c2508b068b9f3cbc5aa84c913e1024e7cf80930bea131408b85cf0c763e6c25084a515022c2c396c6010e6e28f480689f28c773e6c250863b04862c6a31dc4a3094a12842eb81170bea0d8c7e980910f8618ec11889f68c77128c2b283f70c75173e5588b0d15aa28fc17886011a4e1cdc39e874103f21b1c32286dd0f460d9431885a31fba2bdc4fa82e79dce3d4c5f94243908e28e2049c1171f36174c25084a50486024c25a4243831a3f4c0e58bb48127045c7cd84a1094a1ed4540872d098a173c2e9849b011a024c17387c3066e28042b78c411a6e34546628b9f048614944bf896717fa25ea500c1f903ce280400e8b9d14822b6c5228a8505ae2d4a520c66b1b0a1f5a3dac72d1f36128451c87b51636211e5aa89ee8f6b3e6c250872d1472173c25184a50bae174c08b83631fa602443e1856f066e3ef40f28cc5040a265a2e7c72d1f36045c2b284b5094a128424d8117098a211c54087b5156614944bf85cf04162ff44e845cf944a28642e78a4095672d5c3358ab7161e0bc46134a8186c6025c7e9484789460fdc2e98117091e18ec3da83371a7a2fe46a18847173e0544021818c908f00fc1df8b8d0e2518ee25284a1022e0d8c7e980910f86076c540818f1d8a31ac0a8813b1a9234f45fc8d3700e603dc5cf8c33108e0efc25e803f0c760fa2540c4a3094a12842eb85d3209e40ec06180c50c5a18c4222860d0b7609642c849f78ade3ef23dacb3912fe0eb45598ad7150227dc520836705ae1ed24bfc97f14892ce65ab8b390cd62ada3c4c3630f112ed63078db094ff0b2c31842e785ce0afc16086308e5b2ac45868ad514fe1cb451f418da08636c40c6862c975f395c14d4b9d95622adc6c28ab496c33b7c8664b57948a3d8c5204a638bae176c8094a0193f619ac4df497f841627ea3d1c7fb07321e8c1cb4975987e05dc17f8fcc92e718d478980e521e20b942ea822480030004882495380022eda45dc00112fd22d60008bb48963000425848ad800225ca454c0011bc10b2600082c89133000445a489380024302446c0011e2d22260008a0090ef000470348758002385a438c001211921a60008f1a90a70004726484f80023d82421c0011db5205600088148d130004344483780023f22415c00120c92096000905a904300046aa437580020dd240ec0011fa920460009002891b0004246480b80022ffa400c0011df51f9e0008f068fcb000475747d580023692064c001019100b6000802c8f8700046bf47c1875e1f9a3dec9f70b5a332c4f947b99b52156a3dac397201a1b5a3d8d00d0e451ebe2cf8db4893b000404b8ee7196e41ac24e81928f4b0e5c12582cf1e751cb61b385e505e2300c396864319fe04243d1c16105ae070c85d89f48f3f09ac41582c50c551e7628b9058835f030c05882e5035d1e362cb8f5c8f13167c04b82a08b9f178428282f50b9d1e0e5a6877d1b2e15022e7c5cf0e6a3d223c0c5170b5a164a3b7c35b1fd91d3612d8f8521511d0e000835d02de3a442218dd28e0f40f4719468f8d1e0d2c368468f8b2e10f4313858e8c171e3c44985d70c1518de3918fdc8c1710f485387b509c9140600090ff0a0200b229ec35d1131135e2ee83af8002399219ac2d712a50cc62d6801a844b0e242da862a82bb1d147fa8fdc82af092c855411d8b5a1d2205ec43d0b2e1e3c2728d8f095205d2030c37d0d1d017e2cc861280bb0d741b189d880a30004604875b04ae43fa00ec5170b5a163430687488023166c22d400581de3232000c051003a18dc002805f0002135c305400580be001400e811d0022018402e8225192240844388205182a32fc25e8868800b000400e811d09d2004402880bd0662017c7bc9021000a0e946b140bd803a0144709805f803a0cd4028405b8a1a14f200ec01d0f86017c05e82cf003a014402e805b0f3e1c1c0ae8001074a0ebc0ab862b0f46168c8884707803a017c05e805100ba016c19783ab0f4605642f2853185de03060848c02817b00743e180bd09a6408205ec05102ae000441080c1017a1e7c3d187b102120bbc2648780818301445d78b570f3e1ec408487a5099204a202fc4d32042007602f8d6100be1c1c02f8051044a00740ab881c803b017c76c87370d7208942648c911f4e1f54028835f0c6a089402f8e09040a3b5c438400580b6001400e40bd80a218d406080bd00ba016c0ac8de307463d9202fc4d31f8a379c3c1400580c2017c02e805b0a6208fc63f80d5000914c663c8cc309ee330200ecb61173a13dc5cc4011802218d402840118022007429882148c0f16642c6453180a20d7c008801d0c0d10a616a8f00861b16947ee41d986ba35aa0adc59d1b2102fe2cc8d90815f0d9c8248d7a80a3056c030805b015e0ccc0ec8051017e14c42b38428817f02bc2fa80af10a6017c02e830d05b202fc35c86d7072e0d9419685db095a14c626981d8817f) (ReplayFast.packedGroup 6 0x3e06b800f023f131426684ad1e5e128407ccfc511e1003e06b84c5001e1d840fc8e7d01ae17942fe87370d721e6c0848fc31f8d036e2fc856c81af035c00780f901b623c483b88eb09123fcc45f40db81b6166c2f285fd0e821b7439b86c70d5e045c5b19047111e07e46df8f9d01020aa44b182d9072e09fc1b389ba81b723b42f285fd0e6e1b1c08b9047148e07ec0b0816f0ec6289a06bc00f01ae17942fe87370d721e6c084876103f22d8c447892881af003c07c85e50bfa1cdc35c879b02121d840fc8b630a46035c7e2873d0c8a036c15489db1b3635f206dc5e50bfa1cdc35c879b02121d840fc906e81af1d842f285fd0e6e1ae43cd803d05de1cd436086c717260d9c3b185ff1aaa0c4c07d81df041e19cc086400f81ae13142f285fd0e6e1ae406d800f20ee12d4084879b11e1036e2628f9e81af0b4460b82d101f2035c2f285fd0e6a1b0439e86450e021cdc36382a915823f140498487191a016c3f189c713be122417787611ace41cc5ae811f01b50b4606b872f0552126a06bc0f901ae0b44479811714b2292477388a70386359c51542d181f2035c1688c16823f0dbc08f831285a317942fe87370d721d0436e87bd162a17942fe87370d7202ac3cd40d78bca17f439e86450e6e1c6435c85f91cb6408c75c86fd008207e4381833711da23c42cf9077111e379c6958093026a052c0a38c8f173e30cc243840d01ae066c7f98f0105a20f32381c5e5204607e42fe87370a0e1c6408b85090e051cbe2f2874f2045003e262866d001e325a336c66d1f11126e08b85e50bfa1cdc2838cbf1f36223c24d90d914511c0e65f888f148d1a0e7ab8deb156103e634180f90e0623a42f28d790bf61cdc35c879b1e3e04240fc8b6312291c0e07c86831af223a465f89188d0703e483b89168cdb132c04943c38d0619b207cc0f91f8a35e207cc0f9022e0f0c5b1888f03f2382451843c3911e2b720fdc4a1205a3b4207cc11701f2223c57240f9997e2d92007c5e50bfa1cdc35c879b0ec21cd436082ef0e0600f42fe87370e32141c75c8f0903f61cbc07c83c3001e3bf2057cf1f015e35547d389e0815f257c05789869ac3081478f48c191ca24144608507040a1ab26abc1f902122d8a6aac5e51e3e190c11e8f2c93cb0b544f24cff97e600143c44b4789fa303a4b1c94b168e258a66cc11b0226210a661c223146925464a88fb5040226f23ecc7d917e5330648288d516aa23925e1c489215d100e2018b9e974f07e42844ac194062d1c5604b65911e28c237ece090a4a1bf2559c36115651cb61bc872c80a330440284b2586be38d2323c5e10c8d08fe23d823e8e9b0d6c3a641a38052068a4e9c51314c9214e0398bc2868f0d1c5d343cd80a637d211fc3cd16c901a611f8068906f1664702469b8d36214a2f3ccbb106d016e2f3805a939f2d5428389d3139e149e2f190748a131e24592906a87a70f4c284852693c30d9c4f04cbf8c021cdc35c85070df9325e6f388f09927174c5314c9196323d1c58a48bb8b6e22ea646c5e50bf61cf4322869484df09bc7c647e787160e243f34891871622448644c79822e42ea622c5f30b72155a613c63506f2432260bc93911e624144478109195130562f185e5151d302602684b497ff1f0c83d4bfd9c363c7c5384a218bca2882548c5e115212f562eb8e8b10852a462f185e515212ede0fe8998976b2b5c6f14975837625d25cec1fd1c112e4e12685fe96f3051c0a683b494ab178c2f08a5496af410473a8628969b06b473885b308890af679482bc864b17d419783249673012c0268194961f20840ca48938226046c4494b0d8a66175c25642bd846e0af414d4b079e52406a190c2bd06412bde1b08f7295b707d42c74ad789422d0256ac36103292b3e7bd896c956707540c7438589421772194c15302760ca21c1c383070a0322558c4ad094622a425a45198a36175c28c84b0950b3cd424187be80c30cbc030437386e642d20ecc38703b12a062dc85b70191290676e8113005925fe1be897e947f20442ee4a0186b641b24fcc6c11e5927de221858a8f73025c0c8465f8b5e197c23c8ea4865b1ee475242699e4e09a2080c101065927d62778d6303723b424ecc4f11b611f4e2178fda8a0b14142f087d292ff17d41978898924720b431540938126248c6f3892092f70b644cc49738be622242ee492389aa024c491892711d62cf446349678b5a1d441f98b4c90e72e4c38f8bd4908f183c31547b58be616b431845cf83aa07346d0895302de3c12049c0930b9e18d452180930b9e0d8431a86130f6a16847b981d312e643a23dac5cf01260d8431a86130f6a211c08b8194908f074c04947b586f20a4c14690e902fe3c12396c37d1e4220922e7c093022e1d4c1b081d3031e18d425984a1094a40ec127862c848718b464b862a81273ebc3da809304860aa43fe8b071616173c39642438f6a2bdc1218afa8f6b024c08b87b5159e229c56947b58126045c42388a7160e1ed458586010e821b7451e866b03f20b9a423c093022e2bd40b78e9116e21dbc61747fd887a3a423ecd005196d1ef678f879b03f21e8e08482e68dfb17345fe40939f5e024a31dc24d0b4a38c437e8fdc8127024c43c88730ee21ff41b18b550fb1024e049863b1f3612841278b0b022e1e8c3dac4c509691e8e25084a50f46)) (q (ReplayFast.packedGroup 6 0x9a61ae8fa884c7098c7e2826884c717e42b6826901ae098a15ecabb148e27f4812899e845f08bc15e42698d1a13146f3909504d224544978b1705d22322346c6010e7a191484a89291bce24bc34684d312391a365e1892c8cbb22a44474545826a053482945418b161d6431845318bae3364259426980460df4134873100460cbc2698b0d0a8a15042ce85312159151685b9035095915065428f351be2310a214c4cd10cd0eae00a811b1fa506ce1b083a107561f340ca8113036509a6214850f215a09a401185f91e56357c308897e885309a484a8429004514c62a2909c885318d41be85f50f7e0b0441642cb83a60eea134c02305960df43df8429076242dc6a2854b064620c409d812f095d07de17c81f684cf17dc43182671b1609a40638a6284c7098c2eb889309650b2e2149095004618d41be85f50f7e248c85b82cb213a14d2214c32f004504761be85f51131008e0118a871fae0472011c023133e008c2f285fd0e6e1ae444781090f3625a21b5c24b0359008e2148023098a179429884b48047008c08e909506d610a479b8b9d13f9008e21485e5004613142988de28047047484a836b08523cdc5ce82a913b617942508bb3004510a608e909506d63cdc2f2811d0a823f147b684290cb9150684a87d713823f945608f6d0e62292a26fc6351b1d047648085e51192047426285fd0e6e1ae447684df0bca17f439b86b91f4e236a26fd0ad0bae420208ec68d09be15041af859d215a175c289851510f6047425847318abe3f62258c4d309611a36346859d1b6a137a2a0c8c90a8223b2346c8c911da1504266891c8cbb13344df45418c021cdc35c88db1f4e2402265cb13099624820e7c1cf03ae2bb2213c511084e436a26fd095001d08be794822f175d109e2a48d970d190406080865c85d30b6422f42638ada14ca071c731084e024a025c0e31fa6012c4b1425d9d0e137c7d840b98a822582056c0ad01720ba47c041f580fa01e405680b91dc5047603e88fc803b175c2d68783003a15bc61a8263023a34ec12e860d1b2e07d200ec01d0eb21e025b2c5ad03592bb670583ee865b145c196454185b21502571c277204e35c2570d00b02ed097e12f80c893db36ac74740e3a18e038a1f7c5b50b66032217ac2f5187904762f985ad023a18ac1f78e188f3f3c9c3cf48898c6a0dfc830454185aa27b21f7c5ad0a2e0fba1f8c55f11110fbe1f8847b0a8234ea18bc3ef062d2b065a58f69200d2a6621e86d109ca175c30d8cca8ce7223c3394a9385aa3c0a547c0c502e929be2d6859913ed27ae2c8858b0b6a3c4210fcd8b043e18aa131c2631b9a030c06385b521f915fe2bf89ea945705e40dc81bb0c5905a62778168944f16cc2c549f9906e012485f45c38c72170a4fbc07f00fa0ebc4fb802c93c3121424c47638ec627846bd49eb8f2e18aa4f0c24b02c243521aac355218a277e1a781b906a9273e49a83e3128103f60d880fc8b63145c2d88f110b2126ee6fe845892c73f4c04e80b102f524260b784a70886139a47ecdff053523de21d8e7e862f0fc428b831685330a641518599210900266968c751a1a354c0048be691c311cc24b48cf8b2e1162460cda91e2a1a3245fc1ed219e06b2203cb7719ca101c67448899b52152434642c7858e098a03fc58d0b1e01fc1d7484f903e423c2a683ca8d1723dc3458cdb17311cbe5cf8d43080e34f2345c68b07fe2e52381c11b111d1aae7ab8bd48d533da42fe467396c63d5c2cd90471b7e012c0008deb013202d4073844d1b91121e77a8889109d0f0e5f9878905764212057ceb11f1a0f0423586aa801f02bc007890906d702bc0078117111e2a62057c00f0e060dac057800f0c021cdc35c83c3090e13ac0fc88e5120602ac67c44eb9eae2d8c83381110232210a243c11705522d8c44781f9143a386c53743c39eae1cdc35c8deb0ce61aa445481090a26419c0fc830911c90dae0078703090e003c30087370e6a330415481170e5e1b1c35c88bf143e275c5388dd719ee13ac12680f7067a04341b583c2917f273c4478a1c8e5f29dc4e78a16890f02bc00784870e071334381890320ee23fa381cfc51aed121e46087030c021d0436e87370d72045c39782e7090e07e450f8a95114e2ff2397c5e3022e0b9c50d8a8f03f219aa381c6010e6e1c6453b85070d5a2e9c47e46a98d5241ba339c11720d632dc823888f1d2502be0078901022e223c543400f8e06003c33987d70bca17f439b86b90e821b7439a86c10d8e02bc4f58fa713251c0e00786730fae17942fe87370d723c7c0fc82ef1806042438182a916c624ba381c00f0ce61c0c3eb872f0552250c43fcb5511c11cbe2f285fd0e6e1ae436387350d821d0436e80ae8e07003c576800f0ce627ac5aa87d68d0701f403c8f328ce71c0c00787d70ce60bbc2f28683098a300c6ab8e088ce7003c33987d70bca17f439b86b91286358446747038ce6003c4974673801e179433985fd0e6e1d0435c86dd0e061ef43eb4703822e003c4478b188ce7003c571800f099219cc57046fd96c637ac354c213000119ce00785e50bf61cdc35c8fc515b21f5c2448f01059e3a745f945ff98822dda24dc1f90ec1121e2fe87370e321c241b743cd83a241521b7c507174e3cfa189c9f90e690b4675c8a931d620acc354420f86ce387a06bcc4f10fd) (ReplayFast.packedGroup 6 0x13c2480c43d1d3d23f647e851514c923f64e988a916cd23ee275802291ef12847be8fb291cf19147f341e583ca2c1a472c5671979235e171856f1979235683b893e8f3b16b43ce48c98f122fcc15d8e87196d04761af811c91271f5c102889291772b3c7bd8201138922b64dd848e91271f5c105895e90ff2a142788f3490cf10ec835481d9652207408d84b490b70bdc760472185ee20e41ad85eb070e248a02dcbc30e42016a41cc2f7070e3b0215bc4c912ad07be17c85f503de0ada41bc4c912651e062508781111e388c52688a89063148c4a8481984b20a4a3facc411ca203b422d465f8cbe259a1d5c09107551f4e03d807d00f220e415043cd822e0f323c0c4a1194a29343b6c8a90965141635c86c70a091cce12c87888d4f025c2cb878917e60954743845a8c3710f42cb8d91213e3b5454c86a70c3605b412c89f68113097c31c85f90a460cdc3b6826d06c6025c08b8fc503263bc42b78c3317b62fe478680f50e6602223b6c523042e18e42fc8337001e165c12f8fc5017615bc662876305c63dec7fd90df12d91d8e2cb84a10ffa10f476e86d10f1e05b41d78ccb0c421f22149cc0505251d362cb84de8e871284396410f82d6043c0c7472d89da4172386cd8902f518e631c87af0e190c066d588ad06023bba26bc7c309ad1c3612f81d304be18e431a8a4306c21c341db8df105091c3631c825f0c6a290c1c0828586c2045c142818e8d8711fc240862e8d1f1d4477c826100591a3608a8f8a8c73097c291801d093218d414a8af68b9f00ac679450186ca1402282ce1d1d7a1fea280c7030e85126610b801c85b710f45da425f8eb20b6c00785010b9e12642f285fd16aa1d8439e81f90c8a182c12f88dc8933173c28085e505b6003c2b887590bfa1d8439b87350d8e1b04868849912160d9c8398d7b0a0a417c321449985b6245a12fc43d0b2e12647a19057090a039c2df85a310b618e42c784ed04bd173e2e785010bca0b6c2fe873d0c8a1d6400788e911e2066446989e11af9173e28085e505b6003c3ac88e911ce17f439b86c70ec623c2280c8e516aa173c280460b8b2e0d6c12d90bf012a023c19f80791016179c4ef87e707de10dc2c745cf85b61d6400788d50332240a280c8e511f6240c3ac82db001e165c21e8f5d0a0a241a265d0bf0746025440542db8eb21ebc28082db16aa146c46e42db8a022d5416d85e511a90b6e265850116aa0b6c46b45018a0223c428dc37906b218d44478b791bcd140650d84cb0a02146a2bfc7d31d61146e2fe88f10e6e128438c84b31d6210bc5a0450191ce093446944cb8eb21ebc28084cb16aa1d6431a85971d86434446e45018eb21f5c2cb86351d861d6486888f0899721fc3eb4199887a42a43a685d7033112763ac892a86db0bf41b6447b8b5214fa1d1cec11bca1c321d0c4cb0fad0db628f836c86ff0d8c24e4377853e377a0fbc51b03ed08fe2eb823e867f147447b43258906173a165c76d161d0ade1be83248527304428041998d1e182a0b1c1bb206d01fe2748c98807306640b1401d8d0a018431a80230d0a0d8400e807f06f20adc78785f900720a4c1d082df0c4e188c1c08361182221d445d85671a92323c27b8d42857b11f476a40398d0a0d8400e807f06f200e415b8f0f0c6a0a4e6c88293025a064215bc685003a01fc1bc838106c218d416583a3022e31e4142d04f096504b60ca80ff207500e603f837907020074011868506c218d42fc8377034604b415e82df1e1e00e43a484ed189a209201ccf0f074209b42b3823b0ece30846478cc519de352c619882b1b1e0adc0cd845d050a0a4c6828bdb00ea00e40678e0c857b1a1403f837906fe00741b086350fea0af42f9874909da2094592808b049e0a6215ec0230d0a0d8400e85f90fea01fc1bc83650ace08ec54884a1057a20945b88161067e17f439b86c713061fec4b4433f903209040aa8ec8857b022c57b407f8d0a007431a82391b220a4c57b40438b32137a00ec0230d0a1e040118685003a17e42d985ad0b6a010c1b283790e5a01fc2aa89690d1a17f4601873702121b1c559895502c2403419f898480ff159c03f83a10579010e2da863504720b940728af6803b008c34287810bf2008c3428831106e1b0c3128379070218d42788e4108f60074021899e803b00742bf40438ace08ec120804315ed1b0e6a885d310cd0af611d8567057a1b0c40c48679f361a1241bc635047218bc6f88e4109e11e062d084de8aff3d742bf8780857b159c15e48319fae1a12416ceb51aa11e0e1af8f4b12fd041612d810517611a16342875991da2cf446447318992270a346c2ef05e225da342c023125517660a98de28997096c41b89f9002a006444784630bb22b844064463a15243dc2224373865e0dca214c5c90e461ae47df42cd829212d215ec23b08c501fe0e9807f10320904021814915a908e60e98e8080ff07b411c86850476005c0138e810c1a01fa133c2cd076d098e76f8eee8047098c011850f2159008e13180230e62425428782bd098a132c13381f7095a128c25a84291151132e13184c51bce425439884ca857b1a343ac86010e6e1ae415e47598046098c28786010e6e1ae42fb84a1070a12cc7cd82ed02120c14476468d84c6008c2fb850f05ee0e1c1c285350c1a184471388911fde09c2265c2a90995))))) (q (q (q (ReplayFast.packedGroup 6 0x9c64a38163163e186c599416394ce09345778a130afe2cdc57e8e1b0d7a1ae435986450dae0b5c6ba8745209609fc5a983970496070c59d8081153e0d944a387690bea09c4318860d0c1e410c2c78163032115fe58f8a13128e093457782d714ce22e4298906703f2386c35e86b30c8a09fc6be8081090a0042246c48d196d0936126835f0c6a360c58f424d928e2c7c45c8b330ec62ccc3348a9f16760aa4565824d0aee2cda126ca13049a299c17784a115fa3e0c364871b0afe0bd2334c061128d18de0fe8fce8c13269452781fd13fd0dce1b987f6868b155c1a245ef86b20bdc7b5897e8bd7046c3e143738bd61fc47ca89cc83af075c1b945eb936a1fc4508457786c21e522acc5e30035155e84a8fd0868b166c4218534823b17bc304401b94760d14568801b14f617d408e8aad065e22d208ec34515a2006c53d832f13320d14568801b14f61efc2d1886b023a27c4286d02511ce1af200dc50d003627c2286c34515a218d42998bc715fd041614f81048037006c580899907c30b541118b7f1f4d0d164cc83e1068a2c0c00d8b010ab227c416b845f160a18cc2f685a50a1a1b9c53d82f7070e248c2ab85ea87c315644f8834507c115662ac89988abb003c7d58c0a8ab314cc57f859d068a2c0c00d8b0105b2117c2ae8b04868b14cc57f801b16020d142ac8b050bc217f439b873d0d7219147ee89f10ada2da40fc87611c3629ec41c8aac8ab325ec4cc855904960d142bb89f1176e3f7439186b91f4e386c53d8aad04d2247a2bbc01b160218cc2bb8aad104e212c53d45778a662bfc2ca88488ab314cc57f85950ab227c42aec91f0c6636422acc345176e35d435a872b1fb90d162998aff0b2a006c58085a3035a092c2ac89f105ae1574582863318720d941cb86d70c261b1c1a2833d155915762f08ed30bf915662998aff21ce2ab42998aff035a092c00d8b01133215641b28c39160a15b47a48b690e6e07e45df45598d8a0cf22abc35d123d14ce29180928627173c231401b8036024a0b2d00d0c6d006e00d85a302ca28ec18989990aba2c1421489f10aae1c8c39287190e7217f42e385ad160615dc1258533155a0d6c7d4453386261574582801b0b46266451d842913e216742998ae11c35155e00d85a30b82006c2d18a3b062626642ae8b05085227c416c8f3715a114ce35e86450b820b646da8ad088532a4c2148fe6862728ec0b285f70a1e006c2db85ad062614cc17b8387219a3bcc2ac886321223ea4134860f187e389a299c9f1003616b41f0cb03155a2664196c2d51731059619689f113320f842ab8ad1147607f453d8fa70d7a1acc7e7824b05aa143c00d85ad16062e6455690f102ca3eec6ed85328aaf27c44cc82d514f6006c51d81fd16a62ab42d682a9123d0f8619689f10036168c2ae8999160a1dcc549432d94f60c4c2ae8b0516961cdc35c832d03f23c7c51d432d8626157456a8b04862716745cd401b93d22c1451d801b13e20c4c5aa8afe862728ec00d89f1062616540d6824b07c217dc1968999044207f416a8fcf20521a8435843e19476006c4f88a7b07c21cdc35c8fa713310f864f48b05169629ea00dc313003617cc1f0401b86261664049899900362ab451d85f7065a08842ab81f91c361af43518a51048a0b645684557a12a0c4a273c2051f9e1ac435d86f31f7e172c2bc43e18b3230c40f6832c862726641f08ad10f7e0f845688313012617cc31a8d4d1aa218ac23f837916250c4e53d83e115a228ec11080930be618d438e862b160a0d941898b4a87c30b641c980930e3a2c14007866913e2139c1f09079160a21ac48f85571fe612147d88af28aaf13144b189510422008a1f0c0930e3a2c142f9863106ca0f8427d84f91c8d139e04983930e3a2c1400784e7147617cc2878baf155a0bc448f8b3f1a4e07e43c48af289cf28ec2f980930a1e0e4c38e8b05001e2ebc556859d0496322469d85571b521d248668c93068e39ec31880c31a5613c40fc84e702c207c23a4c0930a1e17cc1c9871d160a003c5d78c891a7616740638a1b08fe09ac3a481e70c1e0a8c0118097123d2ebe049886b05ee211c5d3c5dd04ae2542334c0930a1e17cc5818a3b04da2e6455682f71a9e211c2ee88630cd2324a5ccc1fd2096398c81248479f520e1c42349e98e3a024a4ddc9bb131e0b544f44b958aba3eda5c9c213042200b25bcc05900ee119c333483190623ed451981fd13d129368678a4c85930b242594b718c72003a5b3cfff1c892d865998a9b044626c2483c7fd087a41ac4834b5791521bf2520c0970dfe128437e8deb14812c961ad81990a22439c12d9069067e179c405880d201636047294b1396c20fca587c0b301620e42586c5491e292c1e0fc8ae3a0ce008a570c1f915ab3a540114acf86923bda560c2070dd212f4236903f0cdd2ace01a80670e26035464143cb87962d5a4f2c2d913c92a661698ae294c716b41964a4d9872432c7a84a1b818e38fa4fcceef088927de15f910893c339cc78a86288cd3120c33449db99ca11b467646098aba18224ddc2d905ae256a4bbc25703ed13062d2850d0981001615080050545258e6f5881c92c33ca4818834e92bf16741098d5e92a3175c64a87c2925f18cc6c9492d9ce61d2c1fb83c909c124563a5881f08a5241e2cd8511212a10f44f544d989b2) (q (ReplayFast.packedGroup 6 0xec2594039852e039c5e4803720fe039c5e481a118fe00ec5f8803719c600fc091803916ee3ce406640e7834231fc1df844f01cd0efe0918ce9034213f463f41a1805e0f7c5e483bf052e33a40d08ce51b520f9620c8cee83430a5c1f28461052e102c671840516ee1c4c32582070c9e0364029802f0cde33b451b888d18aa0a9403981a10ccd102e01d8bf101ea0f92202c151052d0f7e14b815107be0ff46d48f3887bf00ec14b8bf102a22ddc671803f01990f5633784bd0d021bc473b43bf88e2113c24a430f87de1f0214bc03b096906c61878daf0451043627a8cea816b00ec5f881b1036e02d463f40859ab6019a01bcce900762fc401b8ce3188e31ec5bb865b0ce20a5c2058ceb010a043214bcce919c600ec11a8bf0810b00ec5f880f5010908d663d865b0ce2034c77e800b046906fe01d8bf101ea00dc33b8ea08073113c0df8ce31792196c32c8071019e19ec01c8c5520fa0a5a01cc03b17e203dc01c4297852e06ec26e9010877b3a8460e429799ca016401d8bf1005e33b44ed819f0262199481c82a5183a06dc43b41bf80762fc42278bab179105f61148fe31df9050e07a866e826312dc25e808519d504be20a8cee819b12fc0668e2e81f7120c064403b807633a407d8ceb025e33946f38130825f03ec675803b19d210140a1812f0035050e07d8de719d600ec6748143026233920a1c0fb19d600ec67483df084a13fc0a1412f89763074097846a826313fc2798c7f1b8233b207dc4d3007633a467180fb02962ddc01a87130c9a18fc5d683d719ca0f046d48ce681f710340a58b7681371c4c1e08b8c807700bc07d8ce300760a5c2488ce519da026c0a58f39003612f4218409b99da33946758401096e006a01dcce302fa339c1e080fb005e0ff42698ceb022e026c5e4803b07ae1b8437186e90caa12fc5bb8417026233948778c1c82fb03ec091c02f08e2125207dc3bd01f63394594908f19dd03ee1de8b2919d605f463f8ce31bce10041df84f50ac633b424584f1032e07040dd81bf0646315460e80fb0976048c33c86810c7e1b4c1ea8089099d05f61de8ceb19c6379c6d1817d025e33b462a8c1d097243b411443bd828e0ef463f45639cd63394200801b097612dc60e8ced037e40421dec02f02962ddc67180d50ac60ef44708f38877b03542b1803500ce193431f8bad07ae33941de8e6a8ac700d41fe841300ce2d646724143828631fa280c5ab19e10f9609d8c1c81e313dc67440b587ca3152017c02f01e231fa017cce3016a02cc05887e5179203a45bb802f188e33a2235c4ff18fd03ce29983d881e300bc073c4fd19d1032e332819b010b04fc60e402f8196039c0768bc916ee00bc04280671e7203c467880f319a203b45bb80e7179202146038ff1005e032c03383fd161910c609a8c1c81e303b45bb80e7179200bc06580f11e72021403340f181e233ac67180f319a203b45bb80e7179202d420983f31b520ef4673846b08621be40428661180e0b5474b40f1819603b40738bc901e231fc6718b77005e103c7179088810b193432c80ed16ee039c5e4802f0196021227dc6330bda3d4473c862a89f318cc521427185a607f439b82710e810e76825839d0d61064e0c9824b1ab9131e5f982cf07850cf617886010042349c19e874087870f0c260c4fd09f2131a1e1cb5d09f6391a1b3ce1d0d6e385417883630f122fcc12582cf068233d40b081c30f71007e1b3801e871b1ff415443778be23a321a6c52903f2232214ec59906c60a8c14e8091103109c635786b90dba09fc7df83091c520bcc5d4425d8dae1c8c744424d95da16ea0e5cd9303963b9c1b187b901fe01ec3d78097049a1e2479d8b931c4a1bfc1bb817a849b09340e58ee706c61ee407f827100f6025c12e8b930dfe41ac777834d1a663bda12ec1cb1dce0d8c3dc80ff04e201ec12e8fd1108642b212ecbf305760d8c0e587b91dce03fc12682710f5e05bc12e9084849b1744856824d03963b9c1b187b901fe09c403d809717261bfc835838d1a6605ea1c6c1cb1dce0d8c3dc80ff00f62e4c4e98603049a174483485d50ba6094c0b3848d12e615b2126c5d503963b9c1b187b901fe01ec3d780970f123cec5c98e25196e1bfc74389f702f5072e0e5824d022609c6433851120d2382c5c98733005909360e58e0b0df9072e0e58cb683a33d5c47e41cb8f5e3d5c0e58cff012e0d8c5c9904d1f39072e24281d103961ebc04b83630b3a09b401289d30a261bfc83590ad1b7a21dc2388d9d1cce22b412683fd1f7209c41298f3b04d2390c7258337001e058c1c68b970e3e2f5c29d8bc8871b2e8438f8bdc84e310bc0148fd3025e05146d082710bea1864007887302c613040078af115420d9c56642719dde3b7c1c68a7f064509362b18d29196d058e4a38a6702c62b2c13882a9166605bc1e18b3706ba1404126457f82de1dba138cb1f196e41ac04b816315960d741388e031b962cca1e1c163159609c41548377163d09c60b18acb163e1ff4599424d82c62b2c1268aef14262bf416b8b6f1f5a2a7a0b1c24d15de299c0b1894704e22a7c1b3801f163d09c61388946867b07e436e87a284e3058c58f8339012e09c42fa88b91666290472484a11dba0f0c40889ec803f007c0848e1d0d6e1ae470a86d70f4a0cf200fc09706c63b9c0c981c3003d) (ReplayFast.packedGroup 6 0x81c68d8c2521f62652029c539042e32b45c180d500d200942a5854f1a2e344423788571a1d00ce0e184c5042e0c2c2f283370bfa32b40af8b830e7a1d04418810900a600cc06a90890c8a1b743af864f072e25bc4e38809033a2a4c8458d7c808300f42b783fd0ace14e44dd821705c6108420d8065195a343c6898d11008234d2032c07b098a0b3201ec07b137600fc10b82e3197a345441883370616021401e8065013630a4050814900fe2fda050c2171a2a026c0e184c50482056411881170f162ac204dc31f027a090203fc1ff00fd01961858d15042e32f4262895b12de08240328b8f029204f45fb8c2900ff03d433b871680cb070c1858d1500c6035403f806502b230a432581090336081c65a81210bc60bcc601403d85c626ec68a83370616085c65e8831007e0e6c64586d90db6051409c814f0e7219145fb8c29171e17f401e80f50bc6049433e86510136256c03280d91af9026e17189bb1a2a322c09c8c29066e00fc03d8217197a20c404285390616053c5c7839b0db21ce42fe85e3028a2fdc07a81250cfe19041158cdd063634640d3867b00aa1b6c3228a0303fa05746be880901b2422a042c217197a02141cd86d90e7217f42f08a0f202a2982042c30b010a026c4d985e109fe3c0204dcd15171e05245fb813d18521c5c33c8df301ea085c65e810b1d4e2f4c7e18c40810b070c68a8217197a131403180530066035403f8159185204240cd808504420c6c7948d191a0601d4158809b014229842f08f031e0216a420880ca8143077c0fe8a0f0bc23d2422f8c030e7a091c2e5870108f5026e4d987290bc216a4781408580c6090466e89b30ca61784321407f86160c7c18e8cdd0c3e346203dc9bb007e18043a086dd00f620c41cd84fd16b901ee4dd821705c6235c2698cb8807f085c05c837311ae3f1446a403b8ace10b201cc4a102d218d452181d3050900de31a8c00805f01fc64e8c9a804b338c01783fd00762fc40128b77006200dc01c8ce7013604bc674402f80f633a401f802f092d01ee01c8ce719c60f040128b7701b21034299885e807f338c0128b77006e00e4673847301ce33a2012c297004a054463f4037807e009463f80370072339c67283c500762fc409b8b77027600c4675840907d218fc0e28ce2807f009463f8ce5007600fc67584b719da01ec6748de31b4501ee672803f19d600dc0128c7f026e2ddc204803b17e200c406c80670c961b7c67280391772339a01fc02518fe04ec01bcce5004a31fc60e8037007e12ec0a88cea807f00e46738ce5007e033433c403f8072339c6728c1d010a089c1fe83c508ce00dc01d8bf101ea01640128c7f00ee00bc81c8d9f0cde1f7c6978197061633b462a8ce11ca2328c01e803f08661bdc31e81db03be333c8618eed10020b141a582eb074a0e7c1d384ed0c4a05e414c828d031100fe017807b0faa009463f80390ae200fa042c03b17e203d401c8ce7078a119c0128c7f005e1bac37786f50cfa10cc6cf866f0fbe34bc2b8830b19da3154670807b0faa00fe75f90c31dda0d2c1d386250f3d00de01d8bf116ee00c460e803919ce33941e2846719c63ce401b84bb19d600fc6748bb90dee1b941ec852319de1074049403f8072039c6734037807e39dc37786f10cfa19544369038804b00dc0788037033e00e4673803b17e2338c01f8025010a02841fe841f08262ddc67280d500ce193c5bc40a1810a009401c8ce719c60f0401d8bf1007e00dc234819f00ee00bc24b847319ca016406e86670cf61b941eb8f39027e04c41de4085821a00da012c037005e00940428b77014202d44028ce4816b04c401b40a1882e107c67284b719d502160128037010a04bc67284b7034233aa042c063007200bc0428f3919de11cc1fc85490daa15346789099219a0ae41598ce1068e333a042c03b19c600dc0428ce5210639aa042c03b17e200fc05080670c960a9401c8ce708d200bc42b8ac10a72307405a850108ee09340494025814200ec5f88ce3007e00e467380f3183a03dc5bb8123004a339479c8084804b0a9401784731cd60fe40128e8519de33842a482b919e1048e01d8bf119c600fc01c8ce7006e11a41fe80670c961ba473b8ce50826043207bc03701ee107c08640f781e630740918cd1054a338c01d8bf102fa03dc62a807b036e1c54672801b080206fa0bec0f3183a048c668817d199e0acc34b8cf082fb03cc60e812319a20a94671803700762fc403e869719e20ae467081bd0e2a33940be81bf827e33aa091c02f05560a9c1568ce1199e33c403e8e6881e7338c01d8bf1006e3a840798b77037e2f24620803b17e203d401c8ce708d20ff420b83d519c903ce33e8651014200ec5f88ce3007e00bc03180671e720ff447040cd8dea2ee2065c0531bde422201bc29719da033409180cb075200dc0798406875333b4091802f1b3103ce6208bc88197032c67640dd819e03542ff8bc8819700bc06584750246125a065c03919ce03346728467078a048c67180f30c9a0efc1f58059038601dc6748ab301ba2ddc065853900762fc401f803919ce0a942d58cf1090616ec2b880930a460ea21dfc1230072339c0668ce5078a1bac079c63f00762fc401f80f28247048c0d0c41d19dd048e671803919ce33a4677842316ee039e46f8712819b0f9423f83f30792))) (q (q (ReplayFast.packedGroup 6 0x18cc04b807300ee01d42248c5f051a364216dc80d04b60bfc1a9838b061d0b3641a8bfb0ff105fe319817f0306025c1b180bf0c260a3416682db0966223c251844a85b7123c03b8075190e13f468442cd89a212d215ec6b31d8d0ade407870b0d61000e00187ab11410ace7d387c48563220c5fd40038f561e64409800310a22fec36586b300e201d415888af101e1fac3d78886856315dc44340038c6a0d641bc84db0f3205bc59680030eb605a41a9862b12a60c942c4906281f7097c07d808905623f5c4fe42b184be02245b883630ee20ab67cd82898bae129425084a30512118c0cf802c85573f1412f429d8a4617e400542939af641cc107871084df0d8c14e8b390525047e76e880a81f72d5408f86010e7a1d0432286dd04de3a2407d8fd7146109be08f86010e821b7439e864501f63a2447440fb8c722d5407d8ed900c223ba07dc63916aa1efc2d187370e7a1c2438c86451fce17041378a5101f63d8c4b840fb83f218e43df85a316aa1cdc38487190e7a19142e0826f0b6a028c29185bf0912024c167837d1e6a18d407d88f10d0a134c16d40fb86c23a0452e874701ae03ea137c7d704de077a153c52300150a6671d82a2851300ac2cc851f051101f603e824c852f166410d81eb051309641264285805a202c5a7424d8b1a39b42c841b5839a3a0207dc1b501f5015e02b86628477111c74f411984762e8c1d94069965219cc2cd81191bce01a200dc4c50036379c41b401b899a13247e2801a848f0b6448c422b8a9239bc7a842278fce4422104c6891c4a21d2103c15905aa3faa100c95505ae262a0ffc5ed0c6627620efcf3f0fad032e0b5833f21ba0ebc2cb80cb0bcd0776105877883b7185422341d78bca32aa0e3cba51d523f9a0e2c51115c506fe35d87391e8a0c0a0dece7d004506de0fc810916c6008a0d3c51114c900163068005208506860bc896680ff382c03f419f86c60eaa087c35d021d066e2fa8846832f3d5c37e419386c61f4a0bec1b9159d05e62d7909a82ef25d47e0415f8ba615020aec4270ef9056646380f709aa045c6f1899a81ef265c07b80930aee231a0a7c01b05e2178c06086fc81ef231c4ce89890126072c07b83c2827b2df40bb413989aa378a06ec5ad16f60cc406e413383962c92098c6330bda1c82097d0070e0a1c947f341278bfa1cdc39e86af024b1914029cd7502ae3f7201bc5ad0be600dc029412391ee2b8a086c5110b2a006464a8b4d212a3c444f580c70889042e1ac8379197617cc3158c270b5a19d40dd81d7150101fe03f90948203379c7d1888e81ef0cd44c440f383f223ea078c20505b209241b4869e81cf126c57140dd84aa13ea06cc4ed0579033659782051361032e30e858c81730d7c02f40b58c6a3d9a054c55f1689028e2f78638814340f472a409f86ea0e0c007409b85ee0402042ca651eae14c2029c88900a501fe28890a90422084c7108443005901ee483828880d336fc04c8de921450196111802480a7143c2ca8b651e2214d201fc363012e064c3c4403d8bc21aa429f4035881e104444d40338b32289a006c5a505b2169a005c2e3042e00d401e803f00162d5402088d711ca32c45aa8041001a142c6c385290bc61c3c35286b512d609140f08fce801b32b419b830b197a00cc2e385e30a521c3c38486a50e4617042e2800d00a500ce6568337061632f42fe8f031e021cf4019800d0d46014e124896a80830b5c16a8964807b00d4005803f042e0b8c01e8041195a239465e83370616014c3568cb916ba171c28581551e163c0c0068b6a80a72cf4398404185b219ac4de403d8cd6252a01ac831006a0b6416b800b007e255c15b88bb1db21cdc39a85e305ae0b644aa8041075a396c01e895d0b5a224a020c94b0a4a22f483a838d129d00f61d68e5b12ba40ac4494035807a002c01f803516aa434a01ec03f0bc63c042608830806b25ac10089c2806717f439b8709195a32f42958d87066e142c185800d16d6055420d813d197232cc25d8c12801b14e423280d910ae1c4c659864b0a9e37ec80e8ca0801700fc10b82e3137601ec01e85670ade14e40058033066e0c2c0068c77028a04e40a78beb18262dac26480f500620ff46cf867d0ca2019c04f80a31e3a0fb420a8cb2801b00fc01e856f001626ec00640339376085c1718cad001b20c41cd86d70db21ae439c85fd0b92178c7e18109060a294a005c03d0ade0ff42b3853900f626ec01f821705c601040198053066e01945b580352112192c3268dfb0c7e002c609831f02660c746508beb195e0ad4116800d220632c2005c3fd2112193431f864b040e265400583db196100d601a8cb080cb20c403281ff12b608244b7406587fa014c0e18539098a01940ac831f063a01fc06a908900d219345f7863f09fe335c20a8cd32202335203fcb4316ea2e140ee82b5045a1a6431f807f07fa10545c39101171101960e383fd00a604cc29c8065010a026c5a88b911712152c34984bb16ea19fc34081dd0c821bc4054822c813714e484480690c96081c04d854b1a4a1a4c615409b98361a4c66a40858a7215242a78b9100d2337a032c3fd00a604cc29c806516a2066c0938b89082a01fe27f8b8a80cb04cc1fe8539211201a4325864d040e18fc03f80650a9e0f74669407f88de1a4c42b8c2280cb4224326863f0c96) (ReplayFast.packedGroup 6 0x2f7c5de83711cba048209cc0031c7223ec44a411f8006006c08187370d8e007c1c9800f00e601d417682f7008623ec0fc8d2706821fca04ec0030bca178c411401f8006007c028405f840a07c2021c80917f6211200fc73700be000c00f86390086027431a826d0ffe36ca051c1971075027638c807700ea15ec7188ecd0b96185c2d180030c721b1c03980750c6a17cc315836506f20d0c422815b0ee9010e00186390e6e1c64363807300ea010c7188ecd0c2e168c04e88290fc60bd431a85f31802211204ec71900ea01dc2bd850300062c1c35c86af014602743e540a380e201d413e4043800618e439b86b90d5e01c403a8043105e22ac3f487d70f3606dc13e4043800618e402187e30f96144457187370d7207e404ecf1f0f8d010e00186390e6e1abc038807504f609f416a81f9212a1eea00fc0030e6e1abc02f807100ea02740218b55003e1e82021c73700be027436380a3023e17bc39b86c70e32027475c80430235047e02f8737013a1b1c2f7876b00062fec59e87a682371f5c5fd884c8147000c05187cf17f61f1a04ec737013a1abc038807502361e8479b801f0f8d046e39b809d0d8e2fec39e86450bde1efc2d187a71fce3cdc3e7409d8d8e20245fd85ef1089017e3fc805f0fa201c403a811b0e6e1abc04e827c80bf1ddc08d87370e321b1c1b1805f000601bc16682f7107209a4430855d04ae3ae430b885d12a23bca08dc0030bfa178c42c405f8ff2206c001800f00e201d402f87d10236217428881d70d622c1c13e405f9036000c007806f023e217402f81d70d920b34592885480bf000c0398075053e072c41a805f0045047e001808910a9046e0388075056d040e00180518036180200fc2d504f5000e028801f0f0a000c3bb81030eca01c403a8f7f0ef63b1c35a872b0d29040e00f87850206014400f87750c660d6c6c1877e8207007c3b582b1021204e4028405f83f207c2028c799003f01444508051003e20cc02f81d910a1017e001805110ca204c02f87eb00e601d45fd82b103e21b1c08481f90dae0b9c443405f80a22284028807300ea204c02f885103e207f43e2405f80a2007c0ec8832803f0144409805100de017c3f5801f10a2221c4508097114e39240b7811b02260a1200fc0510006219400f888680bf0144001886500e201d415982bd0d790146001805f00a213e443e405180be05bc02882a912120d7403785ed0c66184c2c084a1023e0e1204ec1fd0f59017e028806f00e601d42f6863300be18540b6809d1ac63d44640810318c605c4587886918920b0c039807506f613dc6304171871e0382081c589043d038603780c9061601cc03a82c318b61f9407080e5063a0c6c34e409d82da017c02886330bda01cc03a8171013a30e40be81030666316a0bec07500e60b0c2be818906f6312427e8c608207098c16190790206184c0c584b2813b01cc03a816d00a2017c0b882c3013a22dc630862718ca070430a85ed00de13c40be83cf011a032415f85bd18b105f611f807300ea17740be831918b505f603a807318ca3b7c8658c5314d2185c3a5853b18b9027602f805102da05c4313823f00ea01cc63281c1058618542f6806f09e21b44221817d0bba3b7404e8811161d05f603980750a2e147c30b874b18ba14ec8188c5282e3185431985ed043e162461c81c109b21e5a0b6c05f0c6617b4028816d043e16247a88c3921861e5a0b6c16d00be05c431985ed0c2606140c08a37034606320b6c05f02e228dc30a806f00e201d46b18f51190206e42be83910eba1c340b68bcd06323b7424385ba82e3185431981870306184c2288c2f0afa28dc7a8405f82e2017c0dc904f202d017e0b8805100be18cc2f6807300ee01d462f821f1b9a1e5c162801702fa3d4456d8597013a12846dc417d80ee01cc03a8c5f00a205c4319805f0c4e36346388189189631a40be84f518dd05f603980770c0a31ca0b8c05100be18cc2f6807300ee01d461c817118be31b461a821f058e363461d8c5703ce06243838c511896319c11e83950f5905c66b1824f202d017e31985ed00ee01c403a8bcf10a6087c02f8d631872093c6c68c3b0f91017e31985ed00e201dc03a8bcf043e214c6e6879703e6430c5f1889f17b20f2c3aa8be105c62ef425e8bd113ca1eca028c07700e201d4028805f02fe05c40ed8bcf10a6358c7a88c81207605f401381070b0e09aa0edc61502e2017c02881db058617b44978d6302fa27e20edc17102fe017c6a08f5082e305fc02f805100e601c403a8171037607044298bc11a8230e20b8c05f02fe014480085ed10a605ec77b824f004e1774278807100ee01d45e780c7090611fc18a81710c2d05fe27c817e834701c403a8333179905fe02f805102fe17b430a844913f2096c0d183490585068e85f829f14021614189417f80a201c402f807700ea2f3c429834b1f2105c65f282371795017e028836300de01cc038807500be05bc29e857f10a606445e0825704a613e40d18821022a10fc6d6405f925e01441b184a100e201d42f6863313ea017c3cf82c3220e28dc0ed862d1b623bbc18c8bcc80a30d8c039807700ea025c0bf863300a2184c02f828d04f2317c30a8c2f02120ac441d405180de05fc31982eb011602441b181711702014414684ed06a60e2406442eb80de0d8c048808b05b6)) (q (ReplayFast.packedGroup 6 0xfcc6ca80431a860694635405780da0064038805707e634f202bc0571a86125c038c47f08ea34f402b8d4280df1bb433d82291a8e04fc0a18c3280af34dc036804517f231045ed83ff0469010e001845d018e34dc5ed8479090211fc2398d3f1a9635246a183c101a631ec32b86cd0dbe10cc2b8857304d60d2c19c8d3103563d5402b830b03da009201eca9b13620f8450640298c6a010c05c8043005217cc3b386350ba6017c01e80658c6a0b7416f85bb019213bc317405f89da371c317400980861ebc00e85ed005218d42f985d50c263cdc14a828b0522159c5be801b181a08e41db815307ce0022021c635008617b4014801b00be007473385d30bbe17cc2b3806500de08e43a7406f8bbe17f439e8645059e171424490770125019600185fd0e7a19146648ccd02a605040a68155076e31f460c8bed16e60b3c190819d01ea035478185c5194e0ae42328c1e80bf18d42e981f9042e399c7cd810111d9010e31a80430e8e17b42e98f9b1261010e2f985ed02c617d431a805f008626a44db805b20ee0562021c04300ca288c09789cc80cb0194502805b20ee27ea032c3e1038e2a747338a8a80bf058c02f85a50085017e2d289b680872a843eb83e1142900f61db81450bb100a6021803d0c6a17cc2fa8119076a0ecc07785ed0baa174c79b861305ca39046f882bb058230340e9859b0b2a012400e805f005205d439f90770ad9017e0b1859b004a0fec3048cc68093376c756823a8087010c31a85f30bea04641da85ed0ace30b409d80fc808718d41da81d30c6a17cc2fa83b30bda010c54e89811446081430985670fda3312021c5f50c72241201ec6350be617d408c802507660b3c2f685df007a13a431785a31e062d8201ec5ed007a17d431a85f302322d84012403d8c6a0ed42f985f5023200f40218049004a18e402f8223152a399c543405f8bea18e431a89ab1cce267a024c5f50be62a5c52d89ad0be617b40b184c9173a2822021c11916462a3403289a6807b17d402186390c6a3cdc2f9803d1655010e31a85ed0be6058c79b803d8bda17cc2b3803d1a921b0c6d0403d8bda17cc2b38d490c42127a00fc109007d001e7b790a101323aac07283b68007000c00f803d0dae1c8c39b8601000e010c1cd84ff1af9010e00f82d7000f000c01e87370bfa178c02487dd000600f439b80430bfa178c003807300ea20e442087b31116017c4014049800e1654001803d0e6e17f42f086170a2e3214001803d0e6e17f42ac8003007a347a021c03d0e6e01ba01ec043000e012441c803d00df000c04e85fc809300f436380030bfa178c4018bfb1081010e01e86af0006040c2fe85e30fb900f60218049007a001c3b5857f100d012601e87f3000600f403980750d8e007c1a085c90e821b743d082d9181e13f47804043807a1abc00f807100ea3b1c3e3403d8d8e1abc00f807100ea2fec01e80431d8e1f3a021c03d0d8e001c03781f9009242540214049807a01bc3638bfb009101be3638bfb00061ae418483030212172c2e480a31b0e010a024c2050f4d00f6357807100ea047c01e804903f209f43ed4049807a047c00186af00e201d40118881101e1f6a01ec6b9003e00f40fc83090212047c357807100ea223c3f082750f6d00f6003811f007a4254024843d0d5e01c403a806e8093001c357807100ea233c024888f00df225440787e0807b01bc35c812b000e165c01e802b0052128c5948751087614741e884d708a615442098914807b01bc35c812b023e001c090803d04c20004095803d00de001c13088a8807b0bbc2e58003000e01bc09e807701660b0c07f83af005a2b8c01e813880ef001c037807300ee01d462f8e7f01fe0eba059c00700de10dc84a8139007a00b408980ff01321c9c1ab80b301c104e609c8002827b0bbc2e5800300de2d8c000803d02730224414403d8006001c037802706da147c0fb868f0442185c2d1803c8243047c00f80030d720e4c2fc830502122d8c005411f803e1d0436e86b9000e01bc12d8121067e132c003835b0332007c08f825b03f20c24181810905da203476089df06ca0e640e18ee70279048600f87410dba1ae4003812103f20e8c095c5db05da3562090c0070d72000c08f83030b9617246c38880823f42540fc8309060604241768197023701fc70741039166007a003c0070006007c1c9800f023e180439b86c7113a1e4c0ec811a800f001c00181031d71047e00d800282071c6c39c8050800f047c003861702061cdc3578003003e01c403a8ec718161fa43c981cb1109047e0038617000601d460588aa814f0bdc7d4826906ae183c61f90c8814b143c2fa80c70b7208cc6228d3b0abe4332003c1030e6e1c6436386af0006007c1c9800f00de006c00383870086047c77988fb094a029a003c11f0006007c1c9800f0036040c39b87190d5e01bc003812b014a225477988fb014f128c0fc8b930006007c03b807100ea3b1c3e387e91ba2349a052c1030e6e1c64001801f0726003c2fa807700ea12841c28ef30a0615ec45540078006007c1c9800f00de33f41188233000e128477a865c800f000c00f8393001e17d419380071dde3ffc6d340078006006c00f839300ee01d40038d0b220e341c0a98e55190e0e5468040078006007c1c9800f0616001c05280a700ee01c464483390272) (ReplayFast.packedGroup 6 0x1a12020c429037e168c3588070807b00f4705804109121334300873d0c8a16fc2d187bf01060b5c7f2826d118a08043b1806e807b17d4136803d099a122404186011fca0b5c39e86450b7e168c3df89930b4a2644287812300dd00f6136803d11f5020e2668ff6808314441368ae3007b17d447b803c806309b400580410bea09b4041860116ba1d0427e84890dba1d140188a2f11ee13aa041c4c5099a06f447b803080ef37c443f407180e206b203acd37080634f2036c951095901ae798819280cf34a41d8406395ae223a01ac52300760ff426a842b0ad200d40318faf1251018e26a842b0bda205c319884b00760ff42cf8eb7165202ec06e8a4d045614646fb85b703fe11348438452806b17b440b82e31eee22ec2f6881700de13542918217197200ec01a84b502922daa022cd83091d00ee01e803b008a018c033806b15ea008c2ce835b0d06084c1088bfe80d7019c1ad859d008a072c0358fb90d0604cc00785f5070e3ea4794809a80d7072c490406780d601b40e5806710de053c557406d80d62bd401181f900da17f439b86b900e7386c55d40678b3a006c30087370d72019c2e490b9060607e4751406d810e42e2033c0f30bfa1cdc35c8e1b1215018e01e803b01260114035806315ca2c54590806706b6225c76c87370e821ae436e89390f7a2a547d482f704a601ca033cac316421324188812880c7024c1558063008a01ac33581f900da20e400d80670c021cdc39e87090c8a32447a387d9127901b65538abb098e242a033c06b0cd608340fc82ab0036180439b873d0e3219140338abb0fb2242a033c35b070e32ec7d482f70496094c057893d00e62c62031c06b008a2cf44c6806300ae267a031c4c9134d015e59e833d119501160358f3706be18d402b81f906be011202bc7610cd6225c4bf8a94808b360c00e403b807a015c01d893f0c6a364c58d403b80ae2c2c01e806b008a01b44d88aeb00ce2cbc07880630b9e134c604821b21ea16b401d406d862226c44519095165e08142698f5f02c616b487a881d127d00fe01f864905cd011602b803d00d62cd40338b2f00da0112039c8b10919011657589b105b22d243d48cfb0b4a1c3c36e86a50d7e303c70f819d008901b602b806b019a019e49f81cb163500f602b803116163f1449f4031807a00c4035806d00ae01bc03380f703fa10a40df87610b461ac453e82770496066a033c00b00de019c1e18adc80cf3ee403381f903fa425404140679f721d8485c85fd1e06019c39b85a3131a29d4357819b00e3092c31b4067824e17f41388082806300f4036833900d627cc4f38071140e01bc4ac89fd1f7228242f08f4908be190c39b873d0e82282c35c86a30dba425460781f9033a1d84715830904920ad401880d506e21b3c0334071807a015c153406d80ae01ac038800b00ea01dc011909500de3ee4041806d1416117c504406d83fa01cc0364083935e117c4d6407780ea28345628aeb05ae38b41ce9095166901d60fc8075141a2b145758e1b05ae1af41ce86b30c8a014c59a407580ea279c03783c280eb01d4036c06d154d01d60fc8fe900e7386c35e86450d660e7413f80810b8a12140398ae915ba165422d40739c361ae436b84fd0e8901c602b8b0b13e62b4c036c2d7078500f60358057007a2484049857715e900f6036803d00e201dc2bb807300ea07f44654077803a07e43b08a8680eb1d84481407393aa0c443af4071835e21fa01eca0d136200f43df85a30bde1434562403d807a058c7dc8b1a80db01b450689b1165e0b54273824b201a1a7c814822100e22a6c5b087a9166a16b418b910a80e3139c1258ee9158a0bc419680df166a29440b1406d80da22ec335406d9356281c0fe84290ec2168c3df8a9480d703e451e405780ae18cc0498af510de01ac6f5895109aa12b2035c1590b3634745848a3d13e60f844258a7c80af18cc2688ded0656015c5188a5b12da0b640358a29104e212c50e406b8c6637b452d8ff914b213444b6832b14620b64035901f1dca07e41ad81311b0628747d7800d0741015e268832b0c6637b47fc805700de01c416c8ae715ca037c17882ef00d901be7f48fdf13cd015e268832b0c6637b47fc806f00ae01cc57389e707c2212c53a40739ff218cc6f684d1065601bc02b85ed203e01cc5048b2b02ca2db427385790b462cc412585030c52164c11f84ac80e7134480f8ff90c6637b4195806f00ae3a6c50383e110962a5202bc05712b101be0378071933e18cc6c988ca80df134419586331bda3fe40378b2b15ce081480f8f3f166202fc49d406f89a20cac3198ded1ff201bc57290e1152a209c561835b1b062c52037c0df1d360bc4177901f00db2a9c0988a7480d742f480f8a3080af26ac4d681dd131901161228e1b03c60ad41b883b90459010e01185570d562b8a001c00301da03a46a18043029601146474043800601ac0748c8f01d603b46208bdb1e1a2fe402180830cb619c402b8bf51865015e6a1813f008b13fc6a340439a2a2f6c1368273193e38dc6624003800631045ed806d1ca201146628d3717f2015c6a480431a7a11b4037865b0d2201c46a3813f02a230cc0d48c8f01ea12f40678bbb010607247008d1504da0e4c15282e080e306c427a8c33026e323a021c0571a9201b40228bf91a6e006400b8c4117b6)))) (q (q (ReplayFast.packedGroup 6 0x18d40038015070206d424c801915ed005600381d3000e00241b08015003a0aa47a68039031e05ec0838f8e807304240098639001200a600d8027952a32a452c401d800e0d8431a87470932005600381d3002a001c1b086351f4a3a041da882b003a174c6c9801914ad007631684830c55005600a81d3000d00561bc8365002618e400383610012005404b8c15003617ec39b8a590a0a2af200cc28f00390056003837900120d8409687cc80271efc1be85f5000e002431a84df002600542f78d8d04861efc1be83610c6a31347408df110e203940d940159e6a0df42fa8361001218d46c9887f048600740dd82950321004e003837d0bea0d84004863504860ed2003c009000e00461fe803a800f002400387bf0025001e0088791000e009c34280151e4a173c34380e2802b11dc24940078c6a0024003835f0032004400a85bb150a004a00ac015000e16cc013868500523cc44154029800e0d7c0048635076e0df400940278f5e001a00ac0150c6a001c1af80110f2202c478a8d830d0a394407140198582099a00ac00706be18d402240078012001c009c6391271001e009800706fa2a141978066800f0df43c886350932009c00c8015078e001c22a4015802a024a013c0930f22004454283f5002b0cbc001872e8027002403b4011802218e4004893880230df43df8a510022004c2a9832f0645004e2f9863500121e440098a2b002229441be905119120cbc19d890a802718d43c1810a80233cd45428db7001318d4013835f1b06009c00980150012004431a868516fa173c3ab80b903f5009e0088013001200a431c802711e604247e1866d120a1d3c7044029802600240088499194a313c25081ef0ed9009e60a88f31c22375a009c01509de13b400881d30026009c01c8498804f01ac41540138c6a0054008806103a60d8427680091d020eec0098825079a12640468af6802b002431a8015004e017c05880bd00220054013802900be12640ea80b118220d842cc882b01160a64137405f8052304431a8825102a18bc2e9816907dd00a62208ecf0ac1009e0088635002a0024013862d070202f4342821d0c6a02e400a4027804e017c1af802880bf005400885d30f1e01c2013c0150ba61e3c34285d1001200441c0862300be3ad4303802680bf18d400a86230b86174c3c78685050e160c30940159396031c00480150f5e004479a86390192174c2ef85f3003617ec39b892b0e321b1c3d78635182202d4270842f01821fec1b2805f00ca30bc74c8e808193031c00a87af1e6a18e400886350c5a354449580d918220d9431c8009002220940ea90550212151c55e40c7802a1ebc79a86390022292200ac0110c6a005406385a11b1d031e01c8014816b18d4271882d09ca174c253847d0c5a111c6e78824802b002479a863900221284271816109c210bc05a85a3002a2224548801b0bf61cdc4828943121a1b1c38c82f5201215d205acf350c72004400486350c5e305400d83650bf62414871890c802b128431a80150169009e10c8174802b00241c084e31dc205d401380150ece000205ad0c90c5a16ec2e9805e80130de431a8359001218ac2d180111baa25fc31c8c15018e02d41678f02818f0d641bc8dd5018e136c0a98145095d031e0048898809322fc2b685f314c500be018856c8023313c25085f920ee23ec7eb851b005e223c6f3814d028e04445a0801107020df48228ed10c4a0c02008c88f0a5a3cdc250863500be0ec48758f93050200442b68b7b009100be79b81d111f63f5c01784a11bb63ab40248a8f03f500be47d8fd703a241dc79b8f7d091e07e42508fb31c6e17d40d68621039e00bc26286010e6e1ae44768f1f1c3629b2060cac71e7a2b22051c0a312c902fe52581cb11e902ee2888ae303f2295409340b391ea3f5c52d40af83f213aa053d00d04b9029617785e50ec207e401180c116c5028e6618a16813b313c32e4087809a3eca018c0310a1e17dc17b85dd010e3d2c0518950810f00c42878ae3013a021c018850f0bee0bdc2ee838515c60e1c05280a71c723aec00881790f6a421c278409d8a1e17dc17b85dd013a0e1c0528ebb014d028e1088976806300c428785f700a21cdc35c8ae303f2028c057830306120bb4084838500e602ec339407380a21cdc35c81f900e502be01880510e6e1ae42878ae303f2386c0578f57107902be2878ae3042207e401880510e6e1ae405740a38146072c2878ae3042200c402887370d7207e470d883d015f254428785f7015e1772051c0bb01463d5c05940bb810e143c57185f70b2a16c46d4879c8167021c01880510e6e1ae42878ae303f217dc0518ddb11ee3ab40578fd1005a1fbc118859b0bee23dc6ed8dbf011a143c53284b316ce372442790931f0d028e01880510e6e1ae42878ae303f2386c2fb80a2815f176c1768306810f00c428785f700a21cdc35c8fb9010e2b8c0fc8e1b01470c0c17683851575021e7a086110c1a143c054808715c60bdc7798dc31f8a22445e240318a1e00c40438ae31f7217dc47b8a468063014439e864500621efc2d185bf1eda12242bb88ea8063028c2878ae30bf200c44e088ed06c608443b889511f35028e2fc80310a1e2b8c2fb80a31eae072c3c088f0814723dc4e2409d8b5a165428782f7070e057c7794099842641a40114071842e) (q (ReplayFast.packedGroup 6 0x1cdc35c804500de002c02089e712b2303c1cb836513fa015c00681c3138a382c1818e1b05da27741ae834f04c21a3408782150689010601a804500d601140058035146201044c6406b8016014439e86450e6e1abc029805783f24252025c0450a46002c02581f9008a00343538363015a0ab2025c523006a014439e86450d460114006800b0b32012c02b8a3114b625b42fb851705b240642e282450b461214110858b0ab632dc6cb40578cd600d2025cf63006901160038035963600ec02580350c6a2bac24480450e4601e42e24045801a011450681cb165e297c03889b0808b00ec006804b006a122431a8aeb0c1a297c45182d700ae2cbc29886951c8e14d439181c303f21abc35c87ef0089015e3d885c48097297c562800d00ae2cbc0358a0d0f5e2bac01f81f9009626c201fc03f06cd01ae02b8b2f14be2b14178800d014e403c575874d1669015e5628a5f0076228c00681cb0b3615dc2988a0d0a6a2bac0fc869521ae386a01aca43001900a60de8b5f16c50036035891711e200a448582f100761224006893f099a18040108d270e7a04240fc86450d0a35f45b188dd00ae24e2006c03b0912232c16c8035127200a448580811ade01dc0064081919618cc2f683fd0f0e01ac49d882712060ccc49989e107c634441048d3880f30b644d840778c660ccc08e402980ee01ac4788903005224fc0528068805301dc48188cb001a23c40358917006a18cc49c8d6f12760f8401488dd06ca0d6c082400d80d6245c4658903127a003449d8035172a24e203bc07721c224fa03bc06b122e006c01d84891fe6232a038c20506d101ae3d58007127d01a603485390bf2159c185825f11e60c2c12f89350ebe04247e185f9061601a43af8109208e14e401b83f707c60cdc69e40698616097c03489410616003c3b081f90d0a165c3af81090bf217cc7e1856f0cbd01a6185825f11e50046250806905ee00441e78173108621ec4af4069896637ac03385131151019e1ad82f70bea2e9c7d4405f8ada299202ec255207a1cea025c2d906d21b5c3918b470b8900fe084803e806f00dc049804b1a3a01744928faf006d017601b87ab00ba012c01b80930c66056c424891d00be32947ab8deb16ad017e01b86330126056c490405d806e01742f8805f13e6024c01b88f704062d8c4f7405f8126017401b86330096184c2f8805f145a23ac1ae8a250c761f5c288803b11ee419c51c405f80ba024c01b863302b2012c309805f00ce2a8c1ae891280cf012c196902515b21af428886b30c8a18dc8198fe680bf00dc0ac85f100ce01a4391805f0d720bb47df406983fa00dc31980931fce0c342d1862b06ca3bac54c836b1569019e01b815905ee0e1c02f8c390b463f9a02fc1fd05a61c9439586a10dba35c41b2805e80bb012c01b815900ba274450c8a73012618cc0fe861311fe0d74535832d204a2a0c35e86b3024901760ac804b006e18cc309820700ce0f844f1882700ba2362033c037009618cc3098a2d104e28941ae88ea80bf00dc122822106ed012e049859b1472012c30880930b36183476b8595123a2be41548aab065a0562025c0930b3618443068ed713dd00de049804b006e23ac0e58a38806f024c025803700be072c01180d7003607e41088cf912a22eca02fc03700be024c48e86730212006c0578cf88097017c049803700a21cdc35c806700d2247446c86730212012c1844069855201a401190e5155501a67ab853120ce07e470d8101155d019e4758fd71479017e049803700be014439e86450e6e1abc0e281f902b201967f381571f9d01060fe804080bf019c288805f00ca00dc02887370d7217d457181f906060bb41c289f280cf00dc02f85950a22382c0304065806e017c2ca85111c1626fc030c0990bea2b8c01882110ada1f0c0688a3e80bf144402f85950092299453c405f806e017c0ac8b4b0e7a1d0432286dd181e018427e8d7c80c3017c0ac803716961d0436e820f0a222b8c0fc8761137e0184512405f806e017c288806501ce28b2032c007006d018614f88ea80bf001c5394037948a00dc57d404b83fa03da022c35d032a063c452808102d609fc0fc8344806f249c01b8ab70126072c1c68b0a806f249c04981cb006e056201cc56d010900de43c89fb065a2c44585876315f500a62f48e1f1bba3762013c0070bf220e4005401d944202cc05181271372088c4a540198b2a14442fc856d0a5d00561ae80090ae2001c2fc826d0b320a7c2bf825b0662005487982a11e46159c19b86830b9e2df46828bdb004a0abc0f08251173e011c14b80cb050900561ae80790116024416d816b02ce0c3a009c15500050046099811a8013003c003c0071e6e001c00a84eb0012001c00a8577002619cc04384ab00d100260038511006e005400485f914ca00442b64015801224a40048015000e008c7568361022e012a00ac63500260054154822506f23f2c00482391b720b9200ac0070046004c31a83790c563f2c78c8359001217e40bb8be90cea37142ed8037168a376c258856c8027006c2e8800700121d4c571810903f233e44788577148d001e0048635000e0d840098639002a030c0628381039a006400e85f30e8e006c2dd80270c5e04240dd818e803b004c31c8007002a07340048361018a02c405b88150376063c08480288033) (ReplayFast.packedGroup 6 0x9c00480510e6e1b1c35c8007003a00042fc8035003628cc01c8aa9003e008201cc04b15bd006e00d80510e821b7460784fd1fe500d600380011232091c1e14027800e17e400580090bea00bc01188f70019007600e803500720aa40138009007a22f200ec0270072144400e803b00050076013909503f214442ca80390152079400e803b85ee17d4012c385001900760138035000e17e419b855500860094052801c806b009c01c803b006a0032020c839000500ee01c80270bf20024008800c804f00044d080390bf2001c0238041004e012c0054039800200e44d080390002001c4c7803b009a26142fc8047006e133419e800a807700ec01cc04d0072014439b86b90052230a027c101001900e601c802303f2013402887370d72386c4c140398bf2011c01c404d809a25a4023802f00050136000896e805f011c2fc802e8077000446640299c3607e401480228067128425185d70b3201f4144400f8b320a6c05082a08003001c000800f0eb100b62208032801f014439b86b900ae0d8c0078001005a1dc41568abf00761f5a016c00f0002141c028804d005a3f5c523402d8e6a1cdc293802c809b3f5c55d402d8e6e1ae401d8ab8801f0004016800f00a21cdc384804d1e7e07e434281d900ae0004016835b00a2013439b87091e7e07e4027855d162d013e342800f1e960bdc2fb804f05921772027c9770d0a3d2c1ad85eb0f8612d4048804f02a20652026c001005a014439b87d700e2268a016c057107203ea000c089009a0bdc02b835b1e9601a40238037005a167c29185f90cd607e4000805517e60a8c730809504ae1f0c03684ad0296016477a893d029a24b4031405980ae167c1ad82a3012a398412b806d1e9622a202ac08900ae0134023859f06b601541418fa880ab116422d847121d5000604480510e6e1c642838057005a19ac0fc85090b3e013417b835b1e9601a402380370a4617e402a805908b202547d482570f860004256814b02220534243881f00c7159403a40598b3e10bc2278f711d61015602b835b0b3e114c22d842f012a023c758806704960d546dd89df178a12ca026c047006e00b402887350df61cdc38c86b90e12015c136800d07a619ac0fc820d009a141c284806b111e018c2e6801b021210bc18285c905e60b4402a8059098620fa035c0510e6e00b400686b92165013602887370d7200b4026803b9c3a042401d404d80ae014439b86b90d8e00b4034866b121e007c02640698a46015c034800d00d63d0c04a821a80db415c000406980ae182c01d802d00d2014439b86b90212348470e8205118501a602b80070d4d019e2cf902f0d3610d404f404d840a261a016c08900ae148c0348007009a019c016800c80cf3cc40fa402d80ae01ac21e8067005a12a4852406b84b23bfa026c00700d2014439b870900ae167c2918363012e1a9c1a6850300ba32dc1bf8e87009a38f2034c0690fae014402b859f0e6e1c240ef81f90e32011c00d80371fee0b3c14d82a30496023c758842f1cbe125c3a1800c80d3022402887370e121f5c0ef81f90e32015c28385090c1e0d6c0068ca50bea223c2508de7013a1e7c17c81f7029a04d484b402d80a201a439e86450b3e00b404a800d087a240422b85d7090a35a46654069994a0032033c83900af001c14e4053801a3f5c4a2402194922c7455e801b004204244478b1480970d6c2fa83871f52095c0068f4b05ee379c1a883850a8a1e04823852080933d2c2fa8067070e14c404d40119e960044033402f805e074201cc003006200e200fce1b1c3a07e400f4045808a184a023d0770019011630c85dc805743c444482648007011402480470012000c10a80411c16011c3e1806d029612ca001c009008a079c0208515005601242ca81ad00061fd41264003809201140f485f90942000c2a1856c809301042fc804b0b36074402480088097123c00380410bf200dc0078337168a1a2c1f888c0808b01040118e9501b614da021c979024e2532020c0fb002b001c00a804114ed00560218a1f006e00544eb84cd05ae3fda00ac4cd120a0054538833d1511010e003804180d200fe08b803b911e0032001c0070bf20cdc0014035833201fa006c0351f5e003201ac041006a0034021804506c61674341803f001e00ec1fe853100c101060258043006a00fc02887370e321c2400687d7008229640fc85070a12291a025c043006a011401f80510e6e1c64384800d00962b94574836f15b9012e01a803b0096020c16c89aa809700d4021800d00a21cf4322866b167a07e43ec899e8087011401d806f010600d2020c1df14b100fe01a803f0082010c4be80a512d9010e01a8041007e01140218a7516961cdc35c8045006a00345188fa713ce072c14f802303f201aa021c035008200fc006804303f2012c2f28761024e38ac4e282210446072c0ae8a5a8097003401a804303f228740df86b10e4a014c4ea81cb150d010601a803f01f600fc02289ab00162a5401a8b4b0e821b7439a86c10e6e1b1c2f2804515ca15c413680411586191c1494041801a005401a403f801a0114020804b006a01443a086dd0e6e1ae402b8ae51356296416c839706ca216c5618e1b03f200fc58a4057801a010414f805680d701145188e1b154d015e00681cb148e00d40398022808300d402887410dba))) (q (q (ReplayFast.packedGroup 4 0x4004802f0e060432001c001000a3f140014005800200142eb8f9a800b00041b180090b32003c00c8005022a02440cf805d005a0b2a007cf9f000100160048001000e0d8c056801b003e00542fc856d0bea16646c8801d0026045c0028e4f03ca176c01983291dcd00161b18599001e08bc12082830009007e2cc85f90a22018200cc01900373f1400040198012001c00a85f900820064005400180021a140fc804f0035000602380150bf215b400481a70012007c2cc85f9002a1274023856b000200740038915008e00dc12389cf0912348c87c8d648037002400a85f90042144400d88ec80430004479401f802a00242fc8007001642540fc801d003e06fc39286b100ca144400d88da803f17e4003800b002a002400f8a350176272200fc5f9000e002c004909503f200747a487370e7a1abc322806511a5006e023805e802b006c000801f008e005200fc01f00420bec17c85db00360024000892b162a008c76e8a6e8047006c2fc84990015008600485170bee009200fc047003600242fc856f0341006e018800301520022008c04700050026004801d004e006c0178011004607e40048031001a04043eb82e9017d00460138009003600c42fc802f0046007c10882f706b600444b08048803f014439b86b9000e2a940148a2e8037) (ReplayFast.packedGroup 3 0xbc4008401f8be623dc74a400d8036003c004800b0f1a001400984a104162c9c36c8725201e0bb4759802b1d12003200dc0090016007c00d8010803f00742f984a1013a0bf47cb401d8b3e011c21c8e491daa023c6cc902e803700240058339194a004c178878d000a17cc00a801b1d2a2d6c000401b8942313c6d5865c8003000402940198002058a00ac00111a1004e00088f880230004488400f8002238a006c0011235002e000893e801300044984007800224da002c001007e2522001c4a10019000600485f9000e000c00885f50002002c2ca851115c600bc6ed8e3711ee0932000c003000e17e400580110032)) (q (ReplayFast.packedGroup 2 0x601f800d0032002c0078001001201ec0028047006e016c003400f801a0064009800b0012003c00b8011186e005200bc01d0b3e1284396835b013a005c17e82570d36089c02281eb1d05003e00680190026002c007820b1dca1c3c35f80ab06110036009800900161e34002801b001e007c000800d201e) (ReplayFast.packedGroup 0 0x309aa0002001c0030959))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24370 : (runProg 6 (evenMask 217) (s24370,get4 s24370 0) p24370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h54 h56 h64 h76 h84 h90 h98 h106 h107 h110 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2362 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4278 u90 90) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R (R Z5277 u45 45) u107 107),Z877,Z877⟩,⟨Z1820,Z7153,Z1820,Z1820⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z247,(R Z4531 u38 38),Z247,Z247⟩,⟨Z1103,Z5449,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z7416,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3430⟩,⟨⟨(R u65 Z424 65),(R (R Z4955 u14 14) u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u90 90),(R Z5675 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u48 Z2479 48) u64 64),Z7637,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3756⟩,⟨⟨Z681,(R Z5100 u84 84),Z681,Z681⟩,⟨(R u127 Z1589 127),Z6824,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2751,(R (R Z4080 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4334 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5322 u90 90),Z917,Z917⟩,⟨Z1863,(R Z7225 u52 52),Z1863,Z1863⟩,(R u127 Z3254 127)⟩,⟨⟨(R u7 Z305 7),(R Z4643 u45 45),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1127,Z5504,Z1127,Z1127⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7490,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3510⟩,⟨⟨(R Z514 u12 12),(R (R Z4994 u14 14) u45 45),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1376,(R (R Z5790 u45 45) u107 107),Z1376,Z1376⟩,⟨Z2556,Z7715,Z2556,Z2556⟩,Z3826⟩,⟨⟨(R u7 Z716 7),(R (R Z5142 u38 38) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,(R Z6847 u28 28),Z1637,Z1637⟩,(R Z2821 u120 120),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4387 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,(R Z5358 u90 90),Z976,Z976⟩,⟨Z1911,Z7283,Z1911,Z1911⟩,Z3326⟩,⟨⟨(R u71 Z329 71),(R (R Z4906 u14 14) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5553 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,(R Z7526 u28 28),Z2212,Z2212⟩,Z3572⟩,⟨⟨(R u76 Z582 76),(R Z5042 u14 14),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6726,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2638 u52 52),(R Z7759 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3864⟩,⟨⟨(R u71 Z751 71),(R (R Z5197 u38 38) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z6920,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z4174 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4455,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,(R Z5403 u90 90),Z1067,Z1067⟩,⟨(R u7 Z1984 7),Z7338,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3380⟩,⟨⟨(R u71 Z361 71),(R Z4933 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1229 u84 84),(R Z5604 u38 38),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7588 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3632⟩,⟨⟨Z599,(R Z5071 u84 84),Z599,Z599⟩,⟨(R u126 Z1542 126),(R Z6783 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2700,Z7823,Z2700,Z2700⟩,(R (R Z4052 u14 14) u84 84)⟩,⟨⟨(R u1 Z823 1),Z5231,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,Z7016,Z1770,Z1770⟩,(R u57 Z3020 57),(R Z4223 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4291 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z881,(R Z5287 u45 45),Z881,Z881⟩,⟨Z1827,Z7189,Z1827,Z1827⟩,(R Z3119 u122 122)⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4598 u107 107),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1108,(R Z5458 u38 38),Z1108,Z1108⟩,⟨(R u56 (R u48 Z2047 48) 56),Z7437,(R u56 (R u48 Z2047 48) 56),(R u56 (R u48 Z2047 48) 56)⟩,Z3447⟩,⟨⟨Z440,(R Z4962 u14 14),Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5682 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2515 57),Z7673,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3776⟩,⟨⟨Z692,(R Z5115 u84 84),Z692,Z692⟩,⟨(R u127 Z1594 127),Z6832,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2761,(R Z4098 u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4347,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R (R Z5332 u45 45) u90 90),Z940,Z940⟩,⟨(R Z1868 u98 98),(R Z7246 u52 52),(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u7 Z316 7),Z4678,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),Z5515,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z7501,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3521⟩,⟨⟨Z519,(R (R (R Z5004 u14 14) u38 38) u45 45),Z519,Z519⟩,⟨Z1391,(R Z5803 u107 107),Z1391,Z1391⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7724,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u7 Z723 7),(R (R Z5163 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1643,Z6864,Z1643,Z1643⟩,(R u56 Z2831 56),(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4403,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5367 u38 38) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1921,Z7295,Z1921,Z1921⟩,Z3341⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),Z5573,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2248 48),(R Z7537 u52 52),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3593⟩,⟨⟨(R u76 Z586 76),(R Z5052 u14 14),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1485,Z6743,Z1485,Z1485⟩,⟨Z2645,(R (R Z7766 u28 28) u52 52),Z2645,Z2645⟩,Z3881⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5203 u90 90),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u65 Z1700 65),(R Z6961 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2941 57),Z4194⟩⟩,⟨⟨⟨Z164,(R Z4478 u107 107),Z164,Z164⟩,⟨Z1074,(R Z5413 u90 90),Z1074,Z1074⟩,⟨(R u7 Z1992 7),(R Z7356 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3386⟩,⟨⟨(R u71 Z365 71),(R (R Z4939 u14 14) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5628 u45 45),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2401,(R Z7592 u28 28),Z2401,Z2401⟩,Z3642⟩,⟨⟨Z629,(R (R (R Z5077 u38 38) u84 84) u90 90),Z629,Z629⟩,⟨Z1555,Z6789,Z1555,Z1555⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7828 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R Z4058 u14 14) u90 90)⟩,⟨⟨(R u65 Z845 65),Z5241,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R Z7045 u98 98),Z1787,Z1787⟩,(R u57 Z3033 57),Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4306 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,Z5301,Z897,Z897⟩,⟨Z1836,Z7203,Z1836,Z1836⟩,(R u126 Z3208 126)⟩,⟨⟨Z290,(R Z4614 u107 107),Z290,Z290⟩,⟨Z1115,(R Z5476 u107 107),Z1115,Z1115⟩,⟨(R Z2078 u112 112),(R Z7461 u98 98),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3471⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4977 u14 14),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R Z1363 u28 28),Z5703,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2538 121),(R Z7690 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3784⟩,⟨⟨(R Z702 u110 110),(R Z5122 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1600,Z6838,Z1600,Z1600⟩,(R Z2770 u125 125),(R Z4106 u14 14)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4362,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R (R Z5344 u45 45) u90 90),Z958,Z958⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z7250 u28 28),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z320 71),Z4688,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),Z5526,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R Z7514 u98 98),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,Z3530⟩,⟨⟨(R u76 Z574 76),(R (R Z5010 u14 14) u38 38),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1427,(R Z5828 u45 45),Z1427,Z1427⟩,⟨(R Z2608 u122 122),(R (R Z7739 u28 28) u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3837⟩,⟨⟨(R u71 Z736 71),(R (R Z5170 u45 45) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1653,Z6874,Z1653,Z1653⟩,Z2864,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨Z88,Z4415,Z88,Z88⟩,⟨Z1046,(R (R (R Z5382 u45 45) u90 90) u107 107),Z1046,Z1046⟩,⟨Z1960,Z7314,Z1960,Z1960⟩,Z3355⟩,⟨⟨(R u7 Z337 7),(R (R Z4919 u14 14) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1191 56),(R Z5589 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u106 Z2282 106),(R Z7578 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3610⟩,⟨⟨(R u76 Z590 76),(R Z5060 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1496 u125 125),Z6753,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2656,Z7787,Z2656,Z2656⟩,Z3915⟩,⟨⟨(R u76 Z795 76),Z5210,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1706 u98 98),Z6986,(R Z1706 u98 98),(R Z1706 u98 98)⟩,(R u121 Z2955 121),Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4490,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5425,Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z7385,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3415⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),Z5648,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7596 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3651⟩,⟨⟨Z641,(R (R Z5083 u84 84) u90 90),Z641,Z641⟩,⟨(R Z1579 u63 63),Z6801,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2719,(R Z7849 u52 52),Z2719,Z2719⟩,(R Z4064 u14 14)⟩,⟨⟨(R u65 Z853 65),(R Z5249 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R Z7097 u28 28),Z1797,Z1797⟩,(R u121 Z3048 121),(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z5315 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1852,(R Z7213 u52 52),Z1852,Z1852⟩,(R u127 Z3244 127)⟩,⟨⟨Z294,(R Z4631 u45 45),Z294,Z294⟩,⟨Z1123,(R Z5484 u45 45),Z1123,Z1123⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7481 u52 52),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3500⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4985 u14 14),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1368,(R (R Z5728 u38 38) u45 45),Z1368,Z1368⟩,⟨(R u121 Z2547 121),(R Z7703 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3803⟩,⟨⟨(R u7 Z707 7),(R (R Z5129 u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6843 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 Z2807 126),(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4378 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z5352 u38 38) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,Z7273,Z1902,Z1902⟩,Z3317⟩,⟨⟨(R u71 Z325 71),Z4704,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R (R Z5533 u38 38) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z7518,Z2196,Z2196⟩,Z3564⟩,⟨⟨(R u76 Z578 76),(R (R Z5030 u14 14) u45 45),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1447,Z5858,Z1447,Z1447⟩,⟨Z2613,(R Z7749 u28 28),Z2613,Z2613⟩,Z3860⟩,⟨⟨(R u71 Z745 71),(R Z5193 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1657,Z6878,Z1657,Z1657⟩,(R u127 Z2869 127),(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4435 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,(R (R Z5391 u45 45) u90 90),Z1056,Z1056⟩,⟨(R (R Z1975 u98 98) u110 110),Z7332,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,Z3373⟩,⟨⟨(R u7 Z341 7),(R Z4925 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 Z1200 56),Z5594,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2332,Z7584,Z2332,Z2332⟩,Z3616⟩,⟨⟨(R u76 Z594 76),(R (R Z5065 u45 45) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1530 126),Z6761,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2663,(R (R Z7801 u52 52) u98 98),Z2663,Z2663⟩,(R Z3939 u107 107)⟩,⟨⟨(R Z808 u112 112),Z5223,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1735 u38 38),(R Z6995 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2962 121),Z4208⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4508,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1099 u54 54),(R Z5443 u38 38),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2016 71),(R Z7401 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3424⟩,⟨⟨(R u1 Z396 1),(R (R Z4950 u14 14) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),(R Z5659 u38 38),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 (R u46 Z2465 46) 48),Z7615,(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩,Z3670⟩,⟨⟨Z649,(R Z5089 u84 84),Z649,Z649⟩,⟨(R u127 Z1583 127),(R Z6810 u98 98),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2743 u54 54) u61 61),(R Z4074 u14 14)⟩,⟨⟨Z864,Z5254,Z864,Z864⟩,⟨(R Z1816 u107 107),(R (R Z7135 u28 28) u52 52),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3071,(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4279 u90 90) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,(R Z5279 u107 107),Z878,Z878⟩,⟨Z1822,Z7154,Z1822,Z1822⟩,Z3102⟩,⟨⟨(R Z268 u14 14),(R Z4535 u38 38),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1105,Z5450,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z7418,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3441⟩,⟨⟨(R u65 Z428 65),(R (R Z4958 u14 14) u45 45),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5676 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2507,(R Z7641 u52 52),Z2507,Z2507⟩,Z3762⟩,⟨⟨Z683,(R (R Z5104 u38 38) u84 84),Z683,Z683⟩,⟨Z1590,(R Z6829 u28 28),Z1590,Z1590⟩,Z2755,(R (R Z4090 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4335 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z5325 u90 90),Z926,Z926⟩,⟨Z1864,(R Z7240 u98 98),Z1864,Z1864⟩,(R u127 Z3255 127)⟩,⟨⟨(R u7 Z306 7),(R Z4644 u45 45),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1128,Z5509,Z1128,Z1128⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7491 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3512⟩,⟨⟨(R Z515 u12 12),(R Z4996 u14 14),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1388,(R (R Z5791 u45 45) u107 107),Z1388,Z1388⟩,⟨Z2560,(R Z7716 u52 52),Z2560,Z2560⟩,Z3827⟩,⟨⟨(R u7 Z719 7),(R (R Z5144 u38 38) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,Z6851,Z1638,Z1638⟩,Z2825,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4398,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R Z5359 u90 90),Z982,Z982⟩,⟨Z1914,Z7284,Z1914,Z1914⟩,Z3333⟩,⟨⟨(R u71 Z330 71),(R (R Z4907 u14 14) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5560 u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,(R Z7528 u28 28),Z2213,Z2213⟩,Z3579⟩,⟨⟨(R u76 Z583 76),(R Z5043 u14 14),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1473 u61 61),Z6737,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2640,(R (R Z7761 u28 28) u52 52),Z2640,Z2640⟩,Z3866⟩,⟨⟨Z758,(R (R Z5199 u90 90) u107 107),Z758,Z758⟩,⟨(R u1 Z1668 1),Z6926,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z141,Z4462,Z141,Z141⟩,⟨Z1070,(R Z5404 u90 90),Z1070,Z1070⟩,⟨(R u7 Z1986 7),Z7340,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3382⟩,⟨⟨(R u71 Z362 71),(R Z4935 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5621 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7589 u28 28) u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3633⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5074 u84 84) u90 90),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u126 Z1546 126),(R Z6785 u98 98),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2706,Z7824,Z2706,Z2706⟩,(R Z4054 u14 14)⟩,⟨⟨(R u1 Z825 1),Z5235,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1773,Z7024,Z1773,Z1773⟩,(R u57 Z3021 57),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4294 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R Z5288 u45 45),Z882,Z882⟩,⟨Z1829,Z7195,Z1829,Z1829⟩,(R Z3120 u122 122)⟩,⟨⟨Z287,(R Z4599 u107 107),Z287,Z287⟩,⟨Z1109,(R Z5462 u38 38),Z1109,Z1109⟩,⟨Z2057,(R Z7442 u52 52),Z2057,Z2057⟩,Z3465⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4971 u14 14) u45 45),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1341,(R Z5685 u45 45),Z1341,Z1341⟩,⟨(R u57 Z2516 57),Z7674,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3778⟩,⟨⟨Z695,(R (R Z5116 u38 38) u84 84),Z695,Z695⟩,⟨(R u127 Z1595 127),Z6834,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2766 u125 125),(R Z4100 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4350,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,(R Z5334 u90 90),Z941,Z941⟩,⟨Z1869,Z7247,Z1869,Z1869⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u7 Z317 7),Z4679,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5521 u38 38),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2166 106),Z7503,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3524⟩,⟨⟨(R u76 Z522 76),(R (R Z5006 u14 14) u38 38),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1392,(R Z5823 u45 45),Z1392,Z1392⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7727,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3832⟩,⟨⟨(R u7 Z725 7),(R (R Z5166 u45 45) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z6865,Z1649,Z1649⟩,(R u56 Z2832 56),(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4406,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5368 u38 38) u90 90),Z1023,Z1023⟩,⟨Z1922,Z7301,Z1922,Z1922⟩,Z3351⟩,⟨⟨Z334,(R (R (R Z4913 u14 14) u45 45) u84 84),Z334,Z334⟩,⟨(R u71 Z1174 71),Z5579,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2250,Z7561,Z2250,Z2250⟩,Z3594⟩,⟨⟨(R u76 Z587 76),(R (R Z5057 u84 84) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1487,Z6744,Z1487,Z1487⟩,⟨Z2646,(R (R Z7768 u28 28) u52 52),Z2646,Z2646⟩,(R Z3899 u14 14)⟩,⟨⟨(R u76 Z785 76),(R Z5204 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1701 65),Z6965,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2946 57),Z4195⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4480 u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1075,Z5419,Z1075,Z1075⟩,⟨(R u7 Z1993 7),(R (R Z7360 u28 28) u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3388⟩,⟨⟨(R u71 Z366 71),(R (R Z4940 u14 14) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5630 u45 45),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u48 Z2406 48),(R Z7593 u28 28),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3644⟩,⟨⟨Z631,(R (R (R Z5079 u84 84) u90 90) u107 107),Z631,Z631⟩,⟨Z1556,Z6795,Z1556,Z1556⟩,⟨(R Z2716 u84 84),Z7843,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R Z4059 u14 14) u90 90)⟩,⟨⟨(R u65 Z847 65),Z5243,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z7084,Z1788,Z1788⟩,(R u57 Z3034 57),Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4307 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,Z5305,Z909,Z909⟩,⟨Z1849,Z7204,Z1849,Z1849⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z291,(R Z4626 u45 45),Z291,Z291⟩,⟨Z1118,(R Z5477 u107 107),Z1118,Z1118⟩,⟨(R Z2079 u120 120),(R Z7463 u98 98),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3493⟩,⟨⟨(R u106 Z473 106),(R Z4979 u14 14),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1364 u28 28),(R (R (R Z5717 u38 38) u45 45) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2541 121),(R Z7692 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3787⟩,⟨⟨(R Z703 u110 110),(R Z5123 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1606,(R Z6839 u28 28),Z1606,Z1606⟩,(R Z2771 u125 125),(R Z4107 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4363,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R Z5346 u90 90),Z961,Z961⟩,⟨(R Z1897 u45 45),(R (R Z7255 u28 28) u52 52),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 Z321 71),Z4695,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z5527,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),Z7515,(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,Z3531⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5021 u14 14) u45 45) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1430 76),(R Z5830 u45 45),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2610 u98 98) u122 122),(R (R Z7741 u28 28) u98 98),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3854⟩,⟨⟨(R u71 Z739 71),(R Z5178 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1654,Z6875,Z1654,Z1654⟩,(R u127 Z2865 127),(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4422,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R (R Z5384 u90 90) u107 107),Z1051,Z1051⟩,⟨(R (R Z1971 u98 98) u110 110),Z7320,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,Z3357⟩,⟨⟨(R u7 Z338 7),(R (R Z4921 u14 14) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,(R Z5590 u45 45),Z1193,Z1193⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z7580 u98 98),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3613⟩,⟨⟨(R u76 Z591 76),(R Z5061 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1497 u125 125),(R Z6756 u98 98),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2658,(R Z7792 u52 52),Z2658,Z2658⟩,Z3919⟩,⟨⟨(R u76 Z796 76),(R Z5213 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1715,(R Z6990 u52 52),Z1715,Z1715⟩,(R u121 Z2956 121),Z4205⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4492,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5431,Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R Z7386 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3417⟩,⟨⟨(R u71 Z370 71),(R (R Z4946 u14 14) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R (R Z5654 u38 38) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 Z2459 48),(R Z7607 u98 98),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3661⟩,⟨⟨Z644,(R (R Z5084 u84 84) u90 90),Z644,Z644⟩,⟨Z1580,(R Z6804 u52 52),Z1580,Z1580⟩,Z2735,(R Z4066 u14 14)⟩,⟨⟨(R u65 Z854 65),(R Z5250 u45 45),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u107 107),(R Z7099 u98 98),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5318 u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1854,Z7216,Z1854,Z1854⟩,(R u127 Z3245 127)⟩,⟨⟨Z295,(R Z4634 u45 45),Z295,Z295⟩,⟨Z1124,(R Z5486 u45 45),Z1124,Z1124⟩,⟨Z2083,(R Z7484 u52 52),Z2083,Z2083⟩,Z3501⟩,⟨⟨(R u106 Z484 106),(R Z4989 u14 14),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1372,(R (R Z5730 u38 38) u45 45),Z1372,Z1372⟩,⟨(R u121 Z2548 121),(R Z7705 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3805⟩,⟨⟨(R u7 Z710 7),(R (R Z5130 u45 45) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6844 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 Z2815 126),(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4379 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R (R Z5354 u90 90) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1903,Z7274,Z1903,Z1903⟩,Z3319⟩,⟨⟨(R u71 Z326 71),Z4714,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R Z5534 u38 38) u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z7519,Z2198,Z2198⟩,Z3566⟩,⟨⟨(R u76 Z579 76),(R (R Z5031 u14 14) u45 45),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1461,Z5864,Z1461,Z1461⟩,⟨Z2632,(R Z7750 u28 28),Z2632,Z2632⟩,Z3861⟩,⟨⟨(R u71 Z746 71),(R Z5194 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1658,(R Z6879 u52 52),Z1658,Z1658⟩,(R Z2874 u120 120),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4438 u45 45),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1058,(R (R Z5392 u45 45) u90 90),Z1058,Z1058⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z7333 u28 28),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,Z3375⟩,⟨⟨(R u7 Z342 7),(R (R Z4926 u14 14) u38 38),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1202 56),Z5596,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2334,Z7585,Z2334,Z2334⟩,Z3617⟩,⟨⟨(R u76 Z596 76),(R Z5067 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1535 126),Z6767,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2665,(R Z7808 u98 98),Z2665,Z2665⟩,Z3955⟩,⟨⟨Z811,(R Z5224 u38 38),Z811,Z811⟩,⟨(R Z1736 u42 42),(R (R Z6999 u28 28) u52 52),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u121 Z2963 121),(R Z4211 u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4522 u38 38) u45 45),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5445 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z7404,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3425⟩,⟨⟨(R u1 Z398 1),(R Z4952 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5661 u38 38),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 (R u46 Z2467 46) 48),Z7623,(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩,Z3716⟩,⟨⟨Z651,(R Z5090 u84 84),Z651,Z651⟩,⟨Z1585,Z6811,Z1585,Z1585⟩,(R (R Z2744 u54 54) u61 61),(R Z4075 u14 14)⟩,⟨⟨Z873,Z5256,Z873,Z873⟩,⟨(R Z1817 u107 107),(R Z7145 u98 98),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4282 u45 45) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z879,(R Z5283 u107 107),Z879,Z879⟩,⟨Z1823,Z7163,Z1823,Z1823⟩,Z3117⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4539 u38 38),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1106,Z5452,Z1106,Z1106⟩,⟨Z2030,Z7423,Z2030,Z2030⟩,Z3443⟩,⟨⟨(R u65 Z430 65),(R Z4960 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5678 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),(R (R Z7650 u28 28) u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩,⟨⟨Z684,(R Z5109 u84 84),Z684,Z684⟩,⟨Z1591,Z6830,Z1591,Z1591⟩,Z2757,(R (R Z4091 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4338 u45 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R Z5328 u90 90),Z932,Z932⟩,⟨(R Z1866 u98 98),Z7241,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u7 Z308 7),Z4674,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R Z5510 u38 38),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7494,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3515⟩,⟨⟨(R Z517 u12 12),(R Z4997 u14 14),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1389,(R (R Z5792 u45 45) u107 107),Z1389,Z1389⟩,⟨Z2570,Z7717,Z2570,Z2570⟩,Z3828⟩,⟨⟨(R u7 Z720 7),(R (R Z5146 u38 38) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R Z6858 u98 98),Z1640,Z1640⟩,(R u56 Z2826 56),(R Z4134 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4399,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5361 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1919,Z7287,Z1919,Z1919⟩,Z3335⟩,⟨⟨(R u71 Z331 71),(R (R Z4908 u14 14) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z5564 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,(R (R Z7529 u28 28) u52 52),Z2242,Z2242⟩,Z3589⟩,⟨⟨(R u76 Z584 76),(R Z5045 u14 14),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1475,(R Z6740 u98 98),Z1475,Z1475⟩,⟨Z2643,(R Z7763 u28 28),Z2643,Z2643⟩,Z3868⟩,⟨⟨(R u48 Z768 48),(R (R Z5200 u45 45) u90 90),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u1 Z1672 1),Z6939,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4463,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1072,(R Z5406 u90 90),Z1072,Z1072⟩,⟨(R u7 Z1987 7),Z7342,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3384⟩,⟨⟨(R u71 Z363 71),(R (R Z4937 u14 14) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5626 u45 45),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7590 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3635⟩,⟨⟨(R Z625 u45 45),(R (R Z5075 u84 84) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1553,Z6786,Z1553,Z1553⟩,⟨(R Z2713 u120 120),(R Z7825 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4055 u14 14)⟩,⟨⟨(R u65 Z840 65),(R Z5238 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,Z7026,Z1779,Z1779⟩,(R u57 Z3022 57),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4295 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,(R Z5290 u45 45),Z884,Z884⟩,⟨Z1831,(R Z7200 u52 52),Z1831,Z1831⟩,(R u126 Z3201 126)⟩,⟨⟨Z288,(R Z4602 u107 107),Z288,Z288⟩,⟨Z1112,(R (R Z5473 u45 45) u107 107),Z1112,Z1112⟩,⟨Z2069,(R Z7446 u28 28),Z2069,Z2069⟩,Z3469⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R Z4973 u14 14),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1358,Z5696,Z1358,Z1358⟩,⟨(R u57 Z2518 57),(R Z7683 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨(R Z700 u110 110),(R (R Z5119 u45 45) u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1597 127),Z6836,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R Z2767 u125 125),(R Z4102 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4354,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z5340 u90 90),Z943,Z943⟩,⟨(R Z1870 u98 98),(R Z7248 u28 28),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u71 Z318 71),Z4686,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5523 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R Z7512 u28 28),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,Z3527⟩,⟨⟨(R Z545 u107 107),(R (R Z5007 u14 14) u38 38),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1393,(R Z5824 u45 45),Z1393,Z1393⟩,⟨Z2599,(R Z7728 u52 52),Z2599,Z2599⟩,Z3833⟩,⟨⟨Z728,(R (R Z5167 u45 45) u84 84),Z728,Z728⟩,⟨Z1650,Z6866,Z1650,Z1650⟩,(R u127 Z2862 127),(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4407,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R (R Z5369 u38 38) u90 90),Z1032,Z1032⟩,⟨Z1923,Z7308,Z1923,Z1923⟩,Z3352⟩,⟨⟨(R u7 Z335 7),(R (R Z4915 u14 14) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5582,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2259 48),(R Z7562 u52 52),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3606⟩,⟨⟨(R u76 Z588 76),(R Z5058 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1490,Z6749,Z1490,Z1490⟩,⟨Z2647,Z7777,Z2647,Z2647⟩,(R Z3903 u84 84)⟩,⟨⟨Z787,(R Z5206 u90 90),Z787,Z787⟩,⟨(R u65 Z1703 65),(R Z6972 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2947 57),Z4198⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4482 u45 45),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1076,(R Z5420 u38 38),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z7364,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3412⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4941 u14 14) u38 38) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5639,Z1235,Z1235⟩,⟨(R u127 Z2441 127),(R Z7594 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3645⟩,⟨⟨Z632,(R (R (R Z5080 u45 45) u84 84) u90 90),Z632,Z632⟩,⟨Z1558,(R Z6796 u28 28),Z1558,Z1558⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7844 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R Z4060 u14 14) u90 90)⟩,⟨⟨(R u65 Z849 65),Z5245,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z7093 u52 52),Z1790,Z1790⟩,(R u127 (R u121 Z3045 121) 127),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4314,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5308,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,(R Z7205 u28 28),Z1850,Z1850⟩,(R u127 Z3242 127)⟩,⟨⟨Z292,(R Z4627 u45 45),Z292,Z292⟩,⟨Z1119,(R Z5482 u45 45),Z1119,Z1119⟩,⟨(R (R Z2080 u112 112) u120 120),Z7470,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3495⟩,⟨⟨(R u76 Z477 76),(R (R Z4980 u14 14) u38 38),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1365 u28 28),(R (R Z5726 u38 38) u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2542 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨(R Z704 u110 110),(R Z5125 u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1614,(R (R Z6840 u28 28) u98 98),Z1614,Z1614⟩,(R u126 Z2803 126),(R Z4108 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4371,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z5347 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1899,(R Z7267 u98 98),Z1899,Z1899⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 Z322 71),Z4702,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z5528,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z7516,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,Z3534⟩,⟨⟨(R u76 Z576 76),(R (R Z5023 u14 14) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1439 76),(R Z5833 u45 45),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2611 u98 98) u122 122),(R (R Z7743 u28 28) u98 98),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3858⟩,⟨⟨(R u71 Z740 71),(R Z5181 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1655,(R Z6876 u52 52),Z1655,Z1655⟩,(R u127 Z2866 127),(R (R Z4158 u45 45) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4427 u38 38),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,(R (R Z5385 u90 90) u107 107),Z1053,Z1053⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z7322 u28 28),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,Z3359⟩,⟨⟨(R u7 Z339 7),(R Z4922 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1195 56),Z5592,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z7581,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3614⟩,⟨⟨(R u76 Z592 76),(R (R Z5062 u38 38) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1498 u125 125),Z6757,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2660,(R Z7798 u98 98),Z2660,Z2660⟩,Z3923⟩,⟨⟨Z798,(R Z5214 u45 45),Z798,Z798⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6992 u28 28),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u121 Z2957 121),Z4206⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4494,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5435 u45 45),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2012 71),(R Z7393 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3418⟩,⟨⟨(R u1 Z389 1),(R (R Z4947 u14 14) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5655 u38 38) u45 45),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2461 48),Z7613,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3663⟩,⟨⟨Z646,(R (R Z5086 u84 84) u90 90),Z646,Z646⟩,⟨Z1581,Z6807,Z1581,Z1581⟩,(R (R Z2740 u54 54) u61 61),(R Z4067 u14 14)⟩,⟨⟨(R u65 Z856 65),Z5252,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R Z7120 u98 98),Z1814,Z1814⟩,(R u127 (R u121 Z3057 121) 127),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4322,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R (R Z5319 u45 45) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1861,(R Z7217 u28 28),Z1861,Z1861⟩,(R u127 Z3246 127)⟩,⟨⟨Z296,(R Z4635 u45 45),Z296,Z296⟩,⟨Z1125,Z5497,Z1125,Z1125⟩,⟨(R u57 Z2097 57),(R Z7486 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3505⟩,⟨⟨Z509,(R (R Z4991 u14 14) u38 38),Z509,Z509⟩,⟨Z1373,(R Z5741 u38 38),Z1373,Z1373⟩,⟨(R u121 Z2550 121),(R Z7707 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3809⟩,⟨⟨(R u7 Z713 7),(R Z5136 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1633,(R Z6845 u28 28),Z1633,Z1633⟩,(R u126 Z2816 126),(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4380 u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R (R Z5355 u45 45) u90 90),Z971,Z971⟩,⟨Z1905,Z7275,Z1905,Z1905⟩,Z3321⟩,⟨⟨(R u71 Z327 71),(R (R Z4904 u14 14) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5536 u38 38),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z7520 u52 52),Z2207,Z2207⟩,Z3568⟩,⟨⟨(R u76 Z580 76),(R (R Z5032 u14 14) u45 45),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6714,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),(R (R Z7752 u28 28) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3862⟩,⟨⟨(R u71 Z748 71),(R Z5195 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z6911,Z1659,Z1659⟩,(R u56 Z2888 56),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4447,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1062,(R (R Z5393 u45 45) u90 90),Z1062,Z1062⟩,⟨Z1977,Z7336,Z1977,Z1977⟩,Z3376⟩,⟨⟨(R u7 Z343 7),(R (R Z4929 u14 14) u45 45),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R (R Z5600 u38 38) u45 45),Z1210,Z1210⟩,⟨Z2336,(R Z7586 u52 52),Z2336,Z2336⟩,Z3619⟩,⟨⟨(R u76 Z597 76),(R Z5068 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1536 126),Z6774,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2694,(R (R Z7810 u52 52) u98 98),Z2694,Z2694⟩,Z3967⟩,⟨⟨(R u1 Z814 1),(R Z5227 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z7000 u28 28),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4523 u38 38) u45 45),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5446 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z7409 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3427⟩,⟨⟨(R u65 Z415 65),(R Z4953 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5672 u45 45) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 (R u46 Z2469 46) 48),Z7624,(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,Z3729⟩,⟨⟨Z679,(R (R Z5094 u45 45) u84 84),Z679,Z679⟩,⟨(R u127 Z1586 127),Z6813,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2748,(R (R Z4078 u14 14) u38 38)⟩,⟨⟨Z875,(R (R Z5260 u38 38) u45 45),Z875,Z875⟩,⟨Z1818,(R Z7147 u98 98),Z1818,Z1818⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4268 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4283 u45 45) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z880,(R Z5286 u45 45),Z880,Z880⟩,⟨Z1825,Z7176,Z1825,Z1825⟩,(R Z3118 u122 122)⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4547 u38 38),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1107,(R (R Z5456 u38 38) u45 45),Z1107,Z1107⟩,⟨(R u56 Z2036 56),Z7428,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3446⟩,⟨⟨(R u65 Z431 65),(R Z4961 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5681 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2512 57),Z7654,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3764⟩,⟨⟨Z686,(R Z5111 u84 84),Z686,Z686⟩,⟨(R u127 Z1592 127),(R Z6831 u98 98),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2758,(R (R Z4092 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4346,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R (R Z5329 u38 38) u90 90),Z938,Z938⟩,⟨(R Z1867 u98 98),Z7245,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z309 7),Z4675,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R Z5513 u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z7499 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3519⟩,⟨⟨(R Z518 u12 12),(R Z5000 u14 14),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1390,(R (R Z5794 u45 45) u107 107),Z1390,Z1390⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7723,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3829⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5157 u45 45) u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1642,(R (R Z6861 u52 52) u98 98),Z1642,Z1642⟩,(R u56 Z2828 56),(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4402,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5365 u38 38) u45 45) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1920,(R Z7290 u52 52),Z1920,Z1920⟩,Z3339⟩,⟨⟨(R u71 Z332 71),(R (R Z4909 u14 14) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5572,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u48 Z2247 48),(R Z7530 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3591⟩,⟨⟨(R u76 Z585 76),(R Z5049 u14 14),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1484,Z6741,Z1484,Z1484⟩,⟨Z2644,(R (R Z7764 u28 28) u52 52),Z2644,Z2644⟩,Z3875⟩,⟨⟨(R u48 Z778 48),(R Z5202 u90 90),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u65 Z1698 65),Z6950,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2939 57),(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4472 u38 38),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1073,(R Z5410 u90 90),Z1073,Z1073⟩,⟨(R u7 Z1990 7),Z7347,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3385⟩,⟨⟨(R u71 Z364 71),(R (R Z4938 u14 14) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u120 120),(R Z5627 u45 45),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7591 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3641⟩,⟨⟨Z628,(R (R Z5076 u84 84) u90 90),Z628,Z628⟩,⟨Z1554,Z6788,Z1554,Z1554⟩,⟨(R (R Z2714 u84 84) u120 120),Z7827,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4056 u14 14)⟩,⟨⟨(R u65 Z843 65),(R Z5239 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,(R Z7032 u52 52),Z1782,Z1782⟩,(R u57 Z3032 57),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4299 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,Z5298,Z887,Z887⟩,⟨Z1833,Z7202,Z1833,Z1833⟩,(R u126 Z3203 126)⟩,⟨⟨Z289,(R Z4603 u107 107),Z289,Z289⟩,⟨Z1114,(R Z5475 u107 107),Z1114,Z1114⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z7451 u28 28) u52 52),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3470⟩,⟨⟨(R u76 Z467 76),(R Z4975 u14 14),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1362 u28 28),Z5700,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2535 121),(R (R Z7689 u28 28) u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3783⟩,⟨⟨(R Z701 u110 110),(R Z5121 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u127 Z1598 127),(R Z6837 u52 52),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R Z2769 u125 125),(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4355,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R (R Z5341 u38 38) u90 90),Z954,Z954⟩,⟨Z1871,(R (R Z7249 u28 28) u98 98),Z1871,Z1871⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u71 Z319 71),Z4687,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5524 u45 45),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7513,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3528⟩,⟨⟨(R u76 Z573 76),(R (R Z5008 u14 14) u38 38),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1426 76),(R Z5826 u45 45),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z7734 u28 28),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,Z3835⟩,⟨⟨(R u71 Z733 71),(R (R Z5168 u45 45) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,(R Z6867 u52 52),Z1652,Z1652⟩,Z2863,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4414,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1044,(R (R Z5371 u38 38) u90 90),Z1044,Z1044⟩,⟨Z1954,Z7309,Z1954,Z1954⟩,Z3353⟩,⟨⟨(R u7 Z336 7),(R (R Z4917 u14 14) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5587 u38 38),Z1182,Z1182⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z7568 u28 28),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3609⟩,⟨⟨(R u76 Z589 76),(R Z5059 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1495 u125 125),Z6751,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2649,Z7779,Z2649,Z2649⟩,(R Z3911 u90 90)⟩,⟨⟨(R u76 Z790 76),Z5208,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1704 65),Z6976,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4199⟩⟩,⟨⟨⟨Z194,(R Z4484 u45 45),Z194,Z194⟩,⟨Z1077,(R Z5423 u45 45),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z7384,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3413⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4943 u14 14) u90 90) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),Z5645,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u127 Z2443 127),(R (R Z7595 u28 28) u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3647⟩,⟨⟨Z635,(R (R Z5082 u84 84) u90 90),Z635,Z635⟩,⟨Z1559,Z6799,Z1559,Z1559⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7846 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4062 u14 14)⟩,⟨⟨(R u65 Z851 65),(R Z5247 u38 38),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,Z7096,Z1794,Z1794⟩,(R u121 Z3046 121),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4316,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5314 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1851,Z7212,Z1851,Z1851⟩,(R u127 Z3243 127)⟩,⟨⟨Z293,(R Z4628 u45 45),Z293,Z293⟩,⟨Z1121,(R Z5483 u45 45),Z1121,Z1121⟩,⟨(R (R Z2081 u112 112) u120 120),Z7479,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3498⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z4983 u14 14) u45 45),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1366 u28 28),(R (R Z5727 u38 38) u45 45),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2544 121),(R Z7696 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3801⟩,⟨⟨Z705,(R (R Z5127 u38 38) u84 84),Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6841 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 Z2806 126),(R Z4114 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4374,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5348 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1900,(R Z7269 u98 98),Z1900,Z1900⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z324 71),Z4703,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z5530,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z7517,Z2194,Z2194⟩,Z3563⟩,⟨⟨(R u76 Z577 76),(R (R Z5027 u14 14) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5855,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2612 u98 98) u122 122),(R (R (R Z7746 u28 28) u52 52) u98 98),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,Z3859⟩,⟨⟨(R u71 Z742 71),(R Z5188 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1656,Z6877,Z1656,Z1656⟩,(R u127 Z2868 127),(R (R Z4159 u45 45) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R Z5386 u90 90) u107 107),Z1054,Z1054⟩,⟨(R Z1974 u110 110),Z7326,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3372⟩,⟨⟨(R u7 Z340 7),(R Z4923 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1197 56),Z5593,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u76 Z2288 76),Z7583,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3615⟩,⟨⟨(R u76 Z593 76),(R (R Z5064 u84 84) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1499 u125 125),Z6759,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2661,(R Z7799 u98 98),Z2661,Z2661⟩,Z3927⟩,⟨⟨(R u76 Z801 76),Z5216,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6994 u28 28),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u121 Z2961 121),Z4207⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4506,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5437,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z7400,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3422⟩,⟨⟨(R u1 Z392 1),(R (R Z4948 u14 14) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5657 u38 38),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2463 48),Z7614,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3665⟩,⟨⟨Z647,(R Z5088 u84 84),Z647,Z647⟩,⟨Z1582,(R Z6808 u28 28),Z1582,Z1582⟩,(R (R Z2741 u54 54) u61 61),(R Z4071 u14 14)⟩,⟨⟨Z859,Z5253,Z859,Z859⟩,⟨(R Z1815 u107 107),(R Z7126 u52 52),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z3059 121),(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4326 u38 38),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5321 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1862,Z7224,Z1862,Z1862⟩,(R u127 Z3247 127)⟩,⟨⟨(R u7 Z304 7),(R Z4642 u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1126,Z5501,Z1126,Z1126⟩,⟨(R u57 Z2099 57),Z7489,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3509⟩,⟨⟨Z512,(R (R Z4993 u14 14) u107 107),Z512,Z512⟩,⟨Z1375,(R Z5745 u38 38),Z1375,Z1375⟩,⟨(R u121 Z2551 121),Z7713,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5140 u38 38) u45 45) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1635,(R (R Z6846 u28 28) u52 52),Z1635,Z1635⟩,(R u126 Z2818 126),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4385 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,(R Z5357 u90 90),Z973,Z973⟩,⟨Z1908,(R Z7276 u52 52),Z1908,Z1908⟩,Z3323⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5538 u38 38),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,(R Z7524 u28 28),Z2210,Z2210⟩,Z3570⟩,⟨⟨(R u76 Z581 76),(R (R Z5034 u14 14) u45 45),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6723 u98 98),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),(R (R Z7757 u28 28) u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3863⟩,⟨⟨(R u71 Z749 71),(R Z5196 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z6918,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4450,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,(R (R Z5395 u45 45) u90 90),Z1064,Z1064⟩,⟨(R u7 Z1981 7),Z7337,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3378⟩,⟨⟨(R u7 Z344 7),(R Z4931 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R Z5602 u38 38),Z1222,Z1222⟩,⟨Z2339,Z7587,Z2339,Z2339⟩,Z3620⟩,⟨⟨(R u76 Z598 76),(R Z5069 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1541 126),Z6780,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2695,(R Z7812 u98 98),Z2695,Z2695⟩,(R (R Z4050 u14 14) u84 84)⟩,⟨⟨(R u1 Z817 1),Z5229,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z7003,Z1765,Z1765⟩,Z3018,(R Z4222 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4524 u38 38) u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5448,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z7413 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3428⟩,⟨⟨(R u65 Z418 65),(R Z4954 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5674 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2472 48),Z7627,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3732⟩,⟨⟨Z680,(R Z5097 u84 84),Z680,Z680⟩,⟨(R u127 Z1588 127),(R Z6816 u52 52),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2749,(R (R Z4079 u14 14) u38 38)⟩,⟨⟨Z876,(R Z5266 u38 38),Z876,Z876⟩,⟨Z1819,(R (R Z7150 u52 52) u98 98),Z1819,Z1819⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4271 u38 38) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24370 ok24370)
