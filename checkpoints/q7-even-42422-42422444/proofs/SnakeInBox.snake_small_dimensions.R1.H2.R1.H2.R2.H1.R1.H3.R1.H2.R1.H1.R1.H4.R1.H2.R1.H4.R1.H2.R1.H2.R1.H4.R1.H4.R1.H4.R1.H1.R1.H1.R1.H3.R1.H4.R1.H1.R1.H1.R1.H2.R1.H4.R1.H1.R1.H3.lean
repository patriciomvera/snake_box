import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s25744 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265123213309972791320) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 1130525562596212762) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027366541) (lf 7674728328156437577760) (lf 14027366541) (lf 14027366541)) (lf 2007221)) (node (node (lf 106507) (lf 125357211959396) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 1130525564072607792) (lf 129204227498147) (lf 129204227498147)) (lf 119311441649815) (lf 3227925)) (node (node (lf 10134659219) (lf 123159932829786) (lf 10134659219) (lf 10134659219)) (node (lf 12685058197) (lf 7969669054559328321544) (lf 12685058197) (lf 12685058197)) (lf 1008928926708973726) (lf 3457383)) (node (node (lf 10268893321) (lf 1130493675819008012) (lf 10268893321) (lf 10268893321)) (node (lf 47833655337027) (lf 7969885229540465754124) (lf 47833655337027) (lf 47833655337027)) (lf 1630363545429098570) (lf 12886392843))) (node (node (node (lf 1204363) (lf 123155772080156) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 1130522264463933472) (lf 2617548835) (lf 2617548835)) (node (lf 14027448523) (lf 7969885242734605287460) (lf 14027448523) (lf 14027448523)) (lf 25233924184)) (node (node (lf 11611021453) (lf 1053962171786805338) (lf 11611021453) (lf 11611021453)) (node (lf 103915460059277) (lf 1130522267014070342) (lf 103915460059277) (lf 103915460059277)) (lf 53332287234073) (lf 3227941)) (node (node (lf 10182728842672787832836) (lf 136355548954736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2040001) (lf 7453223270889304653832) (lf 2040001) (lf 2040001)) (lf 123710025113761) (lf 3449251)) (node (node (lf 6107127827) (lf 1103512759985618956) (lf 6107127827) (lf 6107127827)) (node (lf 8486430125394151096454) (lf 91269397528596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 61030076833871) (lf 14362001419))) (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 1130525563267301412) (lf 11611185315) (lf 11611185315)) (node (lf 12396716473473078771728) (lf 7969885249331675054128) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 17248952545)) (node (node (lf 1302663) (lf 15436611686) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 16443375696) (lf 1450033) (lf 1450033)) (lf 1117015867454455960) (lf 3391797)) (node (node (lf 1252047977019793414) (lf 1130480481410842632) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12953460897) (lf 8191246156226359771144) (lf 12953460897) (lf 12953460897)) (lf 15504023779) (lf 126452897726475)) (node (node (lf 1946329101) (lf 16442884116) (lf 1946329101) (lf 1946329101)) (node (lf 119310502125765) (lf 7305793441184017317910) (lf 119310502125765) (lf 119310502125765)) (lf 62129856716849) (lf 1008923973335646294))) (node (node (node (lf 581639) (lf 1053947878001426484) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 1130511270018580522) (lf 15503646887) (lf 15503646887)) (node (lf 132506252353681) (lf 8191327255104513048646) (lf 132506252353681) (lf 132506252353681)) (lf 3227913)) (node (node (lf 5436088337) (lf 117661166649416) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 6051162634893771505672) (lf 132504104607917) (lf 132504104607917)) (lf 1826911) (lf 3195211)) (node (node (lf 18143619768341) (lf 1103492968507588616) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 5903651734897633214476) (lf 15235342531) (lf 15235342531)) (lf 134155788370084) (lf 1116976279532273688)) (node (node (lf 10805829787) (lf 1130525562327777302) (lf 10805829787) (lf 10805829787)) (node (lf 58829979607107) (lf 6493974574551758274586) (lf 58829979607107) (lf 58829979607107)) (lf 2007267) (lf 900819991233363992)))) (node (node (node (node (lf 286739) (lf 98966515908636) (lf 286739) (lf 286739)) (node (lf 106113677893785) (lf 1130493677161185312) (lf 106113677893785) (lf 106113677893785)) (node (lf 13960249484) (lf 7969885240535582031904) (lf 13960249484) (lf 13960249484)) (lf 974951)) (node (node (lf 1155211) (lf 13423263816) (lf 1155211) (lf 1155211)) (node (lf 1053937981860438154) (lf 1103490773510832196) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 9076798002144061571222) (lf 3277079)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (node (lf 16577388695) (lf 7305604282303086018568) (lf 16577388695) (lf 16577388695)) (lf 1843297) (lf 3457387)) (node (node (lf 10805780629) (lf 1103478675124649996) (lf 10805780629) (lf 10805780629)) (node (lf 56630687883331) (lf 122055186694156) (lf 56630687883331) (lf 56630687883331)) (lf 131407411962027) (lf 109964048785480))) (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 16845635616) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 8191327236412815376420) (lf 13893198023) (lf 13893198023)) (lf 2056411)) (node (node (lf 11611119757) (lf 1117018064128245860) (lf 11611119757) (lf 11611119757)) (node (lf 846773498580123812) (lf 16845946950) (lf 846773498580123812) (lf 846773498580123812)) (lf 123709622509769) (lf 3227943)) (node (node (lf 99516339626117) (lf 8855446079352376918102) (lf 99516339626117) (lf 99516339626117)) (node (lf 352283) (lf 7969741112153366380552) (lf 352283) (lf 352283)) (lf 141302345375905) (lf 3219847)) (node (node (lf 120407060603027) (lf 1130493676355878932) (lf 120407060603027) (lf 120407060603027)) (node (lf 1646665) (lf 7969885233938512265236) (lf 1646665) (lf 1646665)) (lf 132507192090831) (lf 15301640203))) (node (node (node (lf 13221568645) (lf 126455380754476) (lf 13221568645) (lf 13221568645)) (node (lf 15369347237) (lf 1130500274633703462) (lf 15369347237) (lf 15369347237)) (node (lf 16174948559) (lf 118759067680816) (lf 16174948559) (lf 16174948559)) (lf 3162371)) (node (node (lf 1695903) (lf 981902379396579414) (lf 1695903) (lf 1695903)) (node (lf 1369155862660481040) (lf 1130525566756962392) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 6107521051) (lf 3473723)) (node (node (lf 118208171548823) (lf 1130488177992351752) (lf 118208171548823) (lf 118208171548823)) (node (lf 1153027620096835744) (lf 7969930263337716285448) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 15772475619) (lf 100065759780888)) (node (node (lf 86322065875085) (lf 1130491477466808342) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125705) (lf 7674737329858134196246) (lf 119310502125705) (lf 119310502125705)) (lf 141303419363537) (lf 1117010364392734806))) (node (node (node (lf 1630343) (lf 119858847760436) (lf 1630343) (lf 1630343)) (node (lf 1450151) (lf 1130522265135022122) (lf 1450151) (lf 1450151)) (node (lf 14430134467) (lf 114362765934666) (lf 14430134467) (lf 14430134467)) (lf 3178765)) (node (node (lf 11879456909) (lf 128656283091016) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 7305541231908302716936) (lf 16174686353) (lf 16174686353)) (lf 6510338135) (lf 3244369)) (node (node (lf 48930482233367) (lf 1130522262853320712) (lf 48930482233367) (lf 48930482233367)) (node (lf 55530236715075) (lf 7305604284502109274124) (lf 55530236715075) (lf 55530236715075)) (lf 61029808136231) (lf 10470121500)) (node (node (lf 14966579355) (lf 1103469879971020826) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385788735498) (lf 7305649328194964455450) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023651) (lf 981890282084319256)))) (node (node (node (node (lf 1106053) (lf 900825489059938332) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 1130511269347491872) (lf 123708011454621) (lf 123708011454621)) (node (lf 6376005711) (lf 114359947362336) (lf 6376005711) (lf 6376005711)) (lf 16712130743)) (node (node (lf 1155085) (lf 15302312036) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 1130525565414785092) (lf 26941055131685) (lf 26941055131685)) (lf 1777753) (lf 3277083)) (node (node (lf 14161240211) (lf 128658162139236) (lf 14161240211) (lf 14161240211)) (node (lf 1581239) (lf 6051252706886319079432) (lf 1581239) (lf 1581239)) (lf 53332689952801) (lf 3457393)) (node (node (lf 10805780617) (lf 1103492968776024076) (lf 10805780617) (lf 10805780617)) (node (lf 98531217821735768159698950) (lf 6272586620770541846548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1126030764498567338) (lf 1573003))) (node (node (node (lf 1409359877) (lf 12215222316) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1130496975964553252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714439) (lf 7674755353052736733222) (lf 16040714439) (lf 16040714439)) (lf 2105533)) (node (node (lf 1187979) (lf 1117021362663129194) (lf 1187979) (lf 1187979)) (node (lf 846773498580074636) (lf 1130522267282505802) (lf 846773498580074636) (lf 846773498580074636)) (lf 136904298930377) (lf 3195179)) (node (node (lf 810731505810817156) (lf 9150593986731289870426) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953559197) (lf 7231916385199915925512) (lf 12953559197) (lf 12953559197)) (lf 1153045214564843680) (lf 3408255)) (node (node (lf 981870491076804746) (lf 1130500273425743892) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 48933703852103) (lf 118757188632596) (lf 48933703852103) (lf 48933703852103)) (lf 131407411994799) (lf 15704342535))) (node (node (node (lf 11074183301) (lf 8043744281021662281772) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1130517866820010022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15101206729) (lf 8191291225207982391364) (lf 15101206729) (lf 15101206729)) (lf 3293443)) (node (node (lf 1140957193) (lf 1080983770222166106) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 1130534362850115672) (lf 106114751783085) (lf 106114751783085)) (lf 122610245001371) (lf 3195205)) (node (node (lf 118209782145171) (lf 1130493675550572552) (lf 118209782145171) (lf 118209782145171)) (node (lf 5570601027) (lf 8781623031379431981064) (lf 5570601027) (lf 5570601027)) (lf 15772442787) (lf 10201653272)) (node (node (lf 103914654638229) (lf 1130500273559961622) (lf 103914654638229) (lf 103914654638229)) (node (lf 119311039013001) (lf 8191291199919214952470) (lf 119311039013001) (lf 119311039013001)) (lf 140753663541424) (lf 1117018060974129252))) (node (node (node (lf 9739988966106397196292) (lf 128654940913716) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351817) (lf 1130534359763107882) (lf 1351817) (lf 1351817)) (node (lf 981902380672499858) (lf 122060286967896) (lf 981902380672499858) (lf 981902380672499858)) (lf 3293453)) (node (node (lf 14026940553) (lf 9150593976835685220424) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 7231790284410349322248) (lf 12282388643) (lf 12282388643)) (lf 123710025195735) (lf 3277151)) (node (node (lf 48929945329673) (lf 1130534357481406472) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907571876035) (lf 87970325725196) (lf 125907571876035) (lf 125907571876035)) (lf 1108016365720846534) (lf 1053936880133685292)) (node (node (lf 53328528777241) (lf 1130496975293464602) (lf 53328528777241) (lf 53328528777241)) (node (lf 15772246211) (lf 7453376403172240179226) (lf 15772246211) (lf 15772246211)) (lf 2056403) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 1116998271174115356) (lf 1597573) (lf 1597573)) (node (lf 8264866511433774596240) (lf 1130514567882424352) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7449731147) (lf 93469494558756) (lf 7449731147) (lf 7449731147)) (lf 2039929)) (node (node (lf 9887652997286160605194) (lf 16644489336) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 97318390292645) (lf 1130514570432561222) (lf 97318390292645) (lf 97318390292645)) (lf 66526426882121) (lf 3244321)) (node (node (lf 29139004465171) (lf 131956831289446) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581237) (lf 8191075019440519381000) (lf 1581237) (lf 1581237)) (lf 123710025179345) (lf 3252619)) (node (node (lf 7969714099905612644488) (lf 1103503963892465676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 127008023060679) (lf 7305631310497920057364) (lf 127008023060679) (lf 127008023060679)) (lf 7584211051) (lf 963880280480464968))) (node (node (node (lf 2483134469) (lf 1116992774689718316) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338053) (lf 1103490771363348516) (lf 29140078338053) (lf 29140078338053)) (node (lf 53331750412361) (lf 7969786166841337839658) (lf 53331750412361) (lf 53331750412361)) (lf 210014640652382)) (node (node (lf 1695889) (lf 14362869846) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1130534361910591562) (lf 11745452199) (lf 11745452199)) (lf 1008925627905540248) (lf 3244337)) (node (node (lf 1252013892092182534) (lf 9150639029324633423974) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 864795044384964764) (lf 107761266884616) (lf 864795044384964764) (lf 864795044384964764)) (lf 7181475939) (lf 94567060045835)) (node (node (lf 18143888236557) (lf 1130514567077117972) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120437257) (lf 7969714098252183502870) (lf 44535120437257) (lf 44535120437257)) (lf 1080995317913600174) (lf 16107044875))) (node (node (node (lf 1105927) (lf 1116992775226589236) (lf 1105927) (lf 1105927)) (node (lf 161635054706694) (lf 16845684774) (lf 161635054706694) (lf 161635054706694)) (node (lf 16174948497) (lf 7969903275824812474438) (lf 16174948497) (lf 16174948497)) (lf 3482023)) (node (node (lf 2214731785) (lf 1053968769527660646) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 16443621486) (lf 12953460909) (lf 12953460909)) (lf 1126020317460381850) (lf 3227975)) (node (node (lf 7896026202252887867526) (lf 1130500272620437512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14161584323) (lf 6272559594774731063308) (lf 14161584323) (lf 14161584323)) (lf 195719848542244) (lf 1008889888475185176)) (node (node (lf 846764701413228692) (lf 1130514567211335702) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 972891882211819656) (lf 122055857782806) (lf 972891882211819656) (lf 972891882211819656)) (lf 811059) (lf 94568200896536))) (node (node (node (lf 10268778629) (lf 8855473082258443518004) (lf 10268778629) (lf 10268778629)) (node (lf 7181017131) (lf 1103496269726875696) (lf 7181017131) (lf 7181017131)) (lf 48934106488855) (lf 3260687)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 8191020976244990836744) (lf 29140480991253) (lf 29140480991253)) (lf 122610245099727) (lf 3457381)) (node (node (lf 10268893333) (lf 1130488178260787212) (lf 10268893333) (lf 10268893333)) (node (lf 125907571875973) (lf 93467883945996) (lf 125907571875973) (lf 125907571875973)) (lf 1108016365720617126) (lf 12080701492)) (node (node (lf 1297089471455658000) (lf 1130512368456482842) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 8634058124478159274122) (lf 90170691190816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1728691) (lf 131951596797976))))) (node (node (node (node (node (lf 286725) (lf 9150638986443679940632) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 16442933274) (lf 123705863954585) (lf 123705863954585)) (node (lf 13960298692) (lf 8191237162221244547104) (lf 13960298692) (lf 13960298692)) (lf 991351)) (node (node (lf 221195) (lf 126456723587174) (lf 221195) (lf 221195)) (node (lf 129204361715875) (lf 16443113520) (lf 129204361715875) (lf 129204361715875)) (lf 122609976533143) (lf 3162391)) (node (node (lf 10403094675) (lf 125358956118106) (lf 10403094675) (lf 10403094675)) (node (lf 12148056213) (lf 8191029983444245594120) (lf 12148056213) (lf 12148056213)) (lf 1008928926708908190) (lf 3359083)) (node (node (lf 119307280507017) (lf 1130494775330652172) (lf 119307280507017) (lf 119307280507017)) (node (lf 47834058006599) (lf 108861046964236) (lf 47834058006599) (lf 47834058006599)) (lf 1630363545429098538) (lf 1491079))) (node (node (node (lf 1335435) (lf 125354795368476) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 1103503965234642976) (lf 2885984291) (lf 2885984291)) (node (lf 14027448519) (lf 8191246171619522560036) (lf 14027448519) (lf 14027448519)) (lf 17249018073)) (node (node (lf 95118293049477) (lf 1035951071812173920) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 1103503967784779846) (lf 97318390243469) (lf 97318390243469)) (lf 66526963769369) (lf 3309861)) (node (node (lf 86321931657363) (lf 8486484176279750525014) (lf 86321931657363) (lf 86321931657363)) (node (lf 2039961) (lf 7674584199774221926408) (lf 2039961) (lf 2039961)) (lf 141302345441489) (lf 3473785)) (node (node (lf 10404368996933625331722) (lf 1130534357749841932) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 8486466154191170060422) (lf 96766955749396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449960527) (lf 14630871130))) (node (node (node (lf 9463472261) (lf 117659287601196) (lf 9463472261) (lf 9463472261)) (node (lf 15369281699) (lf 16443015204) (lf 15369281699) (lf 15369281699)) (node (lf 101553901350691461298454544) (lf 108863462883376) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248952513)) (node (node (lf 1433735) (lf 15705047146) (lf 1433735) (lf 1433735)) (node (lf 62125695672337) (lf 16846028880) (lf 62125695672337) (lf 62125695672337)) (lf 1794139) (lf 3522869)) (node (node (lf 1252047976952643590) (lf 1103463281693196296) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 17248559281) (lf 108860778528776) (lf 17248559281) (lf 17248559281)) (lf 15772459235) (lf 702645113813434392)) (node (node (lf 88521223397525) (lf 16845537300) (lf 88521223397525) (lf 88521223397525)) (node (lf 110514274869385) (lf 7674728322658879438870) (lf 110514274869385) (lf 110514274869385)) (lf 202317723713616) (lf 1008923970718318603))) (node (node (node (lf 1122439) (lf 109963242962996) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 1130512369530224682) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8855446076609906933904) (lf 118760544075846) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3260681)) (node (node (lf 5436219409) (lf 119860189937736) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 6272523563778688778248) (lf 132503030833297) (lf 132503030833297)) (lf 53332690034775) (lf 3244363)) (node (node (lf 13745439023113) (lf 1130514566271811592) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 6051225687487578062860) (lf 14161633475) (lf 14161633475)) (lf 1099004218327990436) (lf 100066028249116)) (node (node (lf 10805829783) (lf 16442900502) (lf 10805829783) (lf 10805829783)) (node (lf 12175256455500754599946) (lf 7305631313796454940698) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007251) (lf 12215058456)))) (node (node (node (node (lf 548883) (lf 105565331357724) (lf 548883) (lf 548883)) (node (lf 123705863938201) (lf 1130494776672829472) (lf 123705863938201) (lf 123705863938201)) (node (lf 1695823) (lf 8191246169420499304480) (lf 1695823) (lf 1695823)) (lf 974935)) (node (node (lf 1269899) (lf 14362787926) (lf 1269899) (lf 1269899)) (node (lf 1053936882281627786) (lf 1130512371275055172) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 9076770979996205891734) (lf 3293463)) (node (node (lf 12013723795) (lf 131956428636256) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 7453178234893030866952) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6510338129) (lf 3285391)) (node (node (lf 10268876937) (lf 1130500272888872972) (lf 10268876937) (lf 10268876937)) (node (lf 98530627489893313900199942) (lf 7969669061156398088212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407411765419) (lf 1572871))) (node (node (node (lf 1597603) (lf 136349911810076) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 1130534359092019232) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 118758262374436) (lf 14966972619) (lf 14966972619)) (lf 2105595)) (node (node (lf 6346382602072256233604) (lf 1053968768856572006) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 1130534361642156102) (lf 792728653582860428) (lf 792728653582860428)) (lf 136904298930391) (lf 3260711)) (node (node (lf 6641530511650192507012) (lf 9150593984532266614870) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 172626681348122) (lf 91268592222216) (lf 172626681348122) (lf 172626681348122)) (lf 1153045214564909264) (lf 3416479)) (node (node (lf 711654513434574986) (lf 1130494775867523092) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 44535120453701) (lf 108861583835156) (lf 44535120453701) (lf 44535120453701)) (lf 132507192090799) (lf 15435874311))) (node (node (node (lf 10000375941) (lf 128654404042796) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 1130511269750145062) (lf 15369412773) (lf 15369412773)) (node (lf 123709085573321) (lf 7969885260326791331908) (lf 123709085573321) (lf 123709085573321)) (lf 3187075)) (node (node (lf 1695919) (lf 1008926176184107098) (lf 1695919) (lf 1695919)) (node (lf 1369155862660481040) (lf 16443441240) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 52232909840411) (lf 3350935)) (node (node (lf 118209782161559) (lf 1103469878763061256) (lf 118209782161559) (lf 118209782161559)) (node (lf 1597507) (lf 114358336749576) (lf 1597507) (lf 1597507)) (lf 15504007363) (lf 100065759813656)) (node (node (lf 103914386186389) (lf 1130493676490096662) (lf 103914386186389) (lf 103914386186389)) (node (lf 119311039013061) (lf 7969885235038023893014) (lf 119311039013061) (lf 119311039013061)) (lf 132507191877809) (lf 1035947770123173978))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (node (lf 1368201) (lf 1130525563669954602) (lf 1368201) (lf 1368201)) (node (lf 14430134419) (lf 118760812511306) (lf 14430134419) (lf 14430134419)) (lf 3195149)) (node (node (lf 14026940557) (lf 131954818023496) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607889) (lf 7453115184498247565320) (lf 132504104607889) (lf 132504104607889)) (lf 6376087639) (lf 3342673)) (node (node (lf 48929945346057) (lf 1130525561388253192) (lf 48929945346057) (lf 48929945346057)) (node (lf 1459205866317692932) (lf 7969687071156861091852) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 13208400242012121219142) (lf 963856091224653852)) (node (node (lf 14966579351) (lf 1130491477735243802) (lf 14966579351) (lf 14966579351)) (node (lf 14698537163) (lf 7305658335394219212826) (lf 14698537163) (lf 14698537163)) (lf 2023635) (lf 109961363914776)))) (node (node (node (node (lf 1138821) (lf 12886179868) (lf 1138821) (lf 1138821)) (node (lf 123705863905425) (lf 1103490771094913056) (lf 123705863905425) (lf 123705863905425)) (node (lf 7449747535) (lf 8191327234213792120864) (lf 7449747535) (lf 7449747535)) (lf 16577781975)) (node (node (lf 80999653353768227677749252) (lf 15436529766) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 16443277380) (lf 26941055131661) (lf 26941055131661)) (lf 53332287348809) (lf 3293467)) (node (node (lf 7748434236364146507923) (lf 131956697071716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953510041) (lf 7305631303900850290696) (lf 12953510041) (lf 12953510041)) (lf 6510288977) (lf 3482023)) (node (node (lf 119307817394313) (lf 1130514566540247052) (lf 119307817394313) (lf 119307817394313)) (node (lf 127007083520195) (lf 6493947549655459119124) (lf 127007083520195) (lf 127007083520195)) (lf 1126029114627145898) (lf 117660630179926))) (node (node (node (lf 2483101701) (lf 981884785868357676) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 1103478676735262756) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 8191291208715307974694) (lf 16040845519) (lf 16040845519)) (lf 2007229)) (node (node (lf 1187975) (lf 13423345736) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1130525565817438282) (lf 11879702699) (lf 11879702699)) (lf 123709622395033) (lf 3244331)) (node (node (lf 810733704834072708) (lf 8634112174264247173210) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058221) (lf 7674638242969750470664) (lf 12685058221) (lf 12685058221)) (lf 1153045214162190496) (lf 3441023)) (node (node (lf 981871590588432522) (lf 1103489670777962516) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120453641) (lf 122055723565076) (lf 44535120453641) (lf 44535120453641)) (lf 1080995317913796814) (lf 15704342539))) (node (node (node (lf 13221666949) (lf 12215287860) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 1130522264866586662) (lf 1368103) (lf 1368103)) (node (lf 16174948553) (lf 114362363281476) (lf 16174948553) (lf 16174948553)) (lf 3318163)) (node (node (lf 2214731789) (lf 1035951072483262560) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 16443490398) (lf 12953460911) (lf 12953460911)) (lf 1126021967331868874) (lf 3227973)) (node (node (lf 118209782210711) (lf 1130494775062216712) (lf 118209782210711) (lf 118209782210711)) (node (lf 5033746499) (lf 122054918258696) (lf 5033746499) (lf 5033746499)) (lf 8634112179769926238370) (lf 10200743947)) (node (node (lf 103914654638221) (lf 1103489670912180246) (lf 103914654638221) (lf 103914654638221)) (node (lf 972891882211819716) (lf 114359276273686) (lf 972891882211819716) (lf 972891882211819716)) (lf 132507124760752) (lf 1117019160485757030))) (node (node (node (lf 79791760533807327459983364) (lf 131953475846196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450121) (lf 1103490772168654896) (lf 1450121) (lf 1450121)) (node (lf 1761367) (lf 130856380121176) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 11879587985) (lf 119861129461846) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 7305577260705321746440) (lf 12282388627) (lf 12282388627)) (lf 123710025195679) (lf 3318163)) (node (node (lf 48930482233353) (lf 1130484879725854732) (lf 48930482233353) (lf 48930482233353)) (node (lf 15369543875) (lf 7969732107153134878732) (lf 15369543875) (lf 15369543875)) (lf 1108016365720846502) (lf 1116987274648551468)) (node (node (lf 53328528744465) (lf 1130500273828397082) (lf 53328528744465) (lf 53328528744465)) (node (lf 15772377291) (lf 7969885237237047148570) (lf 15772377291) (lf 15772377291)) (lf 2056371) (lf 125354526933016)))) (node (node (node (node (lf 1204359) (lf 109961632350236) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 1103496268653133856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6375989319) (lf 7969786163542802956324) (lf 6375989319) (lf 6375989319)) (lf 206716307161176)) (node (node (lf 9887652997285959254020) (lf 981902378725490774) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915728511147) (lf 1103496271203270726) (lf 103915728511147) (lf 103915728511147)) (lf 48934106505241) (lf 3277089)) (node (node (lf 29139004497941) (lf 136354877866086) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482905) (lf 87970057289736) (lf 1482905) (lf 1482905)) (lf 141302345490649) (lf 3375481)) (node (node (lf 1269787) (lf 1130525561656688652) (lf 1269787) (lf 1269787)) (node (lf 127008023044291) (lf 7969714097152671875092) (lf 127008023044291) (lf 127008023044291)) (lf 7584211047) (lf 1008916276754251848))) (node (node (node (lf 4630618117) (lf 12886310956) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 1130512369127571492) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750363153) (lf 96768432144426) (lf 53331750363153) (lf 53331750363153)) (lf 17249018097)) (node (node (lf 1302667) (lf 14631305306) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 1103500669920936016) (lf 16040452267) (lf 16040452267)) (lf 1117015867454570648) (lf 3260721)) (node (node (lf 10256777027746147745798) (lf 9150666050922397696102) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953559217) (lf 7453376393276635529224) (lf 12953559217) (lf 12953559217)) (lf 7181492323) (lf 1105931)) (node (node (lf 15944730714125) (lf 1130517865612050452) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166948361) (lf 8191075027137100775446) (lf 48933166948361) (lf 48933166948361)) (lf 1080995317645164718) (lf 16644104312))) (node (node (node (lf 73735) (lf 12886376500) (lf 73735) (lf 73735)) (node (lf 1324114368157466630) (lf 1130534359494672422) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 132506252353737) (lf 111063962566726) (lf 132506252353737) (lf 132506252353737)) (lf 3383707)) (node (node (lf 3288473609) (lf 1080990367291932774) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 16846274670) (lf 11879686289) (lf 11879686289)) (lf 794715) (lf 3293511)) (node (node (lf 7896026205551489900678) (lf 1103489669972656136) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 15235326147) (lf 81373255860236) (lf 15235326147) (lf 15235326147)) (lf 195719848296484) (lf 1026904287253135384)) (node (node (lf 846764701413228684) (lf 1130517865746268182) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 972891882211803272) (lf 130851950936086) (lf 972891882211803272) (lf 972891882211803272)) (lf 1666396739890462770) (lf 9150359763266782461976))) (node (node (node (lf 13490069641) (lf 1573046) (lf 13490069641) (lf 13490069641)) (node (lf 10994736873683535806474) (lf 1130517867491098672) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 52232641372183) (lf 3293455)) (node (node (lf 1543675923) (lf 128657222615126) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 81372987424776) (lf 169328347856932) (lf 169328347856932)) (lf 122610245099679) (lf 3539301)) (node (node (lf 119307280507029) (lf 1103469879031496716) (lf 119307280507029) (lf 119307280507029)) (node (lf 15369543813) (lf 7969786150348663422988) (lf 15369543813) (lf 15369543813)) (lf 9076870067985174806694) (lf 12080021515)) (node (node (lf 1297089471455625232) (lf 1130514567479771162) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027415749) (lf 91270202834976) (lf 14027415749) (lf 14027415749)) (lf 9224480056518695862450) (lf 136349643374616))))) (node (node (node (node (node (lf 548869) (lf 94568469331996) (lf 548869) (lf 548869)) (node (lf 123708011454623) (lf 16845586458) (lf 123708011454623) (lf 123708011454623)) (node (lf 13960298636) (lf 107762877497376) (lf 13960298636) (lf 13960298636)) (lf 8121147495)) (node (node (lf 352267) (lf 128655746842730) (lf 352267) (lf 352267)) (node (lf 783720904639398026) (lf 16845766704) (lf 783720904639398026) (lf 783720904639398026)) (lf 9076798002144061571270) (lf 3211543)) (node (node (lf 12013707411) (lf 128657491050586) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 82472499068936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1008928926440472734) (lf 3391851)) (node (node (lf 14563877015) (lf 1103475376589717516) (lf 14563877015) (lf 14563877015)) (node (lf 56630151028807) (lf 114358605185036) (lf 56630151028807) (lf 56630151028807)) (lf 1630363545428901930) (lf 117659959091286))) (node (node (node (lf 1597579) (lf 126454307012636) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 1130525562998865952) (lf 2886000675) (lf 2886000675)) (node (lf 14966989007) (lf 108862657576996) (lf 14966989007) (lf 14966989007)) (lf 1153058410315284696)) (node (node (lf 10537246853) (lf 1053965470321688672) (lf 10537246853) (lf 10537246853)) (node (lf 103915728511117) (lf 1130525565549002822) (lf 103915728511117) (lf 103915728511117)) (lf 66526426767385) (lf 3162407)) (node (node (lf 99516339626131) (lf 8855419057754612645974) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998272919437464) (lf 7969732104954111623176) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 123709622460577) (lf 3539321)) (node (node (lf 87421711769747) (lf 1130485979774369812) (lf 87421711769747) (lf 87421711769747)) (node (lf 8486466157489772093574) (lf 7305793440084505690132) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7449927759) (lf 15033491552))) (node (node (node (lf 10000343173) (lf 119858310889516) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 1130534359360454692) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448521) (lf 114361021104176) (lf 14027448521) (lf 14027448521)) (lf 17248821441)) (node (node (lf 1695879) (lf 16107700336) (lf 1695879) (lf 1695879)) (node (lf 167129056116752) (lf 1130534362313244752) (lf 167129056116752) (lf 167129056116752)) (lf 6376087627) (lf 3359035)) (node (node (lf 87421443301523) (lf 1130484879457419272) (lf 87421443301523) (lf 87421443301523)) (node (lf 17248559265) (lf 8191264170624869285896) (lf 17248559265) (lf 17248559265)) (lf 15369789635) (lf 774702707851493400)) (node (node (lf 88521223397517) (lf 1130534358286712852) (lf 88521223397517) (lf 88521223397517)) (node (lf 119311039013063) (lf 8191237156723686408214) (lf 119311039013063) (lf 119311039013063)) (lf 202317723713584) (lf 1035945571099918422))) (node (node (node (lf 1237127) (lf 8265042163909842763828) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 1130514568553513002) (lf 11879637157) (lf 11879637157)) (node (lf 12470404365078690807826) (lf 122059079008326) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3293449)) (node (node (lf 9731940489) (lf 123158724870216) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 6493884492663606050824) (lf 12953460881) (lf 12953460881)) (lf 6510338139) (lf 3178833)) (node (node (lf 48929945346069) (lf 1130517864806744072) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235375299) (lf 6272586616372495335436) (lf 15235375299) (lf 15235375299)) (lf 134155788124324) (lf 105563585478663)) (node (node (lf 14966595743) (lf 16845553686) (lf 14966595743) (lf 14966595743)) (node (lf 12175328513094792527882) (lf 6272631660065350516762) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2007219) (lf 1053942378564239384)))) (node (node (node (node (lf 548899) (lf 12215091228) (lf 548899) (lf 548899)) (node (lf 106113677893777) (lf 1130496975696117792) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436465227) (lf 108862389141536) (lf 5436465227) (lf 5436465227)) (lf 16712130791)) (node (node (lf 1400971) (lf 14631223386) (lf 1400971) (lf 1400971)) (node (lf 1053937981793255562) (lf 1103496271069052996) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 9076798002144061472918) (lf 3195163)) (node (node (lf 14161207443) (lf 136354475212896) (lf 14161207443) (lf 14161207443)) (node (lf 1499317) (lf 7969687068957837836296) (lf 1499317) (lf 1499317)) (lf 53332690018385) (lf 3375473)) (node (node (lf 119307280490633) (lf 1103490769752735756) (lf 119307280490633) (lf 119307280490633)) (node (lf 98531217785703672605851654) (lf 82473304375316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1126030764498763978) (lf 1572999))) (node (node (node (lf 7158066364012550996100) (lf 98967589650476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 1130494776941264932) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 7674728331454972461094) (lf 16040714443) (lf 16040714443)) (lf 2056381)) (node (node (lf 647185) (lf 1080990366620844134) (lf 647185) (lf 647185)) (node (lf 846773498580123788) (lf 1103496271471706186) (lf 846773498580123788) (lf 846773498580123788)) (lf 123709622509721) (lf 3309863)) (node (node (lf 702645114753925252) (lf 8486511200076538052698) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953559221) (lf 7305676339897124077576) (lf 12953559221) (lf 12953559221)) (lf 1013431976446263456) (lf 3359103)) (node (node (lf 8043492070650799079562) (lf 1103475377126588436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 48933166964805) (lf 111060607123476) (lf 48933166964805) (lf 48933166964805)) (lf 132507192058031) (lf 15436144742))) (node (node (node (lf 11074117765) (lf 131952938975276) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 1130512369261789222) (lf 15369281669) (lf 15369281669)) (node (lf 132505178595529) (lf 8191246189211708604484) (lf 132505178595529) (lf 132505178595529)) (lf 3195139)) (node (node (lf 7600842271574581133446) (lf 1035947773948379226) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 167133284016144) (lf 16846094424) (lf 167133284016144) (lf 167133284016144)) (lf 122610245066955) (lf 3547567)) (node (node (lf 100615985488019) (lf 1130491476527284232) (lf 100615985488019) (lf 100615985488019)) (node (lf 4765294659) (lf 8191327221019652587528) (lf 4765294659) (lf 4765294659)) (lf 15504007331) (lf 900803497418096664)) (node (node (lf 103914386186381) (lf 1130494776001740822) (lf 103914386186381) (lf 103914386186381)) (node (lf 114912455598217) (lf 8191246163922941165590) (lf 114912455598217) (lf 114912455598217)) (lf 141303419117745) (lf 1035951068658057312))) (node (node (node (lf 13745036271621) (lf 125356405981236) (lf 13745036271621) (lf 13745036271621)) (node (lf 1450149) (lf 16443064362) (lf 1450149) (lf 1450149)) (node (lf 14698569923) (lf 118761215164496) (lf 14698569923) (lf 14698569923)) (lf 3244301)) (node (node (lf 10805715081) (lf 136352864600136) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 8190984947447971807240) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6376054863) (lf 3342675)) (node (node (lf 18143619751945) (lf 16442785800) (lf 18143619751945) (lf 18143619751945)) (node (lf 11953940559313576148996) (lf 6272613637970259607564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13208400242012121219110) (lf 1035913685262712860)) (node (node (lf 999887088878043286) (lf 1130493676758532122) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15772278987) (lf 7305676349792728727578) (lf 15772278987) (lf 15772278987)) (lf 2023603) (lf 117657945423896)))) (node (node (node (node (lf 1204357) (lf 981890282352754716) (lf 1204357) (lf 1204357)) (node (lf 123708011454617) (lf 1130512368859136032) (lf 123708011454617) (lf 123708011454617)) (node (lf 5302214727) (lf 118757993938976) (lf 5302214727) (lf 5302214727)) (lf 16577781943)) (node (node (lf 9887580933094851559428) (lf 15704965226) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 24741897609229) (lf 1130534361507938372) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769431) (lf 3178785)) (node (node (lf 1220629) (lf 136354743648356) (lf 1220629) (lf 1220629)) (node (lf 1499289) (lf 7674566185375712411656) (lf 1499289) (lf 1499289)) (lf 6510223393) (lf 3359091)) (node (node (lf 14563942553) (lf 1103496267310956556) (lf 14563942553) (lf 14563942553)) (node (lf 118211393167559) (lf 84672327663636) (lf 118211393167559) (lf 118211393167559)) (lf 1957999) (lf 126456723202150))) (node (node (node (lf 4630585349) (lf 1053942379906416684) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 1130500274499485732) (lf 29140078338083) (lf 29140078338083)) (node (lf 8781650092566125297862) (lf 8191327237512327004198) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140754267570364)) (node (node (lf 1302673) (lf 981894682815184968) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 16443326538) (lf 11879702695) (lf 11879702695)) (lf 136904298930329) (lf 3178801)) (node (node (lf 810733705035423876) (lf 8855473103149164445786) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12685058205) (lf 96766150443016) (lf 12685058205) (lf 12685058205)) (lf 1859683) (lf 3473791)) (node (node (lf 1286173) (lf 1103490770289606676) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 130851816718356) (lf 48933166964745) (lf 48933166964745)) (lf 1080995317913796782) (lf 15704612970))) (node (node (node (lf 13221798021) (lf 1053942380443287604) (lf 13221798021) (lf 13221798021)) (node (lf 161630826807302) (lf 1130525563401519142) (lf 161630826807302) (lf 161630826807302)) (node (lf 14027399313) (lf 118760409858116) (lf 14027399313) (lf 14027399313)) (lf 3326211)) (node (node (lf 3288473613) (lf 1053965470992777312) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 16846143582) (lf 16174686383) (lf 16174686383)) (lf 1126021967331868826) (lf 3162439)) (node (node (lf 6715326495144419672198) (lf 1130496974085505032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13356277955) (lf 130851011411976) (lf 13356277955) (lf 13356277955)) (lf 1876069) (lf 10201686040)) (node (node (lf 103914386137229) (lf 1103490770423824406) (lf 103914386137229) (lf 103914386137229)) (node (lf 936859236700815496) (lf 8191327228716233981974) (lf 936859236700815496) (lf 936859236700815496)) (lf 1153054011731607728) (lf 864776900562878488))) (node (node (node (lf 9740205138888510980100) (lf 136351522422836) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 1130512369932877872) (lf 96768164659336) (lf 96768164659336)) (node (lf 52232775721031) (lf 130856782774366) (lf 52232775721031) (lf 52232775721031)) (lf 3211535)) (node (node (lf 14027071633) (lf 123159664394326) (lf 14027071633) (lf 14027071633)) (node (lf 819754100241744018) (lf 7674512142180183867400) (lf 819754100241744018) (lf 819754100241744018)) (lf 123710025162959) (lf 3391845)) (node (node (lf 88520954929301) (lf 1130485979237498892) (lf 88520954929301) (lf 88520954929301)) (node (lf 15369576645) (lf 90169349013516) (lf 15369576645) (lf 15369576645)) (lf 1071983720075411622) (lf 100067638861876)) (node (node (lf 1297054836503805968) (lf 1130511268944838682) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 129207314800843) (lf 108861986488346) (lf 129207314800843) (lf 129207314800843)) (lf 1859795) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 8043681221830785957916) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624741008) (lf 1130517866417356832) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7449731143) (lf 96768029491236) (lf 7449731143) (lf 7449731143)) (lf 25233924214)) (node (node (lf 95118293082253) (lf 1008926175513018458) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 1130517868967493702) (lf 97318390292621) (lf 97318390292621)) (lf 66526426882073) (lf 3178789)) (node (node (lf 29138736029701) (lf 131957099724906) (lf 29138736029701) (lf 29138736029701)) (node (lf 2039989) (lf 6272631650169745866760) (lf 2039989) (lf 2039989)) (lf 123710025179297) (lf 3408249)) (node (node (lf 1946378259) (lf 16442818572) (lf 1946378259) (lf 1946378259)) (node (lf 127008023109831) (lf 8191075026037589147668) (lf 127008023109831) (lf 127008023109831)) (lf 7584211023) (lf 14362001415))) (node (node (node (lf 2483200005) (lf 981890283426496556) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 1130514568150859812) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12396644407632502259728) (lf 108863060230186) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17249018081)) (node (node (lf 1433739) (lf 15033958496) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 1103503968455868496) (lf 16040452263) (lf 16040452263)) (lf 1117012018962432152) (lf 3309873)) (node (node (lf 1252047977019793426) (lf 9150666053121420951658) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12953559201) (lf 7674737322161552801800) (lf 12953559201) (lf 12953559201)) (lf 6913024067) (lf 117656804573195)) (node (node (lf 18143888187405) (lf 1103500665894404116) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852041) (lf 87970996813846) (lf 48933703852041) (lf 48933703852041)) (lf 1076488969238724782) (lf 16643981323))) (node (node (node (lf 188423) (lf 1008911881727639604) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 1103478677137915946) (lf 15503515811) (lf 15503515811)) (node (lf 123709085524113) (lf 8191291226307494019142) (lf 123709085524113) (lf 123709085524113)) (lf 3178761)) (node (node (lf 5435957257) (lf 1080992566315188330) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 5682227753418909384712) (lf 16174686381) (lf 16174686381)) (lf 745501) (lf 3342663)) (node (node (lf 7896026205551422750854) (lf 1103490769484300296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624729795) (lf 5682272791614206427148) (lf 13624729795) (lf 13624729795)) (lf 125909316706469) (lf 1035911486239457304)) (node (node (lf 846763051944411276) (lf 1103500666028621846) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663051) (lf 6051252716781923729434) (lf 1663051) (lf 1663051)) (lf 2023669) (lf 98966247473176))) (node (node (node (lf 13490135177) (lf 119859653820506) (lf 13490135177) (lf 13490135177)) (node (lf 96218878664867) (lf 1103500667773452336) (lf 96218878664867) (lf 96218878664867)) (lf 122610110881991) (lf 3326223)) (node (node (lf 1812111379) (lf 131955757547606) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 6051207670890045292552) (lf 169328347856916) (lf 169328347856916)) (lf 1008928926708973774) (lf 3359079)) (node (node (lf 10805780631) (lf 1130491476795719692) (lf 10805780631) (lf 10805780631)) (node (lf 1026930679425286276) (lf 96766418878476) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1925227) (lf 12080734260)) (node (node (lf 88521357631641) (lf 1130517866014703642) (lf 88521357631641) (lf 88521357631641)) (node (lf 14027415693) (lf 96767761055776) (lf 14027415693) (lf 14027415693)) (lf 2040053) (lf 8043744270026546003992))))) (node (node (node (node (node (lf 286731) (lf 864790094971043868) (lf 286731) (lf 286731)) (node (lf 88521223381137) (lf 1130534358689366042) (lf 88521223381137) (lf 88521223381137)) (node (lf 13557596300) (lf 7674737335355692335136) (lf 13557596300) (lf 13557596300)) (lf 8121147479)) (node (node (lf 614411) (lf 136352328237176) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 1130534360165761072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8191327264458147414166) (lf 3227927)) (node (node (lf 14161191059) (lf 125359358771296) (lf 14161191059) (lf 14161191059)) (node (lf 12282388631) (lf 5903651732698609958920) (lf 12282388631) (lf 12282388631)) (lf 1004422578034032798) (lf 3441003)) (node (node (lf 88520954912905) (lf 1130496974353940492) (lf 88520954912905) (lf 88520954912905)) (node (lf 56630687899719) (lf 118756651761676) (lf 56630687899719) (lf 56630687899719)) (lf 1630361895557480490) (lf 128655075401834))) (node (node (node (lf 1335443) (lf 128653330300956) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 16442982432) (lf 11476967587) (lf 11476967587)) (node (lf 16040730831) (lf 114360215797796) (lf 16040730831) (lf 16040730831)) (lf 2056427)) (node (node (lf 11610988677) (lf 1053967669344944228) (lf 11610988677) (lf 11610988677)) (node (lf 103915460010125) (lf 16443293766) (lf 103915460010125) (lf 103915460010125)) (lf 12691792317210438467608) (lf 3211559)) (node (node (lf 86321931657349) (lf 9150566962934502342742) (lf 86321931657349) (lf 86321931657349)) (node (lf 417835) (lf 90169080578056) (lf 417835) (lf 417835)) (lf 141302345441441) (lf 3187075)) (node (node (lf 120407194837147) (lf 1130491477332590612) (lf 120407194837147) (lf 120407194837147)) (node (lf 8486466157489704943750) (lf 107762072190996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192090855) (lf 15301640199))) (node (node (node (lf 11074084997) (lf 123156845821996) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 1130496976098770982) (lf 11611185285) (lf 11611185285)) (node (lf 15101206735) (lf 8191327243009885143088) (lf 15101206735) (lf 15101206735)) (lf 1157561459784024256)) (node (node (lf 1433759) (lf 16644571256) (lf 1433759) (lf 1433759)) (node (lf 167133284016172) (lf 1103503968992739416) (lf 167133284016172) (lf 167133284016172)) (lf 6376087579) (lf 3391803)) (node (node (lf 100615582834835) (lf 1130485978969063432) (lf 100615582834835) (lf 100615582834835)) (node (lf 141300197630113) (lf 111059801817096) (lf 141300197630113) (lf 141300197630113)) (lf 15369789603) (lf 810731505138958360)) (node (node (lf 103914654638235) (lf 1130488178931875862) (lf 103914654638235) (lf 103914654638235)) (node (lf 114912455614601) (lf 107762206408726) (lf 114912455614601) (lf 114912455614601)) (lf 202317723467824) (lf 1035945568885194763))) (node (node (node (lf 1368199) (lf 117659824472116) (lf 1368199) (lf 1368199)) (node (lf 1368229) (lf 1130517867088445482) (lf 1368229) (lf 1368229)) (node (lf 14698602707) (lf 130855172161606) (lf 14698602707) (lf 14698602707)) (lf 3326217)) (node (node (lf 10805715085) (lf 125357748158536) (lf 10805715085) (lf 10805715085)) (node (lf 16174817457) (lf 7231754255613330292744) (lf 16174817457) (lf 16174817457)) (lf 53332690001999) (lf 3211601)) (node (node (lf 18143619768329) (lf 1103500665089097736) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 6493947545257412608012) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 10470088732)) (node (node (lf 10671579287) (lf 1130534358420930582) (lf 10671579287) (lf 10671579287)) (node (lf 12175328519692063694858) (lf 6493992588950267789338) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 2056439) (lf 12886147096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927980323160092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 1130500274231050272) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436465223) (lf 8191291205416773091360) (lf 5436465223) (lf 5436465223)) (lf 16712130775)) (node (node (lf 1663115) (lf 15033876576) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 1103500669115629636) (lf 1417261) (lf 1417261)) (lf 9076798001593970114710) (lf 3244315)) (node (node (lf 12013756563) (lf 126459138850916) (lf 12013756563) (lf 12013756563)) (node (lf 12282405017) (lf 84671522357256) (lf 12282405017) (lf 12282405017)) (lf 53332690018337) (lf 3408241)) (node (node (lf 14563877013) (lf 1130512367516958732) (lf 14563877013) (lf 14563877013)) (node (lf 98531217821735768226848774) (lf 6051225691885624573972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1126030764498763946) (lf 1572875))) (node (node (node (lf 872488965) (lf 105565331488812) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 1103475378200330276) (lf 15235113123) (lf 15235113123)) (node (lf 14966972615) (lf 108862791794726) (lf 14966972615) (lf 14966972615)) (lf 2105589)) (node (node (lf 1216014781417340934) (lf 1080992565644099690) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 846771849111306380) (lf 1130517869235929162) (lf 846771849111306380) (lf 846771849111306380)) (lf 119311441666201) (lf 3326247)) (node (node (lf 810733705035423890) (lf 8855446081551400173658) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953559213) (lf 7969759126551875895304) (lf 12953559213) (lf 12953559213)) (lf 1153045214564909216) (lf 3383707)) (node (node (lf 981871590655615114) (lf 1130496974890811412) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 40136939708425) (lf 114359142055956) (lf 40136939708425) (lf 40136939708425)) (lf 131407411994831) (lf 15435874315))) (node (node (node (lf 13221601413) (lf 136350985551916) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 1130514568285077542) (lf 125906229436549) (lf 125906229436549)) (node (lf 132506252353743) (lf 108864805060676) (lf 132506252353743) (lf 132506252353743)) (lf 3252619)) (node (node (lf 1187857) (lf 1053962172457893978) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 1103512765085892696) (lf 11879702701) (lf 11879702701)) (lf 122610245066907) (lf 3178821)) (node (node (lf 118208171532435) (lf 1103472077786349576) (lf 118208171532435) (lf 118208171532435)) (node (lf 5033730115) (lf 118756383326216) (lf 5033730115) (lf 5033730115)) (lf 15772442819) (lf 10200743943)) (node (node (lf 88521223348365) (lf 1130496975025029142) (lf 88521223348365) (lf 88521223348365)) (node (lf 119310502109321) (lf 108861718052886) (lf 119310502109321) (lf 119310502109321)) (lf 140753663541456) (lf 1117015861950873696))) (node (node (node (lf 40133852274697) (lf 126455917625396) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879620745) (lf 16845717546) (lf 11879620745) (lf 11879620745)) (node (lf 14698569875) (lf 122059750096976) (lf 14698569875) (lf 14698569875)) (lf 3260685)) (node (node (lf 11879456905) (lf 9150566955237920948296) (lf 11879456905) (lf 11879456905)) (node (lf 434227) (lf 76974940848136) (lf 434227) (lf 434227)) (lf 12913153249393756520526) (lf 3277145)) (node (node (lf 48930482233365) (lf 16845438984) (lf 48930482233365) (lf 48930482233365)) (node (lf 13490495683) (lf 7305631306099873546252) (lf 13490495683) (lf 13490495683)) (lf 131407143297191) (lf 11543863340)) (node (node (lf 1318945) (lf 1130494776270176282) (lf 1318945) (lf 1318945)) (node (lf 14698504387) (lf 7305793443383040573466) (lf 14698504387) (lf 14698504387)) (lf 2056419) (lf 119856968712216)))) (node (node (node (node (lf 1335429) (lf 1053947876390813724) (lf 1335429) (lf 1335429)) (node (lf 7084274890716363292816) (lf 1103492970118201376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6375989323) (lf 7969759141945038684196) (lf 6375989323) (lf 6375989323)) (lf 16577650871)) (node (node (lf 9887652990688889487364) (lf 16107618416) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 1103492972668338246) (lf 26941055082509) (lf 26941055082509)) (lf 53332287348761) (lf 3211553)) (node (node (lf 29138736029715) (lf 128658296356966) (lf 29138736029715) (lf 29138736029715)) (node (lf 2039991) (lf 7969714090555602108424) (lf 2039991) (lf 2039991)) (lf 53332287299617) (lf 3391859)) (node (node (lf 14563877001) (lf 1130517865075179532) (lf 14563877001) (lf 14563877001)) (node (lf 127007486189767) (lf 6272613642368306118676) (lf 127007486189767) (lf 127007486189767)) (lf 62129856929895) (lf 13422878792))) (node (node (node (lf 1409392645) (lf 1080963977670688812) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 1103489671851704356) (lf 55528894275619) (lf 55528894275619)) (node (lf 1712209) (lf 118758396592166) (lf 1712209) (lf 1712209)) (lf 909407)) (node (node (lf 1433745) (lf 1008916280579457096) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 16845979722) (lf 16040468655) (lf 16040468655)) (lf 1117015867454570696) (lf 3211569)) (node (node (lf 1237015) (lf 8855491117547673960538) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 8191237149027105013768) (lf 12684992669) (lf 12684992669)) (lf 6913040483) (lf 83571943604235)) (node (node (lf 18143888236565) (lf 1130512368053829652) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852101) (lf 7305604289999667413014) (lf 48933703852101) (lf 48933703852101)) (lf 8855513644349823500462) (lf 16107044871))) (node (node (node (lf 7231862348606289805445) (lf 1080963978207559732) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324114368157466630) (lf 16443031590) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 16175079633) (lf 122058944790596) (lf 16175079633) (lf 16175079633)) (lf 3350935)) (node (node (lf 5435957261) (lf 1053967670016032868) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607919) (lf 1130534363252768862) (lf 132504104607919) (lf 132504104607919)) (lf 1126021967331803290) (lf 3211591)) (node (node (lf 7895918115861830975622) (lf 1103478674856214536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13624713411) (lf 5682263784414951669772) (lf 13624713411) (lf 13624713411)) (lf 195719848542276) (lf 963853892201398296)) (node (node (lf 720662262378037388) (lf 1130512368188047382) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 972888033719779464) (lf 118757322850326) (lf 972888033719779464) (lf 972888033719779464)) (lf 140753663295664) (lf 85772107743256))) (node (node (node (lf 9740205143286557491204) (lf 8043744285419708792884) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 1130514568956166192) (lf 1400875) (lf 1400875)) (lf 52232775720983) (lf 3244303)) (node (node (lf 14027202705) (lf 125358687682646) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 7969660047360073564168) (lf 1482805) (lf 1482805)) (lf 123710025162911) (lf 3424613)) (node (node (lf 84122774184073) (lf 1103466580496564236) (lf 84122774184073) (lf 84122774184073)) (node (lf 13490495621) (lf 7969759128750899150860) (lf 13490495621) (lf 13490495621)) (lf 1108012517094375590) (lf 12080021511)) (node (node (lf 10625756950164750401552) (lf 1103490770692259866) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 129207314768067) (lf 8191327230915257237530) (lf 129207314768067) (lf 129207314768067)) (lf 1859763) (lf 128653061865496)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 1103500666699710496) (lf 1335331) (lf 1335331)) (node (lf 7449862223) (lf 7674737337554715590692) (lf 7449862223) (lf 7449862223)) (lf 206716307161176)) (node (node (lf 10537279629) (lf 1035947773277290586) (lf 10537279629) (lf 10537279629)) (node (lf 95119232770189) (lf 1103500669249847366) (lf 95119232770189) (lf 95119232770189)) (lf 66526963769417) (lf 3195173)) (node (node (lf 29139004465157) (lf 136355146301546) (lf 29139004465157) (lf 29139004465157)) (node (lf 1581209) (lf 7305649318299359805448) (lf 1581209) (lf 1581209)) (lf 141302345490641) (lf 3424633)) (node (node (lf 6107144219) (lf 16845471756) (lf 6107144219) (lf 6107144219)) (node (lf 7896134315035445444742) (lf 87970862596116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449960551) (lf 14362402902))) (node (node (node (lf 4630683653) (lf 1053947877464555564) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 1103500666968145956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12396716465226540187664) (lf 8191327239711350259754) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17249018049)) (node (node (lf 1695883) (lf 15302393956) (lf 1695883) (lf 1695883)) (node (lf 1071953480082866342) (lf 1130525566220091472) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 9150593986187843141784) (lf 3375413)) (node (node (lf 10256777027746147745798) (lf 1103458883646619656) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 106115557105825) (lf 7969885227341442498568) (lf 106115557105825) (lf 106115557105825)) (lf 6913024035) (lf 123154362793995)) (node (node (lf 2214830101) (lf 1130525562193559572) (lf 2214830101) (lf 2214830101)) (node (lf 114912455614661) (lf 91269531746326) (lf 114912455614661) (lf 114912455614661)) (lf 1974385) (lf 981902375571374166))) (node (node (node (lf 319495) (lf 1035933479491911732) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 1130500274902138922) (lf 12282355879) (lf 12282355879)) (node (lf 132505178546321) (lf 114362497499206) (lf 132505178546321) (lf 132505178546321)) (lf 3211529)) (node (node (lf 3288604689) (lf 1117021363334217834) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 5903588682303826657288) (lf 106114751766673) (lf 106114751766673)) (lf 794653) (lf 3162443)) (node (node (lf 1253401) (lf 1130512367248523272) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 82472767504396) (lf 14161600707) (lf 14161600707)) (lf 134155788370116) (lf 1053925885017407512)) (node (node (lf 846764701413179532) (lf 1130522263792844822) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 58829979639883) (lf 6272613645666841002010) (lf 58829979639883) (lf 58829979639883)) (lf 2056437) (lf 9150395792063801491480))) (node (node (node (lf 7379382255801213173892) (lf 123158188703840) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361732267) (lf 1130522265537675312) (lf 129204361732267) (lf 129204361732267)) (lf 122610110881943) (lf 3195157)) (node (node (lf 1812127763) (lf 136353804124246) (lf 1812127763) (lf 1812127763)) (node (lf 169328347742228) (lf 7305586267904576503816) (lf 169328347742228) (lf 169328347742228)) (lf 8265145767599913156766) (lf 3424615)) (node (node (lf 119307817394327) (lf 1103472078054785036) (lf 119307817394327) (lf 119307817394327)) (node (lf 1630279) (lf 107761535320076) (lf 1630279) (lf 1630279)) (lf 61030076604459) (lf 1116991672695062580)) (node (node (lf 106113677910173) (lf 1130522264061280282) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713357) (lf 7305793446681575456800) (lf 13624713357) (lf 13624713357)) (lf 2007269) (lf 8265105198911463276568))))))
set_option maxRecDepth 524288 in
private def p25744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189c41f88610fca0d240f081b3035e34340138211055a0ac4146826701960aec2b985030ba218a431388a1114a22bc2728c74907f1dc431685f30bce0c2c12f8d0f04ce0c441548627107d218631388348ee318b4313808d01120ab43b84855864e28142f985e70c4e3374134830b0fca0b6441a47e58c4e2212392c2ef05f51b16045862705160a2401380c7199d0c9e19386c50e5e1afc3f285df0bde189c42a8311061a218417d82330ac21c9242ac5df0bde189c442885505f608cc4534327864e0cac3f2c2ef0c4e21543138861061a2212193c32714091c96188830d10c208ec46b432799ba022c193862d0c5217cc2f3862b0c4e2364119826704da0c2c442885506420c7c1a488b10fca078417d8603035e1b0c10886cd114a1c9464148d98c4e236418683191109236666e88d911bd229e11d8561114d36be0f08d0c91bf189c44a48d98bbe17cc2f785e70c4e0c2c188831704c2218446f856111b2180c46b823b0a6e31ea66ec1e719b907260458629020607240d8485586220c6442a4dad82ce058c4d38d0d12e536ae4f8857f13f5323664689489b53175c2dc4da78bde179c3138da58aee16f26d1c427019936861a9800e9b1b106c20b8d8c99ab02d405d8cd4995b26a40b089ca946332b402f86790d5602bc2d2825a930328c44c089869b3f18a43138a65196a298a6cecd75005e02526cdc7190d5136664e789af12aa365e0b181389b2b036c06a894094630a5c1498a309b271a64330c7190cc135f602f8d7c9b2315fc5274d8f8c52189c20c841d1b1b293c65a8a4c9b1701740578d2502853626314847308f6141c52a4d8781c602ba6c2c0f50a4a08726c1c357081136060408297012d35d63148627196a35d26bfc0df01b6253235bc62711b2166c46d46b18d621adc1644981852226020c3c045030d22be31388af0b3622aa6bec03100e135ee5278569153135e669680969aef1ca43354d75953a0ff44c74d738ad22aa26b8c6290c4e27bc4fd8569196a27e26b7ca9d1a822afa6b6c98f1a82266a6b5c04d0155348e69186a89a8310bc6a04d698372359e05780951acb19cc39386689ac7022402180aa8dab010c02281dc8c9700bc329807504ae1974006864b0daa0e326b0c419083a2a6268dc6dd0caf02bc32b867c8ca71a94356864b0ca6197436d8d1a9abf19dc0574d179a2e34645318955083a193e05786730cee192c327865d0db2346e68d80749abb1c6436c4d5b853e0a226acc6ad0de61b6a6abc05f00c229326aac42b0a0d354e12b8d51843e0a326a7c22504ad35362128d3f00be18a41fe8a770a0e35042398d4b94ea35262b483530721351e1a9847b072135063148d409a8b009c1464d439a1a283a6a0c4830a0d34fe31486270832107469eca77196a29d266ec08b19b934ee2e08ac29a7332d45524d378d0e04e269ac9f9196a27ea699c071000204e2165c2cb015d347e68f841312c934c60498d2f858a34b633586b78e521ada695cd25015d348669080ae9a531c6434348db8c4e23742cf88da9a4f18ac2e84d258d0e348e38c86769a4319e4656ccad0271347e68b89651a3b02bc2e082cb8cf60b2c35ec6530d79346e002838c9a33020c04289f09a2f038c06d89649a2b1c9c3414d1380ba00cc06c81671a2301c40578cd999b21972348c70b0d21343e3138229051933c667886a499c718a466b8cdb158a334c6714d0d838a33fa685c7270d4934261588d07844e0a32682c7270da9340e394867499d733ac33d4d01815e336434a4cff8c5233f604581ae99f7192c32e807099f3095467bc6890e161aaa67ac13900e233ce3418cf18e4e197233fc7290cfd33be56283fd1345329e0478ca699db1a2c1128ceb84aa33a632986ac99cf084429847058e561c12672c6ad015e194c33d4cdd8c523372671cc8b15ad33860458cdc99bf089412a4cdd821206ca66dc2c5015e1ad466cc7270ce5335e314862701c60b1435a864b0ce602bc206840f0e21335602580aa99a718a4313841b082e1c465558cb51571196632c871099a313842984ccf8c52333604581b2998317c42f383a1074610bc244472d99821b1232dc65b0e59332e302861a997f32fc3624cc98c3e0bf4663c71d0d831cac360465b8cb61c6c30f4cc5866a18d2661c6030c3d330639786be997f1cbc38d46258bfa1892175c2110a650b5e17582d7019932f62f785e118fd32ee15c828699730dac00786cf0e4e192265bc3f308051c3631c85c30e5a1cbc3864cb5811e10a41ae83f899671a9439386b499630cbc31a4caf87622d0a0c3c06301da061c03f4cad8e161a22655c0bf018a00b2243c613090e01a421483a0995301a4214839e994f10ac1fc4ca5860604aa651c1950981328603180f503260f4403f4c9f8b9e175c15b8433019911c60838470993b10342204c9b81da018c0c983cf00fd3266290842508c5325e19f8c9581e60bb2649c2b70b75123624685eb090d32462948634991f147c31a4c8d92c6132c4b54501884601a41df8355074113f628080c909f932162118c849917079429084250a0532260318423078e0e821e6c06301e20f3403f4c8788460f1c1cf4c85878e118a641c4a30c3d320619b863498ff0cc431a4c7d84520a1263dc61d0ab231e638e86f58e561bd222ec5f10bc618d2225c44b08ba033263bc72f0e59) (q (ReplayFast.packedGroup 6 0x26a41e28221073e0d2c0074cd98192031c05d86290c4e32d41fc8a15005611ec146814319da28324cdc083018e02ec02d86270652067c535828d0512371c10f828f13360954068802f0126336435646ab826e016c03581e51ba621843558db09ba7079407f808300b618a46ea8a151ba6287428c84fd08e6050c355c6890e161aac6ee4dd383ca016c06e840f1ba537560f2808300b618a43138cb508fa286427e83df0a32287406e8dd3815e19dc38c86a91bb9374650081e513d536fe3378a0b03ca29546c680c7026e17cc2f3830b04a627bc04180c90176016c31486271b7e296c2dc85bf1ba2291c146828900560a3c1fc8a4f099621f41708a4901b60b2a43ec62910f93746129832913dd36fe3378a0b03ca34de31b8a5499ab016c69b466f9a1e094c0b380d9018e27bc07f866f134a260c0da81b7135633546df8329148d36fe147805b1b8e0a7c5248a2d00660b140388db58cc21ae2337c25313de020c0b380d9018e02ec31381b903ea1a6c194870b148e19bc144828f005e024a6d7c4730a1213f269bc03300e1343e0b380d919e9334e2b385bc91bf29c46dc8a4484a7032406380bb0c52189c0f481e104a6237c6698a551416378c52386c5051a0a3c013802b03620fe40da8a4f010e059c6eb8daf03ea269434d8dbf0e1626ac33781c90126260a669c8df03c207a466e80c9018e189c6dd8db50f86334c68747c38c52179c31586270be202140408087141a261c5328d9f196a0ff423d848f0a62299c28887c29a1f36ec46f81e100b6343c50680d902ce02bc33b8dd10e32000469b4dd191be07846dd8a0d02ce036467d4d0f91be078466e80bb00b618a46e98dd11a1e059c6f489a7005e040c05781b10ce606d4393866901260a4c6ea4dd19ba6237c02d8dd1000234826e9c1e100d603646bf80d11ba6283a6e8c1e100d637446f08deb80b634426e8c05b1ba2374c6884cfb80b633ea6f4c97d0392269a6e9c19b064e078406480c70c4e036406e8a1d12fa0ff46e98a189ba3016c0688d109b6b36ec46f81e103d2016c5128a6b01b202146da80af0ce619dc39387190d2a1a1c6e84db59b7607a4535808511be078451281670192031c05d86290c4e37a45598cb507f22a940148357081e10740d88a91157e2b5c0da8035075e0ff42dc899b0b9636d41498a809bd303240638627082a10645528ad71bcf15bc2de4de58afe2aca6f1c2531bae363446f81e11416059c6d7805b010a34426ebc02f0062260c0e489aa9b1b18a43138d8c99a7107c20d8cd30b7a15bc5544dd584d2283a6e9c57f10aa28aa6b5c267148935461d7838c91bf33744f247818a22110a129c1e103d23374063805b1ad627244f080d91ba6094c6ea80af0cee1c6435480c70176189c66f82551aa2273a129ccdd1ad607844e480d90be6179c129830b00b618b4315834913a21e0446f4d6b83c201ac6eb8d6b1bc303646bf8a0e9ad707840f48cdd0176016c3148cf51a1e059c4d38a250392040c4be81b1010206d46ee86ad0de635aa6eec0c70176189c66f82551aa2283267ac05b1a661bcc35682550012000c67a4dd783c207a406380bb00b6189c6ee8dd7144a059c69986f30d5a337c12a8ddf9aa229aa699c05b0cca1a2c6994ddd83c2031c02d80d901a225f40e48dc7134e28340b180fb19be33dc09c4dd78192031c02d86271bae1c2c33c86ab04aa09640038567015e16f46edc41f19a5375e6ed8dd71bb9348e69182589bbb07845144ddb8d361a2466e85f30bce094c18581e10192031c31486270c6e21f46e882e70b7228aa6ecca19196a28526ebc69b0d1202ec02d862902ce04e40a080f909c606c40da81f69ba302ec02d862902ce04e40fa80f91ba1237e66e81e913c2374c06380af0ce61c9c35a82cd0b7e237a67dccfb0ce537560428081139e371c4ba4dd38c52189c20b841b13b232d44eb4dd1836a06c26e7c417015d168667f862d0c52022c0d9810303de077c07480f9036a089404281390d061a24393870b0d2a19e435581f7015e096c2848629011606cc00d840b0b42033428182b719a62b5a347cd290d1d340e00780af1a061932683c627146a297c0468d069b9b0adc2de4dcb9b92281a6dcc2271b7137261948a708da71c6436946dd8d961b726e3c0890c4e0a741444dc59aca02ba6e1c675015d370615b85ce9b5f03640688a0b1b5e260a6dfc0fd01f627bc66e89cc9b7b0ca452f4dbb811a28826dcc627011a0a641454d0f82c6343a6dbcd9303e9218645288609b6b016c0688db4935303640688a0f1412320c4be4973805e00c44d48973190626c26dac09300e636ce330866c9b6303fc09c48a7914e02ba6cec2b3051928863138a209ad719ec33880af0822105c20d8d9d14311b1e39586c6934b016c06c81f5027234a434c41af8c5a022c31481af199e040c0ef809119ba36b44d28d0f82da272266cc6f30ce1320e04480e9054635aa63ac2150a65195e32b86ea944308a415c828c93bf21c43fb811b104d25a6379865091bf337431380c903d216e44f0863713cd23661d988d7815e336403948b19a0207e2453c70b0cf1229645289c902e6251a452c16b02d22532430c9df1442059c4b448558b9616e241fc6030c391c7e390871e8ee319ec05742fd85de0bf2193c32710aa281466e87710c5a18a42f785e70c56) (ReplayFast.packedGroup 6 0x1cc239815f02ad382600f80cc9b43020c036862d0c4e0ca4535808d14420aec1448e05051a2954559821f044e29040198da1157e109c7044da180b6189c06e840d09da02bc2b386750b7a1ca4218864d1b422a92675cceb015d382e22c80cc9c1316e406685cb1c0f03ac1584e05811a189c15d828d005618a421683f89c0716f46f0c56709d9289602d862714ca2abc04682bb01ba28926dfc4270bde179c313808d14420aec6d24a25851a0ecc1138a3d04a702bc0198de080db189c06380c904a601b406d80d101ba28944f9897913fa0ff442a8dbe944b0ca45124e0195ae11ec4f34dff913a29aa6fecab91bf718dc5594df981ba2b0a6fbca5f0b96299a6facaab142a2a4420981b91ae937ce1f18d9e9bcb18dc6f2467d8cfa02ba6f8c9e7083227626f7cd9f083229c2388c6290c4e1c426f6cdcb1aa30ca46a84de7819202d405d86290c4e02ac00c804f07f2100a6f1c0af1bc319cc393865d00e9377e50681b7135d37661d9816300e537560b1813a826f016c0b3813a80db01b413481369b7f01b46dd82531ad70c9c6d58a069ac315fc1f44d47806a0ebc03a4d398e4e2846372843e90ff189c6f34137950a094c0368dbb1a32032406380bb00b618a4313887f0b7a159c2b7813703c6079450880af0cee1c6436c8d3915aa27946a3847b156e0e441a583f89a73094c0368dbb13f22aa61948a6294232aa420d8ad4826f04dc514464f80b6193a43fc06d1b76094c6e5805b04a601b409b8dbb1a3235ac6b0857f1a7202bc33b87190db234e406480bb00b618a431386370b3e21fc0f28a19196a0fe450a834b06ae0e341d78a1090ff032405d805b0c52189c5598cb507f22a941a5835710fd34e631486271336107c69c4d6b864e0ca46b0ca0d03ca354631b8a6a9a7310740f2888491bb32d455946b788f6362a09bc13700da032431380c70b7218ac31681ef0692237435b8dbb04a6372c129806d1b76346402d859d19b51ade0648627018e16e40368dbb04a634e43f28dcb04c21ada69cc0c90c4e031c2dc806d1b76166453882911ad52376315862d03de01b40648627018e04dc2dc83491b76094c3148d3911a2237413c8a7113e218dc0d0819f14d607ac4e789a582ce269269cc06d1b76032431380c7026e16e4315862d03de0d24129805b1a32189c16588dd0b46372a09bc62b026e1742548cd611556105455c482f8ce602ba09bc82f144a0a4c315806d0bae032406386270b7a15bc2df82531b76346402d8aa9026e267c20a83fd156d20be315806d0bae032406386270b7a15bc2df82531b76346402d862d105e0ab41fe8d3914c62a445324d398c5601b42eb862d1b7620bc15683fd0192031c31385bd0ade16fc1298d1900b60ca44fc89fb15231054165482f80da032406386270b7a07bc316862b069209844174a2580da19be6dd8a6e826f02bc33987270d6a0b32036ca590192031c313866f0b7a159c03681e3026e094c05d805b15222804512808301b235446df8a8119b2087c1128d389b7f032431380c70b7216f431485ef0bce172c2bb8abf196a10345594d51815e19dc38c86a9018e02ec31384ed1a9e377a69cc28d14d52a4606480c70c4e19bc2de856700da078c12980bb00b618a454889eb01b2339469a828d0056087c1fc84ed010e27ea69acd1913e2348e11284ec99cb18a43138417083634d2548c0c9018e189c33785bd0ace16e403681e300b618a40418a910e563394276841708363762672c0db01ba283c2e58a1c8e57031c05d8627043e08943954a918106032406386270cde16f42b385b90176016c31485ef0bce03642bb837f196a2a4410f8225051a367c20b8ce39a4602ba548c5bf09da095c20884170d4a2abc39385cb13531ad41668a768e2f0b74144466f95b619bc09b82530c6e295450087171ba5221669c8ab290ff3544548471784a6280404180c9018e030405d805b0c52189c146802b043e089c1fc8a41156600cc20c84ed015e159c2b48673154a1c9c355c65d0e2d19be03681e304a6031c06c80db01a227ac4d48a0e80db01b44f244ed99ca095a09bc06d03d62792036c0c70be6179c09b866f1b7e0c2c43f806d09da034444281e50d5626a64be8dc706522832442c13704a607b444280ff0192031c05d805b0c4e0ca4405825904aa159c10f85bd051a227631b8a70901718a435686f30d16050c27484eb10fa081444e44ed90fe03fc041813704a6016c4d481ed110a202c11082550d5a1bcc33d868b015e13b40a149a983ca28a24cdc6290c4e106420e8dd8910b094c0f68a810682266c43e406d8cde36fc09b85f30bce0c2c43f805b0582036c4d4806d0d56338c56b46ab90fe18b4315862703ca0d2443e86ab1109338e0418ce31ba70ca45354ce38192031c05d86290c4e0a34144802b051e0fe466d8419156501b602d80db135221fc0418253018e02ec03686370c4e338c6e58db1851e0a224d4c0c9018e189c2de85b90ace16fc4d4825890ff094c502480b818e0ca4683834110fa067c272880b040221fa66cc0c9018e189c2de85b90ace16fc12b89a999660b32395c28d14191c5e1d083a900e91a4e39587170bb501b602d80ff19b228642658417010604dc06480c100d6377435686f30cf619443458693015e36c40a181a31afe0374036886108e611ec0da8a1d142a))) (q (q (ReplayFast.packedGroup 6 0x68c0af8329036a10f446f850903e215a410c8a0a8627103c041805b062602ba6d0c02702fe055a189ce57062610b406580c50766103c036805b0c4e19cc33b87270e32197437286d91ca638542b385b50b7e110c2848e5902be01cc00084e91b41396605c83410439395e21683b3081e020c02d80af00b619dc38c86d91ca60e2a189c40f0106016c18980ae916b371c2024313885a03141d9840f06fe10dc263806d00b601ac31486750cee1ca438c868d0db2394c1c5847313ca377c72a815d02ae0f6418988b493cb2b5423d89e49cab03146ef818502ad377e06580bf0106189c01380f902020a340d183291bbd394e041835306522892728c69503f5393e0578d250275393604484049b4f0dfc6d342f7883a0dfc314806d0a0e11cc281805b05ee0d2c1a98e4b1af62ac41c74e4b8c52189c722c08f07f10bde20e862900da141c239850300b60e2c1c883b50ad20bda68bc6e5087908f6041805b047a347453b46e780b601ac52f8a470ad2345a34ec02f06a60254336866b0e321ca436c86e71349131e263869d01b2036c06880dd1c8a0ca47214e49884a10bc54e4e4780ce0ad40664e458c52283c6458a7a9c8718a44cb8c8b141a371c4be4997932e371c5334e4194e2371c4d14cef8bde179c3138cee8d3b0ca434e4da9857a36a270ec08f0c52189c1fc8357003e0ad47048e1d019938fe55083bd087921fe15e887e9c67115c2eb4e298bde179c31382b70b7a38ec2bb4e278c5201b46d2850708e6016c5558e0308fa03fc09d816b15a135be6b789da9c2f016c6f04e03955635044f34df18106389a6d7c05b0c4e380a6d2c42f08662aaa558c3b507662ac428c8aae9af3170421f4d7580b6001403a4d239af6348a677c2b71b49292e1da8ad0945b10942198ac4934b016c31483b3071636bc21e469d898e020c31486270d3a0f740478cb508560fe40158357134a2044702828d05160acc1478a2d0e2229d45458413006a35d46bc82c4945b189c3148cb5083a103c54a8cef1a8e00d46d980969023023c314862708560fe41ab806d0a060f740cd862d0c56367c530841d081e0ebc5388a6707fa385c6458451130e076c15b8a0d069206e440849a58c5201b4215850708e6023c31383f906ae0d2c0158cb500b626945108e05051a0acc05786730cee1c9c38c865d0db2351c5258a2d1499292e02d838b07220ebc2b48a4a934b18a4215808f0c4e0fe41a583dd00b6367c68d8e288d3b131c03686291c56269434e841d1522104c20c8def1a822abc0468a211be2322c6c78d0f14311a76337869c9c5301b402d86290a0e140c239838b076a0ecc714469d934a020c263806d0c5238dc34e84c9153235042178e3313b1294e036805b0c5229346a0842f139a141c07f847308fa04ec0b58a5294ff016c53f89d102d60502516c08d0cee1c6435486730e4e1ad402d862714ea0b14147828b043e095234ec08300b602bc33b87190d520dfc11e8a4f1af6096211ec08300b602bc33b87190db201b431483531c7a08f406585070a0611cc1c583b507660bde529851914a108f604686750e52193433987270d3a1974041805b0c4e0a24146828f002e009c10f8227145a00cc0078071047a03f40af82f7026226aa71ec353011a016c05786770e321b6403686290c4e15a41c884730a0e032c146821f09d938ee314862b085e141c28180cd08fa03dc07985329c73016c7124e378106016c05786770e321b64036862914ca291c71b8a631a8210bc71989ce9c6f01b402d862906a615a41c88a4108e6299c2128506934b131c715806d0c522ae471b8a91081a350456289e7191603fc515819f134938de538808300da016c31480af0ce619dc39387190cba1b646ad8aab1a8210bc4f38e338a0e03fc2398d8a9ab701b431483531ab60ed41d98ad1158a109428c85029ab70234036805b0c52189c1c5807508e600bc0198507134629140658d5a91bf19dc38c86a914e202345108a5b00b6237c11082549c5719bc314806d0866141c6fb8e2b1c66350423e8e2f148e29a44e78e3582d633d2719ce311532298c2068dbf153938c61bf8415081e29946df8aae9c5701b46fb84330106016c31380af0cee1c6436c86a91c5638c45318e2d0576334a718c6290866141c23980831a8238bc71389ce9c5f18ac31382bb0b72383c2eb4e2d80b6189c5268a63011a0aec6a94e2b8c5201b4219850708e6140c02d8627144a0d4c1c8838b0ace0ed41d985bd057638a6533851914d128961bf8a651b7e28926fbc6290866141c2398503010617bc2f3862b0c4e0b0415b85b90b7a172c2bb80691a8211f429980f3019a02345328df7139e1034713c0ff1b15131e2638ad49c4b15a42764dc78566371a711c3b31c42165c21f4e218766016c1c784e30879382604786290c4e382270fc3571c3b03a42044e09884203dc70483f89a8f016c5558d471529386e01780968c9f15a432746ab80b6189c0468a21051a293c00e802b043e089c51e80af006619cc27687270ace1aac6bd4e198cc21aca70bc08f085a18a431383f9003e384670885b899670b346598cde9483103402d83531481385602d8a4187660e32129c05b0c4e0a3411382531481384e06d80d11315383e313808d051a00747074e11811e382a707c62d0c4e0234144828d019a089c7034e0d8716) (ReplayFast.packedGroup 6 0x95211ec00b047a36ec46e89379b7a0ecc041805b015e19cc39386e51af22b6a373ca8108f6274221ac6290c4e24dc2cf8934847b0ca4316800b0c4e032c05f819b086e0ecc46e86e705120a3411382b1051e0dfc041805b015e19cc33b87270e32197437286d9131e28ec21a823d1ab62ae251dc3b306fe0ffc21f85c11a8d1b9e1bf86e714e1263e5248d07150e088471c492d8ace237e2eb85b491bb10b406583b30106016c31380af0ce6094c39385670dca16d42df843e919b102c2078413081a1c4443f8e1d153122964308ac508462aaa450ca670846298a430c42708622a7242ac433084e2afa40ec47300b6298c241847d139e29a407f816b02751f2e0448313811e101217bc35307c5002e134800a84a719dc38c86d91ca638520f8c627056e2152005c00b098e01b431485f30bce189c0f8840b05ee141c28182530a120c4c3c08d4108fa0c2c3e585a311411f2e0358629158a389c5688c8b0d06229451587271ca11e06314840b00da140c263819b0c5a2a4454e83fd07f6322c28c845103b62a2c6fa8aa107762072189c06d03360dfc20e8a91158a38241598dca85ef18a431382f71bb62b5c20e841911ba1e0217bc40b0c52189c67782b70b7232d42e58abf082e2aba0f8c1f100161f2c041805b00da094c05786770e321b64343831305ee19cc39386950cba18a428185090a0e11cc270806b1be235bc6458519119a35044e4886103f5233650a8aa102e607dc66a81b5037228ec641898e862718a4036850708e6140c02d8ac51c4e146452583128f97131c31485ef0bce189c05f80cb084a10bc219842b145a39245288aaf0af615a4499857f0b3238dc46689350d570b8414441f18016020c355892d12e6020c02d800b0d5624b405781f111be0ca4034806d0c6e2afc53580f70d1907c6263806d0c5217bc2f386270af61e040f885690f9624cc19486370b3229ac5648934925b01b43138cef056e16e403485cb05c6294453382251b5d1aae00586ab125a1e0421189a5957e18dc562492d94b2020c02d80af0cee1c6435480cb017e189c46f8569065218dc6a98a6a91bf020c02d81f1015d1aae00584271585193e36b81758e521b82005c00b00da05d4205840f08261034129871082eb002c21b808300da016c314862b0c4e05d4283850308e6094c05786770e321b6434383e70c9e389c0348cb508fa0ca42998e3701e61a3604682b30199193e314806d0a0e11cc129808300b602bc33b87190db20f9c33987270dca140c2848df113ae11fc71f43e780b60ecc18942538c52189c6778cb5065237da0bac00b0106016c217842b015e19cc33b87270e321b9436c8175149a293c1a989a482eb020c02d80af0cea1ca437086730e4e19a4215842f019602fc263862704a60ecc6d28a9907ce0f8c2bf800502e9094e041805b015e19d439486e10ce61c9c32e8433085e10ac2638253153235d41f142538652020c02d80af0c9e237a005c00b04a60fa6314862708221034442425384a6002c1f4878112e6189c3148cb50106016c05786ab125a0ca433a87290dc2131c041868c925b0ea4034808300b60d2c0068de107411aae49683290c4e18a465a86750e521b84263808311be37cc15983e30d552b2615982e287d318a43138cef056e16f465a856707d2131c041805b015e19d439486e107c62ada552c05b015e19cc393865d00ea000c27643e987d22962171c627011a0a2417180cc87d30034041805b09d9094e205800b098e020c02d86290c4e0fa405786750e521b843c08cb503e2094c3468d611bf51a3621b83e3116a367a129c00b00b6131c1f4840b010602bc0f8878100da19d4394868d12e6094c1de83a90cee1c6435480c5069600341948aa508e60e8c2b38256954b102c06580c5017e189c6f8863713c229ac564828d0902368472a497394aa18dc52d42538c4e18a465a86750e521b8449689730c6e102c06580bf098e020c12949738cea1ca4370840b098e020c1f1871084a7094c5598d6114d524b633987270cba35d23c0caa50c6e2aaa1f4c40b019602fc0418627085a10c454c80af0ce619d439387290cd21b841f18005065205d65318dc70512263c147809680170dfc0ba8cef081e020c0cd806d00b618a431380af001603cc1f4808f07f2007c06682b31bd90fa633b87190db219d439486e106fe103c263808307d238543c083e31af51e0620784c707d219d439486e101060f8c55c43e986a637f21c4c6371571002e02d840f07660dfc67786770e321b6418986750e521b8434686730e4e1b9432e85e70bde15ec314862703e2002c04783f9069610fc2cd8e14801710dc31585310766103c1bf84c70106002c70a8d7b0ad20fa452a8a0b0b2e1e020f8c32911bd002e263808300b618a4002800b06a60e2403981a3143207c4496431386fe0e2c1c7834b06a6392c6bd8ab882eb0ecc20782c1010601b402d8313015e19cc33a86770e4e1ca438c865d0dca1a3436c8e5708e6396c4b98ddf02be05d40398005006238544e285691355377e72c8509087925ce06284c7033601b402d862d1bbe055c0af817900e6076401989729cb7020c06580bf0336189c6f68e0104a60a3423d821f1c72273272bc6770e321b6433a87290d1a19cc39386e50cba02e41d9840f098e020c036805b07160e3c002800b00e6)) (q (ReplayFast.packedGroup 6 0x1b842dc42e38c4e0adc35b85b90b7a159c40e81f11bf20014036805b0be6179c677806905c60b5c43e830b19ba34d44f748558c4e0adc2dc837f19de1b8603682e91c8d1ade0f88df9000a01b431480bf081610b4370888513fa21545578cdd0366021c35b89da8dc310c420580bf03e237e415b805b0dc2021405786730e4e19744cb49e588f63752442c005086610b420580bf03e237e415b806d0c5227943c089fb1566021444249e58866102c4668cdd06a6021c1d981f11bf2016c05786770e321b644f2838a919b0014502481d83e237e415b800500da18b431488cd103a292e4fe8937811633fc0d9801b020624dc066481d83e237e4466800500da18b43148a4b103a21fc4fc808b19fe06cc7238103126d207631381f11bf223343148cef196a3934313862903e237e44668cef196a01a452582b70b722074042806d00b638a406683e901e602bc33987270dca2adc2df81f11bf2327456a85111451292e31382b703e237e446685b90b7e2074042805b081e0ecc512c0af1a7219ca466c005086610c4216840b017e207404281f1056e01b402d8629015e19cc33b87270e3219743438997119a27f442a8cdd0366276c07c8103142311ec6ea89ba932f0014036805b0c5227e466e81b313ae040c4db898f806224d60b18070919b0014036805b0c52131c4fd8ab319ba06cc4ec80f9020611ec6ea89b8910b33740d989d90d6f03e435b481d83e20adc002806d0c5a18a4442881d1b76299c4f888cd011633fc0d98103126a391c49bc0e901e6077a49ac00513e233744e78629011601b40d98103135e058c018832700b610b421984310f0229ac37083e1076611ec039838b1267341432e41f1884e07c240ec2b700da189c40e8cef0b7201a41718a6e903b221415b80bf085a10c4370881d0f01221606880dd132d207620582b7098e2b0a370c00500da18a431389f90dc2298a3c0c00500da18a431389fb14ca1b866a281b2898f021c1d9805b0c4e08f405785670ce616d439385bf142108f602d80871a362902002c329000a036c542800501a2036406e8e43047a390421ac63715a908f600280dd01b601b411e842703e20ca421a423d9bf20012005c05b196500161948005047a002c263806d0c5a18a42f985e70c561b846ed881d15b6107420c8def011a28844308c8b0f020d246a0830b10f921863148627110920760028ddb047a18a43138ac5157e107420c8781196a2aba408cd3f150d1b86002800b00da19bc3708d9f07ba105c7158a6a8dc3106c718881114d519be2058e2e886b29ec52f82bb1c1d001600283290cdd0016194800484a7364452d400584a6020c02d8861015e19dc38c8687000a296c5298d36800b094c11e808300b6218405786730e4e1ad440e800b098e10d449a86e11266030c0658567000a166c16640058106016c05786730e4e19743888aab000a140403a8a9507520eec1d28aa915a124d6129886114e2367c1ee8e371aa110d63158a670baa2b1449985670b3610d2499c08d015e19cc39386b50c4e13b410f828b051e0b12370c08d103a189c56442f785160a3c165425394b22184041805b015e19cc39386b5103a24cc2f385ef06fe15ec26386290c4e0bdc2b4825308690bde263800b047a24d41bf808300b602bc33a87290dc219cc393865d1a8e0fec17b8ab8926b179c2f7837f0af618a4315862714a21754562856904a624d2430c32910c1237602d80af0cee1c643548cde90c308f449b886100162374537493786520dfc263808300b624dc6df80af131e19d41d7872914c21b841fd8e5307c6289249bc81d047a189c533808d05762b2240ec00b150908f6005862b086e08f42eb8413081e1034388840b0c4e16e415d83291b3d0f9e31486271a7908f611e808300da016c3148a8b126e36ec05786770e321a1c1f386371ba60ca440e850687cf0f9c49b8dbb1b9124de041805b015e19cc39386b5126e292c2e082cc94970f9c041805b015e19cc393865d098e08f421b800b0c56175449b8a4b00d22a2c388800500ea0ea41de83b915a22a541aa839f155311cc2408df113cd0016041805b015e19d439486e1098e00141f14a8b951636ec1f3823d155210bc53f4a8b926e131c11e83e7086e002c31585d5149610bc06580bf0c4e2a2c564c289051e020c550c05b19b52a2e1f38a7f9ba618dc6e44a4b8bde179c555857b151524de00583e7047a020c02d8a75150e02bc33b87190d0e24dc525806d0c52141c241847308fa29fa49bc00b085e292a1f3c23d086e002c1f38dbb147610c455443e7886e002c31585d707cd23760368e2e87cf0ca411e843707ce237431385b9057629ba46ec08300b6189c0658431015e19cc33b87270e321ad435488dd0ace16d4499c5bf05992376526805b1a9e38b21f3c00b010601b4315862714ea10c4717887f14be29241128e170bae16ca129c599126508f6129823d1b76002c49b423d8016094c11e84c70106016c057837f0bce17bc2bd84370c5617541d9806d0c5219cc33b87270e32197436c86a907ce11cc2838a6911ba2a2e2e0843491bb016c46e8a5a94d32a1c525c6371501094e0058437047a094c51dc62b0c4e36a2129c329047a0ecc041805b0c4e02bc4c78e050576334c129498f8106016c05786770e321aa433987270cba291c46ec0750006) (ReplayFast.packedGroup 6 0x40c014862b0c4e24dc2d986db0742116c2eb4937847a18a4036881d0a0e11cc12988df11ba022c66e8cff05c606cc00d8103132e0aec07c805b0ace24dc6a78085044a1ab470b86f30cca1a2c263814313b1131e2f985e70616094c00283270c5a18a4315840d07be131c43e8c8b06912076129823d11be23740458cdd00da33fc17186290366006c08189970576016c40e8a471bae27344d58a55010a058c6c68d10903b094c11e88df11ba022c66e806d19fe0b8c31481b30036040c4cb82bb005224dc36d89bb136e20724ddc6270b66179c31585f107420e9c24483c50bad26de112808500b6159c70b8d4f082e1ab44f089bf0de6058c699499780da18ac31385b9019a248c2eb46db93ae1b6c4db49238c5a248a49bc9af0db6273a46ec00500da18a44f989fb13f227bc06d88dd0a0e120c23e89c71c6a27fa46ec00500da38bc4f8808713e6036c5008ce511b9237e11e825300da18b431488cd011633fc0d9801b0206237c51d82bd019a248e07a80eb03bd237e11e88cd19ba094c1718629011601b40d981031b4e0aec15a88a1949e20764ec89b90db7058c67a42e380da036406d8d431c250ad620a80870c52022c03681b3020603e466e805b015e19cc33b87270e32197434386a9056a0b8c325c9cd135636246ea42e380b6337a15ac629011601b40d9810319ba26bc4e782e3148d08f6036805b0c5202fc2058427086237e415a8cdd0366040c11e8a9913ae26dc043803102c6344211ec253019602fc314806d056a06cc0818cdd084e192c2b3823d1585192e315862711bd16866fc805b135e273c53380311bb1131e6fc8a5113b626ec171c1631af90ad600284271bf210c420580cb13f627f426389f884a70b8c03686290c4e094c2d08dbb056a228440e889d086e023c1fc8e1f1c8d1686129800500da18a431385a10c96023c65a83f913f200a40d9464b8b420b8c1298005064e01b431486db011633740d988a101f2040c15988d70c96229453248d780b629c452d8ced09c52296314808b00da06cc08180f919ba0014193805b010e10642bf89af139e058c09c86890e1619e405780d901a2283468689868dc318a4045806d0366040c07c8cdd00b629c456b84e3010a376c344870b0cf2229405746db800a01b431389f9113a01a404682b305120b6c06645a185c6094c002806d00b618a431386e10a0e11cc2d083dd011e0fe401580290696333c50389ef1ae210741c886db0de61ab46ce800500b6353c4f845a184a618a403686e10a0e11cc281837f05c6001419385f30bce17c446b8cdd11420c2c24582b30a3212b4254851d1bf206bc2d087e107662ac42bf8a668b4301b40d78cdd000a0c9c02d89e714e2296c2d08a2a91af0dfc548800500b6281c4f789fb113a15a41a98db9072227b436d82210de61ab412b46e185c6094c002806d0c52189c46b808f07f200a466786e091af0b8c1bf8253000a0c9c0368a910f9622841598dff010a3794314808b00da06cc07c8cdd13ce38046c588a581b2034444248a18c5a18a449b489d800a35aa129c26904a52076002832700da27f45038e091b55094e002825310aa032c05f82e3064e01b43148627103a229444e8cdd0366009c07c8103051a22842bf88d7196a382454e48d78f0237e42118a98913b27f421189f890ab032c05f8005064e01b43148627084a28b421589fd155e06cc2bf8027051a299a40ec2e304a6032c036881d1c12269240ec00505c6032c05f832700da18a4313881d19ba06cc01380f902060a343c080d901a237fc442857f143234344c9481d8816032c05f8005064e189c50389ef13f636ac0438dc7051a25e410f80d11c71192e2bf8ab684a7094c17180dd0816032c05f806d00b618a4313864b19ba06cc01380f902060a343c083dd196a367c4eb89b7010a058c690478188160014193805b0f02021405786770e321a1c271857f13b2365c4dc44e380b6138a3c0c40b019602fc02d806b0f02021c0578d251b31192e06e840b019602fc002832700b618a431389f9140e32d46d589fb1b72371c144808713da25e414780af0066359404b423d8766037420580cb017e016c11e878113b226e4042803102c6235a129c2e30c9609a404cc0cb0c4e02fc314806d0366009c146810301f2337404c842b04a50fa62bf89ce84a703742058005064e016c1f486b7010a02bc33b87190d0e094c02d856909c7279c6cb89c487d3037420580cb017e016c11e8ab9149e1e044ec84e31371026666e85e706fe17bc2bd80cb0c4e02fc314806d0366009c146810301f233fc0da83b301ba102c002832700b617c4247881d07d237fc04280af0ce61c9c33486e5087e10f42888279013221542cb8885945634344d148558c5213a4491481d80b62b5c5358a5513c226fc271c085044a058c51843e987660374002832700b60fa435b8085015e19cc33b87270e321b9436c843d1c46138c6c589e68d6f29c42b48a4687d3037402d889d010a0fa2325c005064e281c3258dbb0d6d192e0028a0707660374205832713de15a432586b79b5610ac35b464b800a016c6e3864b12f11f2e00286e1940e1ade31b8a0087d302bc33986770e4e1c6437286d91c410b8e0f882b7000a01b431686290d6e292c35b81f1056e01b43e588550dc233bc17180691c760fa2370c627056e)))) (q (q (ReplayFast.packedGroup 6 0x21c02f81f11ad6281c6dc8dc7051210644f68979051e00e417180d30c6e37420f8c9ef00be27ec04380c9018e02ec31381f10b7a27f42b3840d056a371c1468979043e08f215ac9fb03e227f420680c70192189c2de856719de27bc0028949016a030405d85f30bde17c41c980d701c225e44f58043056a078c17b439380be34d217bc1fd039e01fc1378113072608c401642b58192189c06385b903e2138a11ec0d709d9026611e82f7056a01b406380bb0bde179c313864b03ca02646dc8dc7051a00ac32985a1010600144a98971129a25444a0805f08321a2601c868381a635a2329c8b50131192e2f382f7056a01b406380bb0bde189c53f8dc7051a00ac20283e70b4315cc64444e385ba379a1f4c4b30a650bde03680c90c4e031c2dc80bb0e2e026215ac5e700da032467785ef0af6031c05d85f30c4e0ad455c8d7b09c603246778ab903d637ea15ac06d019233bc2f385ef0af618b42f983e906160bdc0f28adb056a371c0ed8a591ae618a444f819f101d0bde2f985e707d20c2c03680c919de0bda1f4c06d019233bc0f583e889c70c2c45583290b32299444186ab11590ad619482b4898f03dc21180cc85ef179c2f7857b14b217c42f3848f0c52132444f889b1ae63804555406d80da189c04682b3051a00746e382f7080a03dc1fcc42501990bde17b83e984e60f9e00289710c6e25aa17bc06d1b8e07c420242e39b8a025a15ac6290bde179c531857b0d6e132444f425385aa0332036c005013201b211ec00504e6258a04cc329013106be2bb85b481330014139895480db09cc4a4400584a601b40d7809900ce36ec11e86270c5232d404783dd000a01b415a871113f206cc01483f9085618dc43042b58c4e18a4047806d00b60bdc15a81b305c600a407c810307f2102c210842b14d20f9c1f480af010a02044e78a6b130e34343e143e980b619cc33b87270e321b9434383e913b6284455f43e9876635e21f3c05b14e2279c4e28ac5010a00c40b188d8856b0014036805b0c5227cc4e38d19140e036c20e80af0cee1c6436c82b51c960d2c1ab89f5075e0e2c239847b0a0e280217bc00500da016c66e89f31a32281c06d841d015e19cc33b87270e32197436c82b51c9600a41a5835713ea00d41d78e0c847b019c313842d057a384451d409984a6189c31481af196a023c1ee800500da02641f389f9149a036c66e81b302061b6a04cc253035e08f43138629011e01b417b81b300520fe404c84210856269217bc23d07ba001402d8a0713e627bc6b8841d01b60ad4725835713ea0ebc5528653000e095a15ac42b0f9508f6002806d085a392c0148ccf140906be11e82b51b762274314808b00da06cc081825305c633740028327035e016c17b871113b226e4532803102c6021467d85a3015d0bde11e82b51b762274314808b00da06cc081825305c63374002832700b601ac316862b010e0fa417b80af08162a4420b841907be10344e28ad7158a058c2838c8b08fa0d240cc87e885ef00141938dbb07d2016c33987270cba0bdc2bf898f135d0bde33987270cba016c4c789c4856b094c11e82b50c52022c03681b302060b8c66e88a1047a094c15a82f7098e106456d44c78d8a021c314808b00da06cc08180f905c6337402d80af0ce619dc39387190cba1a1c27184c70b42375c4e6893513551686043805b015e19dc38c86a90ce61c9c35a828f000a0c9c164859704b1131e02d89d11b2e26c217bc629011601b40d9810301f2337445288d6856b0014503889d13e627ec4f780870832036c0468005064e016c31380af0cee1c643548ce304aa165c10f82f6835f08f412982b51b762274171889d0c52022c03681b3020633741bf8a9100b6131c0d78a6513b226e4042803102c602bc33987270cba01cc1d98ab110aa140a0d7c629011601b40d980f919ba0dfc002832700b6179c2f8808707d202bc33b87190d0e1684283850308e6122c28e81af0275168602d8087015e19cc39386950cba00141938cdd07d218a4045806d0366040c67f81b5084a21542d0869d0afe36b40fa8884898f2274314808b00da06cc08180f919ba0dfc5488005064e016c2638087015e19dc38c868707d2192c2bf8e011baa2712325c05b135e279453543e987d2279a263c05b14ca27644dc8ab3010a058c23d8e4e856b094c11e88cd0c52022c03681b3020603e401385f30bce337418582e306fe2a442f884c7056a141c281848b0a3a12a428c84ad035e1f841d98ab1158a29440438e3d11490ad611e8253119a022c66e82e30c5201b40d9802701f2040c263837f1522016c34480af0cee1c64343864b047a094c4668cdd0d1218a4045806d036603e4171837f15220ad434186c5051e2a82344c5f10bce0dfc24785ef0af6021c55c89d9156635ec23d87c68d0729dc4e886e7010e362a15ac8cd01163374171862900da06cc01380f90206131c1bf8a9100b60ad46ff86e1010a348a263c62701960a343c0423d84a600140368629047a237c263806714760af443f89f9011633fc0d980cd0206248a263c253047a237c46e808b19ba01b467f82e30c5206cc00d8103132e0aec07c805b103a141c2398937148e27344d58a4f010a058c09d86830d121c9c385865d0cf2131c0574937847a18a4036881d0a06094c46f88dd0116337417181b30036) (q (ReplayFast.packedGroup 6 0x1c9c362869503eb07d40b08cad052226ba163c25b149226c451a822119f20b1a17bccdd139227444e580df19b60a3c14886c5139d04ee043819b064e337404580050c5a17cc2f3862b12b2251c17b805d069235fc09d86c514420a3c1858cdb07be21f217bc08703c233fc0e181b51a1a3374002862912b2251c6ca8941128a017401b82f7012619ac3948675072602bc4b28417191625aa17bc005051e0a4c36289548277021c66e800512b235fc4a3894d00ba0bdc4a280fb02c204ec0f4896b082e348209dc00519ba251c02e80870c5233fc0da81f50d321a6c38c870b0d0e19e409d80af08e6102c20b850712d50bde002895512b218b431481c9020625041568ccf052620f40f484c512d50b1e07d816102710ad601e800e851309cc09e425b80ba017c4e6425780720b8a10fc1e3019907e61aa837c83db037c069898a80db01b4135813c82870e64245413d800a25ba036c06d1409026602483cc80db020c0368629013204f40f68c8b0286293c53b8ab9155e017c20980e30b8202bc33987271351050e0368099027a18a40f68c8b0c5617540a18adb150a17bc2f385731a76236a0a1c62b0c52322c2ea80830bde179c0a18a850ae634ec18888ad0b3e22ba0f8c42f0af5050e3148c8b03ca00144b88a8714b62b140768271081a038c522814303e2268c14782911ac629c4108821f0a0507b604c843515b5050e52280d5052e07c209ec09900da020c31685f30bce18ac3138349027a02ec0638143149e29dc55c8a1900be037c1c48ab303d60c2c3f283290b4616645328db10595050e09e806d03da07ac0a141f18c96296a0a1c5f30bce0c2c315862d0692050a0f6c06d013207c4534413d8c5618b403683490132020c0028629027a258c5278a771572286402f80df0b420e2455981ed008603940fc85030a0e0ad429982570d361c2c33c86bb015e167416641f988160a220f6ca771432037c041862d0c52189c4c981db035e06e406588170a06168c28488b0827b18ac316806d0692026417b81ed03e207e409e8a288287132443e413d81060014314862b01be050c52d89531b1e010c072813d0a06141c15a853304ae1a6c3858679015e01746ab8d41139904f652d85ef0bce18ac212842f0baa29442bd813c8287037c04186290c56017c0a18419015e19cc393869504b6010c07282890a06141c12b82b50a650a2602f808d0c4e032c144828f19b5096e04180df00be106405786770e321b64002862904b6141c2398df1128e35046a4895e84b70234002862701961094144828f1a3d050e02f80df01060014314862b12e2010c072821f0a06141c23982b50a66095c34c869b0e321c2c3438679015e105470180ff0285095e28480e50086018c0fd815f09d9087e02f808d0c4e032c5168289051e335a0fcc4e1010618b431481db035e032c28185070a1211cc0fc8a0b1456266c4be805f01aa02bc6f8867713921c646a086d91a9228520fcc08301be087c4c181b90eca07e210fc08300be07e40dc89a3083237c405789750cee35b438c83530ad21b641c841f98c52189c0fc41f180da02641f38a2912e618ac31683490c52189c0f884c9119e166469388d083e3037c02f808315ae376c05786770e321aa41388255044229120f6c62b0106001431489591492283c4088a8700be18dc54081ed008603940f885030a0e11cc15a8533043e095c6a089d101fe33e40a142578bce17c453a848b0ad235346ac823c843f0234313821f04420a2c14f8a34847b017c12b41f180be283c046862701961094217828d14f629d410f80e11c4907b602f80830c52262c06980af0cee1c6436c81af0196141c2398df113a235046a541af811a18b43138d09051104f62e088da813301b4316862705ee023415d8289051a007411382b10132039c09e806d0c4e0bdc04682bb051a026410f802b003a005c2f985ef0bce18ac2f880c903c607942de85b90616159c0d785d70aee32842448c86835f07940f1800512a625ac4a3805f04ae03fc405413d819a10c421385ef0bce18ac31385d7035d026617b82bb0c4e0234146821f05120a3c03680830132293c53b8a1900be037c66d8cd90cdd0266036862705ee023415d8289051a087c1478099016a03242de85b90ace16fc0f681eb027a296402f82570d4a1c9c35a82c6827b159c10f802b003a005c00285ef0bce18ac4ac8a4913a2017c07f825b0bae15dc35683c7190e1bcc03f84730d16057c09e41ed816a18ac31683490056007400b80830bde179c0f681f1047a175c2bb83c7190e052403f423d800a25ac20b865283e300ac00e80050bde179c31589591502132c2eb857710fa054c64340998c5a189c04682bb05120a3411382b1043e00741478083000a19bc04c8433019a03943298958813318ac3168349010618a404c865301ca033421384310a62355c11e8a51141607c452a423d810608f433b87190d5218ac313892d04ad194e00289531afe192e02f8cda81330014314862b12b2283c54080e5099603342138531013229ea15ac063056916861948a6489db114403f41f983f2205c40a869b07be229a271c679015d0e4e2068d8685ef0ca453742b5895a12a403f423d847a29ec50e8abf01be373a11ec40d015e038c0708a0e83e3132c04cc511119501b6313806d0176031c04c89fb13de) (ReplayFast.packedGroup 6 0x220a465c087082e19aa45ac0d501be2b7a458c0f3115f079406648ad85660a64455c2270509011e023807e914f31cc61b856918c5229663c861c90ff019443f48a180aa0d6244fc7130b0522762e2889b8cb21c8a255c60f095521fe034848c8d4b17042bf86a484c715bc13144ab895621fa430c03910c119b6351866c910b163432f488380ba393a43fc63d0c4921f605c80b70b7109ee111829104f5218614b80971a5a0b2242ac1e702120572428c47d085e0e92383c4290e0d20f66958140906702a40ef482f8866324a40ec5370ab118fe31f8634902f119c26a4135820606aa097c135002a04ba408c5fd10211c1e1ae83a08ce7155c3398706902b02a415848118c7618d2407c6250bd213b2405c3f30df91fa638e883e8f87180c2a183f3098a1f0c1e647e58c2e123a3f0c0f30a56079464f47cb8c8218d23e3c64108b614ca3e1c59509c218e2196c32d0c691e061f984c88a5b082c29647658a860f32397c3f309891cae2a3802c8e5318c42e747278bfe18d2390c6430c691c66107820101991c5e2a184ec8e2b0bbc19547138e3e1c1a003cd5f000e08f2388c087083219aa385c08901ce03321e0c35507820e7a384cd831c891c0e1c6893300e90fe60f280f507f11c062a483cc89f313e423384c48dff079c08481aa8dfb119c27884c48df3040c0f081c303551b0e1aa84830d851ab60d58cfd02221312352c29104461a92183c08300be33aa0acc481078a056418386ba8be702a40ed435f806601d20e4c5510391074e0e986ac860f0c1c184836106be17ea2c7c5f30b1d0d1e07d856519ee04e219fc347067e18d237bc42307411bce21283d108c51bc61108cd50ddf33c412a46ed882219aa375c33b0c691b9e333862b08851b960f1834102fa085a370c5430869087e032821e8d3700bc34d46df8b9a18d236dc0d1005e01c2338c22304f619c411f46d98b7616e4368c54909a51b361a6838a8b5316a4066469783ee02546bb869686b30d641be46cb8a86134a337c66f0cd91b166c981f68d8710bc1cf469b8d3601c235dc423073d1ade32e81b28d6b009c128468f827e1a3c0d146b399e21592358c66100e91ab629386348d5710c41aa83a0887f036c1de843e8d5318042fe8324835f11440d746a58d6209ea351c66100e11a86679807086b7386403a435986b60d642fd443f8b82104c21f46718ce21aca343c0d500720a5c343469f86061a7602881308d37197c6bb8094858b0354110829704aa342c35a82c48d1735641c64687810234c2171c08105c5121e24384888d0301a466044c780d2131a33dc0811c3519e60028c8c8cef0ef4657407580b601d2038c05b00e101de02d807680e7016c039425580be095204bc081012d09ee042827a8347020c0d1438d80c20e321f2c08707c90e2e030838a872301841c8438f80c20e3a12cc05f04b104fe02e813e828301740a043e3810e0f8a04ac081012919d639086fe8ce71c8437b46718e321a82337c7190d0119ae393882e8af71c9c2bd46558e4e1b7a329c6cd0d85194638987088c9b1c4c380464b8e261be22c8c72f0b21192639787028c6f1cbc37e44658d961192315c6cb0dd517ce37986a28bb71c2c37845a38e161bba2d0c70b0d351636394858c8b3b1ca436845938e521a7a2c8c7150bb511963768464801f1954007458f8ca2003a2c6c64d001d15ee324800e83db036402d81ec8acb017c66f413980ba04e22b1c08d197515860788c848abf03d464c44ed8bfe1582182c60106091366313858e84c7019c131428d811a0a32142c08d05090a1e046828689af023463e428b811a0a2a26ac62909a9134e3138592899718a426b44c98c521362262c62909a50e8603483a082ab01940aa415b80ca056a0aec06502b901fe031807e81570224055415980ca05620abc06502ad10d62ff855e87cf17fc2b243e18bfe158a1efc6270b210f36313858c835b022c0d641ab811606aa0d8c08b03610e8e03483a2874b01a41d2439f80d20e7a1d3c35d19510e260248c9a864f00144b542f7800a257a163c00512b10ad6002894684b700144a2425782e607da0fac101026107b66db80708393153c01641b381b635f20d7c6410bad04ee1a28634815f037c162409b80d20e9a049c4e910a101b6144806d19ba001404d896314ee2764135827100ba293c51e822104aa1ab43798671015e07846868cff132606d404080d5052e00e404940af80da0a2404d800512c609ac5278271147a088466e89d900ba095435287270d6a29dc0cd83271432037c1628279051e1b14532409b83360c9c66e862d0be6179c09d826b04e20c2c12d80af03c2343467f82b1036a070c362809b1302021c31481af19b60f7c41941af81aa267a04dc25b010e29244d8898b146a297c01e82950442095435686f30ce2026a057c62b0c5a0d2466e825b0be6179c185813b010e066c193887d07be0f8417b81b3018e02d40d78a0f141628243958ddd0d5a1bcc33d8651015e03546f480fb056906be66e825b035e072416380df015e336c339828f0e4e1b146b18695036a07d20d7c1ed035e095c4c08cda84af262c51a8a5f052a095a0d9ccdd04b60bdc0458629036603e40818389141628244d38221007a09541c9c00f12d21ab21c4c629011606cc0818cff036a337412d82c701be02bc66d8673051e))) (q (q (ReplayFast.packedGroup 6 0x3fc1d480c50166019c2bc83af076a263c5d78ba117662e9c23183fb08022eb45ad8087082a00bc068864f132e26045da499797620c9c337c5c90c6a1d9c3378b9e8ecf01643b38d1085ff1b0417f464f86a6105406280c10ace141428184730986193c1c8457980d22eaa2bac5790bd215d24c1c0c10166260a4c7c01f002217fc1be89b28cdf06544b14515863a10e221dc31d096d07560ea80aa838706f433740ff838610ec1d4831d01fe12dc28a496592ca2f8c0dd8b6e92cb06f40db8b688a2b0ef40348c628877070c1dc83bd01fe0ea418e843b02be263c28a87d112c9264e0b38bfe8a2b0c9c18e80c10166258c10e83450e4e14524c7c43b02be070c1de80ff07520c740348065131e058c2608bca931f03fc0e1843b077a057c1d4831d00d213045d4451580d2007c00884c106fa312a21dc1c301fe10ec28a875108e60ef40348065179e318c5d58195006203ec60686a1026d261e30186388f770fcc1e6451583860ef407f875100d2063c63141c3863a070c21cc49f0f75070e07f806300d22d0428a843908760ea418e8b3f0386057c0c78af3130e262e23984b6930f018c034806515fe03ec441451580c601a4043808316762c24268877e838701a407f8063167e019457f843908760ea418e80c1016612fc2398515162608646f88b09038a070c5748af3010203ec6c5496b8152102207fc3b3076210e41d4831d018a0304031896b169e261c23984c102be140c1d98063063a0ea41d88b4f0fa22bec4b9896d12d60c9c06080b301fe25c40ca8963027704ec10e47d1831e130207fc4c301f603fc09f8b0f0d0a13440ba87d1168d261e03183b307622d3c1d484b69307065410e49818ad21eb2327c64f07c51f461a983e28eff030400d8ccc864f031406080630c52140c19347738ee61dfc11d87d092fb1b0417d49798a6e155a4bac97515be06ec5834975837a06dc56e466f812a19bc090470380c62bea006c00d00061c0a4b9c06500c62c124b8c063163525be034896f07660ee45d2496f80d2018c57983ab15e125ae034806318ca0ecc5a9496580d201941d98bcb02ce30224afc06900c62d442b48b3e8e9336d4164431d8e92257c18e879b818a030403480650a0a2594281474d8e9a1e6c3e084a10f311e6e24b849b0f351d363ac874d09261d5a4afc0c50182183c282474986420c744af806517aa25ac4b780c101660c8c10e8c1302ce0c5c3a4495f863a25ac4af8321064625bc03280c1016608745dd81730ea1257e4b5831d12de05ac4af496f80d201940318b4d160611e45a0496b8642019418e8069091a1e4a4b2c46709150c764af815f063a25944b1806512d625bc0b68163177925be4af831d12ca057c4b1896912d61d9c5cf496b82be25a40318afb02be258c0318b1b00ca018c0b08b0492d3006c00883010261259606280c10a0618a42fe86230c69258e06080b3043a0cc410c431d92be057c03183270bfa006c008862312ca0c744b1812d198a04c218ec15f003600444b5831d12d125ae0328bd892d3058c0b38b9c92c701940318b0312c62c624b2c15f018202cc190821c92c7058457c431d863a04c24afc3230ea120ce19b883292b30b0413a476780ca059c0b68b8c8dd31d9c3a846e38a8215da358c10f020a076221ec2210479039621e86b10dd1010e02180e500fd1b4e20683e306d61b4c37149558b5e15242b84953817202dc2de44cf899e33324a8c0e7038a02aa347c3eb09f103fe07f81b702c21a3a09ac1cb0269253619b81db03be040c66646bf83360f7426546498c921afa4a4c86d1046046c3f949478c82115c299477980ca018c10a81988ecf1d9c08d8778928b01940ab80210199250638e86f50aad24d630b85fa9247191465847a38a72155a3c3c3f3080d1df62a084348eeb0fb4202476f8b3219ce29c86730b011da62cb853b0b010de619b80a905590dc61b8837900591b46047808d0da11d8e047808b09951d7e17385d68e8f1d1c3d1876e8eb7022404581dc8e9702fc05d808f0116237c28284ca8e8f1da43a38319066223441a0874b011202343ad8b79052e30ea3adc319066223441a0874b011a30641478013004609442ff8331027623423a5c32904f20a3c0478013011a008c49a892304a21b2c3c3474786320c7c3b48021002604ac3a387630e960ca43aa89408e970cf40108013025602343ba874b023626b409d47478ec6008418f8013063204ac147815d011e0224046802301161df413c8947128225145ae8b6102c21d7c3a386cb04a21d6c11d8b62928f0c7c18c8021002604ac194877c928b0a4c14a81bd17c209b45ee49418112022c5ab8293052a2e4c1368b8e926f1c743608724926b0224045829505222d9a496c08f0112115c20248d78a7215623bec08d11ae1df40dc81bb172d1df646b8089011a2d640db8b6c8ed3023c03647558ed21d5408d877c92470224046808b16c62f941498be68f470cbc044808d0f451b2613c832b0b06194436448d7811202340458b6517be06f45c847a385b20ab20aec8d7017600840ae88df0f450cb6300832c91af235c26e876891bf023c04588dd88ce132246bc0210176235c0aa48db8c02331246cc4510a65235e044808b02fa05e40eb48d18112022c0ed48cf845a08bc2fd441988320d4c2b48390871f15a41c748cd81fe) (ReplayFast.packedGroup 6 0x18c3c2413d80c62d3c09a84e10e0615e443f83a900c60cec4d787c5027a32441c247c580d2018c5a14689818a007c2d2ce4b00d915e631885070a5d025e031809715f6025c2bc83b51761025e09a80970e721a2431884e110fe0ea406280b300d2019c032826d0a0e14bc23185cb0aea16941da8c3717ae31cc23d85690f89169603487d307f601a40328c67184a2f3c6068c5b083e1692344c63109c221fc1d480c5016601a403280630a0e14bc23185cb0d122cfc3c2caff162611dc28787c08d13019c034857509c221fc03280630a522c04594895f08f61f12294c06308ea1f042878b1a812f025c39c42c780c6147c3444097858e0d0c31782890752031406180b300ca1b7c231826d05da14a414788cd0f0a22d41da8401182a2f5c6158097170d1e1609a84e110fe018c5a78385826a0194031847516362c141c283150f0923360348063168601a43e9840100d201946068c25179e2e0c04bc0d902ce00cc66a8db3012d1f4e62783bb18c50b1e1d480690fa626bc16388b5153e0eec54448b5875e0ed462a47d3851218d228fc3b50a3d1ce603480630e7219dc3e988b516791f4e1da8b4a8e731e6c45a851f876631b228ac01b00220ccc19b812a826b14543e98993026a1ce41da851f0a0e019c0328c15186e343c5eb451f87520ebc1da89590a3e23324acc9af151d233600286348e73264c09a80690c9e04d43e9851513261ce42908069181a01940348bcf02ce03640348065179e019c67a8c2e8e73147c0028069154614bc28386348a3f01a439c88b50a3e319245ac0690c9d1ce61d983b518e2147c6364135932601a403181351686018c344cb4f00c60ec45a545078312006c008830103a204aa09ac99300c604d45a741d5816600440ea4135826a0cee034806316860c9e03183ad16710b1e034806312ce25741d6895a826b1f4c28a8993135a148428f85070752006c00883fb080226bc6478301026a09b446688db0266030c00e833703960a1403188b502be256419d8b0d06522cba09ac3270a2a1f4c4c989ad07f610041d489af058e141c64784570a42030c06080b30e7204d446682ed05361a244acc06900c62c241948b2c8d13018c02c8b1b168e2bbc5938689161d23360318b348e73019c03189588d13021c20a8688867701940318b05168e2c3c23c8087082a2332163c5210a0e0b1c19d87388a0f0314060806900ca17c42f386290916141a19dc303003600446478331063e04aa163c063058e323c19d8b34858f018c14482c68e730b0439c832f05611ce64d88063116a01a403280590e7226cc4db8b1f15fa2c945888b2103f6105468049b7807234bc04b41fb82d207ea4d9c063116a01a402c8ae915d6105466d49b18186018c00e828f050a26c4570829115c526c61498297163926be00f80110bfe0df24d6c06316a5264e4c9806316a614543e9851b031e018c09e88da9357006c0088601026126a64b48634934b018c5a549938fa614541938993075e0ee40348065134a14642928bcd1816063c0b38750934b01a4032801b002231745e4818f0a3a04c40968c07060606d406c8167134e307a4c9c5150fa60c9c4c9851b1355264e0028069132626a429385231349264e4c980690036004406c89ad031e04c40968303036a269c61149ad876631bc29189ab800a26a60c788da934f1b1466a4993800a0ea40348065003e006c008815f13260df4098812d0bfe331429385230a3626940b38bcd07662f424d2cc0f0766302a4c9c06900ca26941d98c4d178214744c949a5934a31445e1851d02ce30024d2c5190a4a2f140b38c029337267c602498f81be26023e9c3270f4919be1d78c548c9f317c1de8c628a2b15e4031825b064e0ea406280b300ce1c0c1d983af076a263c5d88baf174e2e845d985190e7e118c1fd8401175a2d6c20a864f005e03443e685690cde2ed20dcc1b90d350e160b484790ead0c9e28483850e061454284831d070a0ea40348063064e1f4459f45158a121452193c31d08720e1419387d307520c74260806300361a7c59247d3831e0e143cdc063169d1e564b186348ee706244cf432784660e141d480c50166019c031879b08c60c9c2e582748b9b1504276432787521e6c06280b308c6266c2e683a9064e0c743e880630ee625b431a477380ce01a42ba833b06020b743b9849f114e1e523b9c23300d201943e98773070e13b43e489a38bea17a4245499b80ce08cc4cbc06304e9236e00d80110262236c096479b81fe0c74031879b08722d224c0c05919d516960438d12870b260407f831d070a1e6c3d684390b491eb61d783b518aa31b463883fb0c9e31aa3cdc3a90f59169606280c100d2318428286130f350e164c080ff070a16923d6c31d0fa116961d4831d087201a462f80c50166118c5538065179e0c9c18e805918c6063c25f8473133e303406c81670eba1d8439b8ccb0c0a1c6c63b86390b4a20f21c2c98101fe0ea4193831d018a02cc0328059075e0ed44cb899b18aa2a4c629818f097e118c239899f180a03640b387ad0e6e0e1441e499f9306258c390499b876a260407f83a9064e0c7406280c101661f446368acb08c6266c60a818912c61c8410e499b876a0c741d489810fa203fc6368401170e03441fd8c6b082a021c032899700b2059c3d683871079265e3e88bd69303)) (q (ReplayFast.packedGroup 6 0x30f41948bf4854f0a9c1a0806900c60bdc06180c1016600740ca8983042e149c31a8337050a09b40348065179e309461e8b8302c60a543a242a7868201a403182f70242074c32784010fa5074e06080b3032a260c0e98216824301a4553403b807601a4606403b807603fc3e282a70002036401882cb038503fe28480fe80770a9c09087c5000201940348bc901f605b406c803107521ce403882cb0cba142468a813708e600ec25c430181f605b406c80590cba198c68a866b0b4204dc0fb84730a12139c21d42a7800206d4153801b018206aa153c1b700d22fd20eac0d905950736060801b039a06aa0e1c06500d22f3a090c7c5000205b406c80310752031405981d508c604841538301038601a403182f70dbe05b40188b83188605ac6d981b2838701a403289d5131a03ec0e14301818a02cc1d4846300d20ff4553806900c60bdc31a86df0b92319c0b680d900d2016462d8c430e221ada153c06900ce30ba150c66d02d5048609087c5000205b406c803100d201c432f8d7702d62e0a090c0c501660ea40ea84630f8a00040b680d9006201a40618065003a10041fe82a100e2197432f867f07220a9c1428301178203ec0904301806201a4033806500b230bc5e78c5b187a03ec180439181b201a402c83910b96319c3888c5a8723019c4cb41d58f8a00040b680d900620754351869883ab14243e2800102da03640608069003607dc0da81d5035625920eac1b7036a05b4034806305ee04540608065003610041fe82a1072206b437e843915122f0464781d5189a066462584770ead10e61fe806900c60bdc1dd84390bc62a7c28c84c488730454032806303aa06643a8439180d2018c17b89f717de07541dd8bf2854302cc0da8011015606dc0b680d900620304034806700ca016400d82a1054e06ac5f88be917da2fbc5f58bb7069e335407d81f30cbd03fe28880fe86030d3c0f9416b837a05aa0f9c085044a16320e5c03702d7034c04a413b8c2e0c2a09ac49100d201943cf848d09c213c4096c31d08721e92095c0370376048204bc1bd0d2d00ee19184b6800304d404b8001027604b42bc87c500c62ce41d485070836110406280b308c6019c032806300b2006c008834d15f62c140c7847b0ee62c6c59581f30b9218d4180816b02562bbc0e5808100761a0c58741f380d2019c031857516aa01642b487cd0eba1d041c88d5d03e6357a2bcc0010276145603480631686106659c83ab169504b609d8001012e01a4031812d1686018c59c80630832149458d441987562692096c13b00d2018c0968b4283ab148c31a416b8a2a0752096c135000204ec04b84410a0e05ac20c86350a4615e400d818f002204c4181812d0c82191420d80c30166018c39d896b05da179c5918b330442263a2f3c3ab167115e6031896f15e9141e27080c5018201a40328063003e006c2f885e70c520ad47258ccf091e11ec33c87be8883018c00d80110c02250c0c781308833018c57d818f12d105ae09d806700c62caa09dc16b006a04ec04b841908821494291850701b2148c284800500d2019400d8011154e2eac5e78635031e0c040958529836a0b2a283c00500d22e64509818f135111061d4813b012e01a45d58005031e1f4431188da883305ac1dc813b00d2317a165c16704b71b14038416b800204ec0348c4e82770ecc1d7800118a60ebc000813d012e0ebc000813b0a4a05ac0b38c04827705ac0af83b3075e00140008097075201945d3813b02ce2f1a09dc9ab018202cc12d8c010a0e04ea12dc9ab018a02cc4cd846282d7025c00083af0ea2063c5d3413d80ca2f1a000c097026a13841d4801f00360044000818f06fa04c418184ed031e17bc0b588db0c4612f2000c1350596106c1d489af012e138406180c10166018c02c825b08821064294847b0e062ebc1fd840108ae14945d68b5b173e021c0b3813d00022e545d1834305da20cc356452980ca2e3220cc2cb026a019420c847b17191066220813505960ea420c80968013036c4c080091b150d0e1a186ea88331c0c031825b083626bc06280b300ce019402c8baf17422e341fd840108c62eb45ad8087005e03442948419176a172c5d180010ece057c4cf8b9e8a53034404380591a351106165806307662bea1c2c65708810b2e03482cb17550cee1108254859701a403182f7012e04d427083a9003e006c008818f06fa236c0988623060612f40b584ec8373166c2b5416b80d201942fa85e9091d04f60b380d90371025e39c8065027a05ac1da8bd7075204d404b813d000a0b2c0b583af076a2564270887f176231242bc833b1922059c60a416b80d2019c617806900ca2f3c04b8069188604d404b813d059600142708069070a05ac0b38ba9153e30242bc8c90870b04f406d8cf48677106c02c847b0e7a000606d866b1106197400080708597138443f833b00ce018c02c801b00220b2c45a8bb118920fec20080db18d62e1c465802f04ea19a432e8095060601c40da815f02550b2e270887f06760ea406280b308c616fc0348059003600445d48c410fa6036c1fd840118b22e040438417119600bc16586690cba025414b8071036a30840af8ca486770ea403483b50e9a0cec3e0850f17560624606433b8926126419187ce827b1c0c09a84e110fe0ea409e879b0e9a0624294806900ca) (ReplayFast.packedGroup 6 0x25e000805902c600741d780310022002407d85090a32301406c81b30271016600880070012000400e83a900c601640b08689012e030421b8525129602b2061c5e30bba123a060c0110a29025e1d484c10d120ea403185fd083210dc0564081812e12fa008c01107520024000808100b2058c34489af015b018c5a581211635025e0e1831c810300040b08059800e1d4200fc65b0c710046000801102c2001c07f8737003a0584061401b806e025a008c01d07660ea40038009002225c44b1801f0d1226bc31a4011803600741d983a9135e001c004806300b21a2457780110422074a02cc3b312e100ee353823c8037007400380090036000200fc3451305006e01b83a9135e0ecc00f80c50122006c725803b01ae020420780c1016601644b885270c6a0cf410b81b51acd00ee1d484c10c461e544b8401b886e1012003c009000e06544b883a9003600240968001003a001c056803b086e10142568509081e01b44d7815f00c604d423d80c3010e020c5a28b0b0a36073431a40c381c203ec02c80c3037e07da09ac0e100b21cf441e412d803a00040048007003600ec207819502be0164096847312e2038407f873f107904b60968009032a001c4b8412d800200740048007003600ec1d480ff054a1f0201dc12d032a057c0318059163600dc04080fb01a600ec0b5412d934a018c2008aee815b002400d83fb000e06540af800101f60074031805907fe086c0968135162a06f406980ac826b000401b8007001206540af80d712e203fc04b412d800e04da01fc4d10359006e0038009032a057c00080fb003a018c02c801b026a0a241658971058e0ff401f8b3115ce037c0de80ad839600ee6bb803a807f0ea41fe80fb00c6016401f82f709c20c7409680ad007635dc0b58aee825b0ff4031829b15ca037c096429b80b20a6a17bc03f00c6016417b847b07060a6c57642f781f6018c09f86851aee05ac5728aed08360a9a163c15f032a0a244b880fb0a12146417b803f00c60ff416380ad0836025c57642c780c60164163829b15c90b1e07d806301be025c1638aec85ef018c5988b3701be11ec20d8882859700740048007026a0a2400d819502be0004165841500c62c6c03182f716690c0628484b685ef037c07d80591a410b2e0318b46858f11ec153c0df11050a9623d843a8513086c043806307fa2d1a10dc081026f018c577403b8d0a00ec6e14135800e1452096c0fb1316220a061c6990d2a34a4335803b870604fa00dc00700120074000851500c625b400d85cb16aa019c034857500c603ec033805904da2cac59c8b270ad20d3401f82210e820e4c21e401b8752065406280b308c6146429184ad0512030c06080b300c6006c1a1863505da0cdc15281ab12ea1dac23d8b52800f00240ca801d075e001c01d812d08023012096c03b001206540338bfb007600740008031001203ec096819502be01645b880d1026a09b45fc412d80760024000819502be2ff407d821a8077001c00e83af0002057c004812d01b200c435083a901f600ec09b831d131504b606c803102be03ec28485190366025c096803b171104e607d81391a521a640fb81bd16fd06ce06c84010d4204e601d8c56825b03643504007803a00040188009032a057c096813901b20a9c003807107660ebc0338c2d01f60314060865d1a2a195401d8137186611cc1c0838307fe13fc61884c307c5001e00380d907660ebc01880fb00b2314c61380710442197432f8d1507fe04dc6348381010e1632003c059000e0ecc1368c44800f036407d81b30cba198468a8d0b026e0e1c1c18006854f0ecc5c280d900620ea403881bd01020c0209ac081026904e61d98c10826b088409a8cd50702221209ac0d119aa197468a813e825b14241d783b3032a04b46228c530766304409a81bd170a0ffc1368c69184e021c20a8d12826b036401882ca825b036c018815f01f604e40384009803a0b1c096801d075e0ed462a801d001200040968135076a100460a850902c600c415380d90182006c29481aa854f018c08a80650332075c3a181bd036e2daa09ac009003a04b400081630a4221fc153875708f604d2153c001022a00243bc852110fe0074096813508f61e4a09ac01d076a31c2004c01d026a0a9c09683a9018a02cc39c83b50cde0fec39f8463076601a40338c3718d610543d687cd070e229c2e5800918910a9e270847b10fe1f0209ac739003a04b41da800102c622d42008b8701a2137c34d412d803a0b1c000879b02ca007423c82a705ee04b4290820b10fe1dac09a84dd0f7d04b609687c1093e0c8c3e4412d80d2019424684e102590bde03480650eae1234270852105ed0a9e0b28479022a01a4032806303321d5c24684e105ee13c419384010efe0a9a17bc759063a127c3b042a7822a018c4ba81d70e850a6e01b808102d6034c6e241c388f61d5a01dc47b027d007601d87c5000201a400e8c4300021f140e180fb02c601a40338c2f043706cc09cc65d1a2a04e2008c0c10166004410b8219124602aa090c0c501660654292899f08c50076090834100d2018c17b83a901860304059806700ca0a9c3278391003a086c10b845702be325c14d8c2f179e0d1c61e401d866e00721c8c0c50166324436f8462803b01a4327834100c60bdc06180b3003a0bb436f81c7050a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac43246df8dbe22da3ffc87f01cd13a6274892687270e4c3ff475f8ff61d7c48648a5835213223e9c7d3118d075e0d2812303fa075a281c4e105ed04ee28184fd03d604ea400c0a908091cee39d88c68fff23d427589008ef31de440084eb0ffd227e1108306913b069c2644105820a041c2fd488583b6220e05c80c90439135e0f28504840f081c26b487f83ca076243cc21d03ad21de2a182ca907b24dc41f409d8e32033404e894c8ffb11bc26a47f789ee054c24742f785ee261a386c5990e19131e26385768fcb12743fc47d3917212743f346258c4a10123e8c841094a1f623e7c4a50fd91e5601087948f9b210c24e87d88f8b23ec24e87f68f8323a424c88fa8f7f22cc24c88b88f5b184c2b9449b91fe1fec24d88ec8b0f09dc1ee85868f4b0d541d1479b8a7216023cbc4a911b11e5600981310eb510ee37a843a8f27114403e84b307b518962158708896318f4258862487d311441f440c18a9603023abc54d0ead1e2617b86ea8d07114c34146e58dca18823c2c0e31a391b9663c88d68bb71b9406644ef89c6176c277477f814a077a35ac19b03b1014602886b489cb1394274892481271394049477989ca13a43fe46df89ca1b7a3b9c5390b05141e22285068edb175c13783d48ed71224245842f0a051da60ec81db0ecf012c0984761817214123afc4a111d91d762cc86d2849f0f741b38402825304a412783048eb3013c0ee437186e210d23a8c6130ea11d5e12e85768ea30e642bb474d8b32170a3a2c24d07cd1d0e44f861c8e830dd421a473f89b6238a39dc73b11791cf643a886b093e218a39dc49f11651ce621283eb08051cde21585048927136c43443918e6e0e44249473791ea243424c88e4892723fc24988ec8e5b14ec2cb85828e5713a427288768e3f09b41a447138b32007a388c0b10176087446840e783b20774073821c8a47148c20347038c063322375c599130d1b9610683488dbf13a446446d3913a20fa362c59b0b851ade2bb85730d4710c41cf463989d618e2350c23b0d37180c41f8c7b0e3a17644be469789d6139449542438a8e090c276423184ba1534118469589ba209a342c4dd10d11a0e321875e8cf7223426d888e8cf3211426d88468cef22943d1450d8a1a22ea337c05506f919b62cf86090c7119ae2ee85e10ae119a613685d68c6f18dc38d465b8c9a15aa32bc5370c0a31ea32ac2e90bad193e1f384ed06f61caa31fc4df10d5188e6e085d68c3f37342eb45f181f60a9a056c2e70159179e22b85308b93115c29545b588ae173a129c2e904a516ce302861c8af318ec2e7456384c215da1b2c3650aa51086210842d0ba914a621685bc8a4f1084231431d865e0c72291ce450842102228fc0010f11146e0138029051a032c722451583361c52288c029003204c2286c4db1179141e22a80cc88d311a401644ff8c8214aa273c2dd0561135e0fe80cc89a30d9472244418c8a1102267c2fd198e20fa117c22f044e13b20a0c60502821da225fc43905ef0bdc39944b986ea1df20d6c1090359125e07a846288831144295443d8e0a10ee38785c2887318242cd8638883324742cd891687c716642cf89188727139427488f2854b16641524391892a127c470438f88d617ea1c1c46b02a21f921c0c6410a610d3e2fe863e8687031c10e43278e2a1cb4392431d85b20ac217bc71f107d0b3612483e68597092427642b980021e5a114c22905720a32163c4950fd90ad616d82b082b30564286851714450a962cf887885430aec2dc4159943e144456340e581ba0392069c18502b1006e069801a837318240dc429b869e1b4a144c05f1abd095e06c82568017036c005412b81fa04aa131c0391b0107ce02f81f284b722d43e9421b883a0e3a0b5c0df059902060f48080807f07a401f4037806e05aa10cc2bd04c507de07986e483df034433d40ff83d203fa0e9c2b909ad073604180850e29072e21982bb0199070e217847d078106ce00a802906f90506389861e827b059c67a41398b8e226c3104137852202ba09ac42d0576162c2db412d8fde13743eb412182422d2c33b8b4e8243147c32740ff8222133a062ccf7028103062a6802c803f180c00f40b386aa1aea056c6430ba9025e1148562810310ac268850280cf153c1f883cc80c716cc06585b480b3013c055401d892e127448640118432248c10b40098c0a14dc4a0861c800f1e9424a879e800b15a411e400180ca0074002800112e60ed45eb4001800a0074000897307520ebc040806500c60ad400381211779000602c800900ca001400e8001022a0ea40f78011075e0ecc040809703be2f4c0328063056a0314059806900ce118c31a85c916be2efc5ed8575037a15a43b64097875e01940038401178d0166002801d00ca018c02c83af16090166002801d0002004403283b317a618cc0328063056a0ea4090813d177a0194200803101b205b41508b5e8013001400e800100120164008408180ca26bc4e940598a4a01945de83af00ca01645e3806508022d7a02cc16d01b200c428481bd04b500460328063000a2c12004c00512e60074002800780ca0ecc5e94005803a01641d783b30022314c02c8005000e00241d48081024214942fe84c08103001c000805902c61cdc00e83af0022002407d83a9012e020423984c1063a301420d80d91105) (q (ReplayFast.packedGroup 6 0x9421cdc54b073615da1fbc7d90743128c42343938f9a213a1c7c3f709890e2e3298724847308e43924383896614b21c0c0e30822336a0b1c5390c9619440b1855886d716641a482c10da50cd621e858086370154466430987f2108c242430580b6378a16fc477027d0b4620a83530715095e2878256807f042401f42bf869a0eb41b542b98b160a82131c0db00e9001620e82210009097e11d881c8497142c2e1422f8b8a075e44d861c834b00cc0724187881e03920b1c773046609dc154414f8c860b842e8414d919e0a320a2c161027d04a60548406824b1914673412181aa098a088c0d9134d00162b4868b0009043616f82d10199039e022807e817703d46d140b185de046c6644093856e22c2040c61f0b9d011e06380c90b71002e2ff800b066a092c2768319063617bc2fb87cb02521c4415c81248017002c19b80a90492139a005c00b129a020428f80468103190422b86230b9e1df421a84030a8614a2023c00b08ae24b432085d705d2020431185cf129a1d141218373005a024c25e804709ea10c41c18324812719042eb82e90102188c2e7820b024612b41c08c9f086606940eb814507fe17b411785bd0b9a150413286b68103190429585330402327a023c719114e0332010c089011e101a005c2b912c625343a2824300161df41f384350bea17dc2f485450042011c0408093005a1ff439c850503d6042c19240938116023c26440818982237c4d180bb0059011e005877d12c625343a2804709fa0e44260839318e1011e12184350a8a150c2918089005a008426080470649008638386f70805002e4b184c1129a1d1412183730162002c2fa85430a82157419280210ffa06a41d084c907fe0fac0238505018e07942de88da808f05444d14021864a0a2c2f485f70bea02c4260804707220e8c0108081012604040a680e70802116443c40e78982101402180e68127024c08940e782421cfc472409389fa0e44260830b04be09a413580e7080224043ed8093108d039e27e8391080a174c09081cf0b7a102c36f8c29187e2f545a68c13010a344a040c3ff09a21ca444240218bd217dc01081a50212040c040830b04d6097c2248405024207140b187ea81030ffc26887291106077a023c32502a2122c1d084888017258c00582430e8a25341b980b108de06a426483eb07e60fec3fe85ff008e12342d681a90ffa18a4010861309f60414073404789da00842ff832511a2141406385bd04da174a005c94d0e76090c0238745129a258c1b980b10bfe002c2468613017611ac010848f00da17ec43f83248017020402389630015042e133830a801713b42608243051613f4136827104ce16fc1c9800a8103090c3a2894d12c60dcc05884c1010202ee0a88324810311ac01085ff064a21fc30b8681071d011e04084ed048625344b1862711b20c141fd83ed12b20a1426c85950e76090c3a2894d06e602c42ff8047021a042c2fd83090649011e121894d09820dcc3a280b107f602ec38383ff09da0084192887f008e11c40ee86310cd1011e1fd8233004213040898111016a011c090872b11de136c478411189fa0fec11984c1019a0ba42eb87db0c62061c27440bb804211ac05d8101029e039e07380cd0c62195205dc7070176122a040c94d0e76090c0408745129a258c1b980b1020604240d280210222130415f848d92860c9215fc2430516066c276848d04da0afa246c2330b2a254c023821d02c61de400f8688857f174c15f84488223044408481a509821dac05dc617064902061218745129a258c1b980b1021213b426088d9060a0fec0408707091a25643b2828509b2165446588c6816300b4495808b011202c405d8878857f099c15f448f996a329c24745ad85aa16b42e94963929a257e18a887a8e530fec722842d0e5113a639584e88bdb17ac2f681128e8b0dec3a2495985aa16ac2e9494d8bfe0cc432182e7197a18d42eb843507f601b20c3c3ff07f624c40c381209287185413086b692830cc410881de89f3131426484f903d2033249ac6150aed232e1c9801e8a8f232c44c42458a8e09142764343816e0d0a498c1df03b6040c34e492b80a604c2224c4491c151a5e1798ccc89d31a5c2748930924f254c2ea448d8e0e0204246492589e2205a324c6490b0523662a185cd0b4e0c1426c81d311b1049e31881de80af049c02b48cd811e2332468c62911a124064808c3916f60a5460d490192020a4414b8b7692032dcc1498c1691a321fc46848dd91ba132c474c4250a09236e04783e70c9e0fec0d4872903b523662ba87ad074d1ff60d487fc91a3119c49a480385660adc26c47df85660a120abc1e702ad1f6e5fb8329187d05560f3810902a91a2640187df0fb609e419345a58d12076c0ef808b0b4a040c029806d119b0d5c016416382c62e6c57b8167171504fe07d813e82c7058c580816d1771058e0b08163162d1a06340848a8b4b00ac0138629199a03242d248cb911e127c44447378e6e13221d0c42f07411d96248848d07210c162a1876509a6089c18248c987de100a005cb4d187e311c0058c34916f069c26a472b803e330c49b872a916b185443f85fa871f185c1c7422f8a86134c117830589a616ac142412589da17dc2a28547060a0494016487f85e221fa453c4f7070121fe179802c90cb1fac25188e48e57) (ReplayFast.packedGroup 6 0x9fc04e401b8e3631dc391864d0bba178c0dc843906fe1384242400f80021b7c24885ff0bba18042f189490dd2006c01f800f0e52129425180690236206c410868b0c96209441485370b66166c39182f70c9a13840dc837f090901a6300831110b5003e00086010fba000400d87d7007e1244007868b0fd609843a9874f0e52046408f86010bfe252434d82370ace17fc2ee839b14ae08f4353858d06d22a4c1be804f03822672007c0010fae1d4c3a787290232047c30085ff12921fd430285370c3a1c7437a881d00120be411b869309ba0d44232800e807f180440688530002046c3f1401b8c021fb440f811b10cd001e54980550e7d000618f800100d201e4003873f0bfe0df41ab815f04e606440c08aa7156a2a0c51389e3010e10542f840078002001c00d8273032206045498a83144e278c1d683b701be05145538ac11a52158434c850903f5006e03488b2800301a40af812b12da000400d803f00ee198c2d18ac10a26129a01fc3bb077a2a3200dc06912da000400d803787762a4a00dc01b084601a44b680070256057c2ff86330bfa180403b86630b4623b443188e7094e142434d86a108c608cc42080f71c0d006e034896d000204ac0af801b00ee197c2ce8a93057e2a9a00dc49104b50006003812b02be12442ee85e306ce000400d817d0abe1224059815d012619741da8d1513aa0b7c551401b88020d9c0af801b076a00fc0ae8a13131a197c6bb8036807f18cc200811503be12440cc83fb02be18bc2f1842301661b0c344852f098a118c0d680cf037601c432f86631aee168404a897b04ae266200dc633080204540ef849103320fec0af85e300ee197432f8d051aee00fc05986c30d1213140d6801a807f00fc01b8148807f263416889908003057c0008ac1077a024c01f83ff01ca080a01fc03f0809024e24885dd0bc605f424588e0807f124408a85dd0c6618bc2fe85e3033214cc0ef8391090a00fc00dc1bb1035000624880010256057c08a862f0e7e005c009804f00aa10141d387070126066429986c302b223941de8a1b00362652049c31502be12442ee85e302fa122456083bd00ee197c3338d770c56290c04982690432048454140938bc2177413a80930ae50486090843f1341057603b8071077a0ed40688a9b151210044c6412b806225b2034c069025605720acc49102b205ac50d40e5806201dc32e8d05030e0b4454d8517081a03920c3ca97155a145c0c342039426252c01880770cba341416883ff142d06de350884682d7143c28b8abc825701f408a8491062a06642f18a27025606d40db8a0303ce21540d68203090613141fe83ff07b504ae0af83a900fa25b401880770cc616842488115033204ac0b5848304070f5c20083d882d7045424884e9103d057603e80690752057c4b6803100ee197c6bb8a27006e26720a4ca1305a2285a09fc6a1100904ae5698257144d022e1df8a9280d312442ee85e3117201a40be848a80d3022c01888b900d2120c1d4815f011601dc32e8d15027d022e03e896c80d322e424885dd0bc605f42444007892218bc003831f011601f40d7845b0f8e194c0a4852b07b2173c10180690626024a045c00704261244317812b0cd2022c0b58329019a05742e443298c5e080c184c4f70a5d05ae31784f5089e14aa045c08b011a280c1948a6c82bb138418a815d0b2a0bdc39c415d8c5e0b542ea8457000d04ae3df812a800300043348798825717f447f4007800e1d22032c72b0cd217742f183090199001e109815f09220ea403e865312da00c403b865d0cbe345433f806502920574003808b0112280c095899c800f12442fe80cd08f2001c3e4415d83c604fe09f89e28293057c31782d50ba20aec15e8a6d14ae0d1c0be89e280cb057c1d4807d12da00c403b86650d7a124432982130b7e04540cc8a27062a01940ae8149019a0b540b58a828293289c2488115033205240f58ad30a1e23d2109c491042619543a442138c5e11841094749862a17f42a3470b8c5e173c31186690bba178c64f80cd08621212189c70b06251d0e02481f88e7f17fc0fc47398bfa2262395c5dd0bc607940f1848888f319a423c80cc889719a4317852f0a6613dc22547298bfa1804388c8750ff6046c41546df822a18cc300875b0ea91a2e33485e10bba178c1cc85710aee122c2428261057a07ac219815d019a01ec28383d88d1317742f18149091207940cc46558c5e117c32a46818bba178c1ca8485084a0f62334c5dd0bc60194034848a8ca718bc22685cf08620f62274c4e903320c5442a464b8c5e192a328c0930b9d192e22d81af0fc21f1a23cc5dd0c5e178c05c8395089a327c2424213842614ca23bc47908ee2a8a30fc615061517b617782790655174e29d85970e8516b61608162899b11f41d3436386c6133472240938866024a2d3c6290c6916062cc85828a5335dc09045238206041c26a451f88ae100a285c5a70e0113f604682bb017513a631981d889cf034403a44d185760a321d2c423074906f629580f50a5d06ee0dd89e9037a25da0ddc1bb036e25ea0ebc1d70b8d12ce19881da891f0efc059448d86a610541c6447183d206aa235c1eb02b5055e024809900fe0f3c29941098212055a1aec045026107ce214835d013500ee0f9803a88b3036c3a4807488930844192443d80aa))) (q (q (ReplayFast.packedGroup 6 0x126e1f98700890f1c5465f861a873f092416e83e70ba2091438b85d708020e7a199c4f702e106f62d8870080230cbc00888bb066e0cbc26e881281630904123802c80230cdc199832f0936128449284f1090e004424880b11032201c3ea82ef01d61c0a058c4910fce216c05888c680230cdc319862d0c6206f429781e10021121e19b84a10c6212b424344a1865e0cdc06f449b866e0cbc25580de88ff18fc404437188ce11fa179c5f705e60dc223fc47f0989121e07286fd09e214ac228847e890709ac18540b18c0602c223fc467102e1bfc2434479879614044d141438c26050a072c3ef01c906b620781ac805f00bc27342b9885a0ae2180c3d1060111de0f38ce0827710cc09d447188261e12235c0d510c111a631685a488cb185c3fb436986d2126a059c3a701661012095c18b0255113e22883750805112e32085c888930b0421b85c6887f18342e682670dc510ee19b881087ef10cc2dc43e5822a1ad2166c37505990f6e32085e687b30f6449d859f12790f662cc859b12710ef635684ca876f13e41fa80cd076713ec45b43a18a921534146439f89a20aaa1cdc5430e82002a1cac59908761e8a1c8c4d3079a0db615d85ba865b1914196436986d212643e743698fd6127447043638ca2175a1aac05306f90896079821c8077089401d43518b361b4a00dc23b0dea1b0400d8558853f24dc66141c182ce07b208dc47f08d503ae08d8812809b150c12b81c10f0e089c026829f01d50d1e322863d064906c61ba83e6835706ac0d881e909890ca6013802b0c9e0df2193c8250fea046c437404b83b6012c0ec431384f21cb2083c10708d1050e2578142851700ac142828b0576019a180c18d02550bee313863485f316ac2d442df85ba38ca162c829023621ca00ec01d058a128c47a42c7811e10ac457421384262df45ba829116f10b1600e88fe857f1394497425f8ff60b1c3f8425b8b2e170a12cc36707ba04a212bc3f309a503ae05580b701d632dc143423d8492173211bc3310e41086619883488427084c61d82951839084e14b82931831038607086ec8407018c2dd842d09a507ee1f6870083eb125445c41ef86aa0e7a0ccc6e7033107062a183e08007098c001825480e703640b980728377006403f41ad87561b3204dc4310135067667882588333037403a418788560d8a0bec75f10ca129424f87f082eb0fdc427417182a6185c244416b8fb2201408d882c82cb2b64553856914ad05760ba83e482b311cc180414993aa2a7c4da84770001013e027873e828b0c5c190887a825703c4073412180a607d208fc6d907bd04760ce8d02823309ac2bb411786221d1a086c02b00520bd2072c02908da132423884c481bf22f426f8812801f0cdc00740cf881210141b383dd0edd01de4b68077158102766d981ee812717f4490400787660ee4003408b8bc217741cc8562810f18bc2eb4007800e2a9a03bc3b3154d01c61ca848a80d3037406d8a78807f391c2b9401b8bb20bea007c10d0bb5000600086df092217fc2fe860100e2003c3ee886710ea21b425184a510d6218c325868b10e6006c437400f80ee00fc0078001092217fc31985fd010e1fb43f987fb093e1fac34587f50d42195c03487d8810f00fc03b817109462a0c2fe85ff122a003c0da896d04e2290c11d8687109e02a44ce4077807e000424885ff0bfa0b0403b80870942128c47688ff122a2484345891b0116213c16c88c6811708ec40e86f50e1e144c2e34087800217fc2fe87f30ff61a843ec82d90fcd01de2ff85fd05ba01dc3f987fb0d421f6203bc2dd0bfe17f40b884a3122a213c11d896d04de290a01fc49100e200042ff85fd007e23d43f8890d120e1294432868b121201dc2d9871d0dea22f416c825f07ed01de2488071007e00042fe890d0fe217fc483800f0d420e8408a863301520de40ee82b104ee066c119832680e319a43cf403f801e000408a803f00e217f43fd85ff0fe61a843ec80a912821f9a038c00f000217f40b781710116021c021807100ed022e0b8800f094a021c2ff88e70d4202a4420408792da09cc138826b00f32a0c521899d058a295a03bc5fd0c0211244a540698466205201fc0010dbe12442ff85fd0c9600fc3f687f30ff61fe434587f5003714dc00d883e807f000400785ff0bc2177431985fd0c0205940b78171007e23fc47b86a10f9a01a447c89e3144e25b4107821103c609cc1358271064a0aa449a8573072e0aec4a24069800217f447f85ff11ee1a843e6806905b21f4a034c5ff11ee17f447f86570466000435087cd001e18cc40a403f8922000434586df0c960ea401f8739112617fc448883f023a045c248853700361edc3dc8068807f17f401f80718622231a01fc49100021a2c08e81170dbe192c1d485ff0bba18bc2f1883f0e3631dc01f890f12261ea43d384390036138429f853d090a14ac2bd808b0d9e0db201fc49100021b7c325868b023a045c1d4800f0bc218cc350803f0f5e21243d580690a72245c34d823300e2136415484d3085a324a038c27f089608444604069907e1c7437a871b0c06155c63d82f9046e16441a88cb8807f20fc391864d0c06178429b801b109a00fc1bf83950ad616541f1891d09b209fc38c844a807f20fc38d8c770bc217742f184850fee138427a84f105ee19b42ca891d09b2) (ReplayFast.packedGroup 6 0x7040b689e3138205540808768829f006c056833109d61864341831f056a04962608aca803702b400d80a90422046e198831f12620c7200dc14f015a006c248811b0d4218f4426411b892218f4439401b829e02b410886450662046c09286210e3a006c1b5801b10990496056811b029e084432283310d9d046e0a781630c421c7400d80ad023602b409284370c06086416081d7106d058e056860302c6046e322833105f6084408d871f1485046e322833105f60864139896d0422289c18f8509036a06dc175811b03aa278a0dbc64506620bec28c8aca82c702b40a78125086e184c439414f815a0b9c10c413f90e21a8442540e581ca13c42208370815b21ec09f80ad065e20fc39185a1112e20fc09f80ad065e1c8c170814f02c504fe1728894815b0c3405682e5106220fc38e86f50d4221c429c88d709ea215a056c30d015a04fc26f81b708fd04fe056813f08fd02b622b824f0b2a02b2127c45705ca20fc38e824f10e21a8441a40a7814e0ddc3c342e58b72189c17289230bc21914197845d0cc61eec397832d8b2a140a172c32d08c2214a169c6a11075053e2ca814e83430b9416987470199020e04181a0867f191419f438f8ec60e3a179c0cb09f10bc617882f285370a6c3cd42b58c321cf435082b480af028c02b447788ee1612367c6cf10e11b6619e863486d70dac41a46cf86d621ca1dec3f30f760e4421980c90779027604e86da8d9b10dc66846c38c82169a010c37d00410e1e47f891b070e23b2083c02d020e040424446bf88660e422e4c5c3086e093a221c9530885163634783f30721134611484d08b13194c490455183c609d21efc55107bd149e2e484048833149c20343df8392162404683de87e324b42c643e387c61062145c54f05160fc22c4c0630392162405e86be850b134c14283cc8d7f153c1ef8cab0b750fc61f884d289ab1cdc26a46b58b8a244a336c7d1109d13ae32182fa89b3080c26c428585760a121efc4d907be023c0e444e58f82247a15fc4e5125213ac15f46378c6e187228fc6410896115c28f850f1aa9163622886410b1915ae29d859f0cda11d42b546858d0a2022127c6f50e0a1e8c127879a89eb180c2cc84f48d5b115c312844a8d33158c2d182b30299146e1f781a900590c6e2b1837912d62004113831b0ffa146a34bc7e7094622f2296c5990a5a1baa12ac59909c20952349c08d01120aba346c23d1181161e29c85870ced14b629685c28d1723f424c88ea807703f401d449590ce125443545458a8a239a24fc705093d1a26320839e81d703ac3f3468792d6172440044498892158a162c2c50ff11186350883088871904230432981c6110a011c0230651001e1d480068b670dcc2d9432d8c4e0cb233fc45708110476041811c876f119c1db4329802e0ca2325c64b1235019607a8064856b0ad4427458791ae0d9c119849f8b46161c09442b59082127c42340a181420ad2334c2b1055e0b3c14644d189a215d2333c83f0b421c8a252c4a50fc5137640f84dd11e5198e44684dd10190c36186831910f5046608c83d48cab191463a43e98c8a08541f446538fca23f2328c88f09461f8a327c88f092a222a11bc5ff046d17b61248562833f067c195452d89c210dc296437189e20dc22dcc88f09be20322a2c49911ed0dce2a283728b0b1a5c185437386e610d212ac2790bda1afc2c2414786ea1e4a091c5b9005a051c091825489e7191463f444f9216128c3fc424d8b9a090c126802c87a70dd4228844f0dc232d41e9433f867e14c2257c4f30a61026e04d85ce80e312bc03841f583ea22f216fc64105bd18fe31f88f68c9723e424e87f48b6b240c26e88228767119c1d944fb816a1d8222fc44d08be033227bc6410b6904ee27b84fb027518fe24e87f284ab06a412a40c18182145a31ec2110c8a180c29984370c27086416081d68be3066c19b85f28433191410882188b4316642d045b18b5e16c406641d580660752214c5af12aa10a438041e3859e0b6c066415b83c6056a2f3c0b90192085a2edc0b10b451126224896a8bb31b9443845a3866e168a077c0ef00fd163622583630a6515ee119857a839716340e545178b1a145a289c58d0a2502c62c680b085e7163417943b78b1a0eda1b1c58d06c5094e2c68252858f163416343298b1a0ca2083c58d020d03062c680c085f3163417c431b8b1a0c6a007c58d001d174e2c688b489fb163427e40bb8b1a02ea103c58d040d17262c688cc8b73163443f45078b1a141a2d9c58d0c9d16b62c6868c8b57163445845a98b1a1c621fcc58d07f10b5e2c682d6819b1634066402d8b1a00b21c5c38b0df50a6e14d85c28b4b206c26e88e28b4702a415745a18cb216b42e2459d815207720d0c1a11a05165e40180e905d90e3e2c68513071e00b20e4c58d039116460e7812e85d719141754005869a00122c6c78d06221e0a117c605045d160e3208e328af70b742b1422f8b2e08ba2b1c337102915663dd85f50e5d155e02987588a7f18bc2e7425f8c5e14aa00ec01d04bd145e31485fb0a2711bc236802c8887104c2e084428a1f14cc0f2852a89f3150c0dec1bd072113d630e871d0e0a08bc148858289d318142e9446188c2175212ac46f022503160628254839702340e544e7816a032423144a786de232202cc40500b2100a250c2330e49)) (q (ReplayFast.packedGroup 6 0x12e40054015802a20ea023c1a908de1e0200ac50d01f21d2c0238015061a037c19b86290bfa0914054804b00ae129c4b5880107d6028c0f18563048202c418d8553035214140ee860f0209028e06f80a9066e069c1d985f303ba135c0fe87fd1255015e06f80a90e960c3419b844500ae031c0d383b30be6077426b81fd0a221ff405881310b46005c1464057888a141c0f183790ac609f402b828306de06a405840578ac6091c2898245066e18a42fe8129038a0fbc1b280b10352041430784d48097037c054874b002a0cdc2fe804b00ae139c47487fd014610640ec80b10141028e0548245066e18a41fd84c50bd617e445080a506b1015e122833712d620040d9835707d602c41be81550b46158c050855703c216b2025c0df048a1d2c00a86290bfa0ecc233868f0c1e078c1bc8563119e053412380b708c625ac0d98686808f183400a830d01be0cdc2fe874b008e08a402585f50a9a152c1d084d1016e032c02b80c70a0a0e64191821d0175015e31487fd01621a62025c5730aee10c415040478e96005418b830d01be011c3fe804b021a176a025c0df062e005402387fd0e9618342fe80570096091c060404b8b46037a023c0470096015e120823080971d2c30685fd0096152c02b81a9034e00b405880a305560b3c0f183f7085e09a42ba40578bea0cdc2f984c906f207941b8404b866e18a42fd851701fe028c12385570daa012c155805703ca0892023c74b0c1a0c3419b86290bfa17dc02382f5035204142ce40478bee183400b824104561d5c2b981f1008e21f40f1850504ea0e64191807e802b0c5c06f85fd10ee1d2c053860d0a9210a40938257061a0cdc314827f0502043c28b82470029043e17a810f0d62041410387fe802b0cdc00a80a305ea0ac42fd85ab01fe076a093c0a70a921d2c06f8127037a0b6c05a40a781be029c0a081bd024f091c1208126837b0cdc15882a9014606f20a0c74b01be0b6c0a085f507e6156405a84271001050626288b707ea078a053c0df066e02a41f987871002053c21285f50382029c24b854f02a903e62fe863b01f2050406f843b0c5214320a0c5a70cf103e606f83371075037e06f85b8809b01342a1825705021f0c1bd851281bf0c4406f4011859617fc186823d073e09241668cb106ee0f740088085862e21ea008c245025e0f9c00887a50e2e0a3c2aa84bd06d2318c6158bb100c20e1c3aa8395058a0c9c4ef803d0b6602141118141047e03e41a9858e87bb17fc1658cb112bd0e561628711064e13a44ef438f82be02721bbc5ff0c6a0b2e2f782ca86eb1bb468b437187d6078a122c87701520cdc12482450cd1093e2ff824e86d7182c2cc863886ab221c09f8880866b1b442d841138bea17dc089432f831a24aa192c2ef064a0f94364432584f2192417e410383be076c081835c863b1a6c2ec409b81360f520ebc44d03ad0bfe1ba800a85e71b2c17988aa85f308ec1868858855f09fc15742e5884e16ea170c2d90bd907c621981f0856b0b142cd832685070fec46e40bb815202ec498896b0142106212cc42707210956270870c83e707cc1d287a50805093e31384f2844f090c3a283730059048e121874506e6048a104ccc30e3a1c143638208841b16540f483e283b30fbc0ec420984aa1c4a0ffc54106e6250a0f4c5430f75076623688c911d213120ebc2f90b9d07561b3878683930e5412c8334838b0de405485630252089c0ee82470a35016605c83ed088e01620e0c1c9038a07020e4c58d038b1e040d483de81670e9c059840683831cbc3dd82570f0213ec0f481ca8287186439e814310dd00961d98467004906f6140812680e311541be402580e20332010c5990b91004e0098025004106de06380c90b79058e186832482ab0df41aa877e817702a419b88330176076a0a7c6bf079904fe43d801b861a006a093c7fd071d046e13485728177040c495401b8aaa02b400d811b01760cc405482d9063a0de41198277107e1c7437a88d710e20bfc08a81dd03361bd436388d70e2a21c205dc33104121e5410681ff01520b6418e837904fe03341f681291002111405d80670cdd046e056801b0152046a052c0170cd1006e00d80a5063e049a052c0a502aa053c09f86210b321c7437a87a306ce1c8c32c87050f36170c1ee84370805053e0a7887282ab02b400d864306621864341831f056a13045668acb0c69053e350884c824f18640ba86a1022f1f74251886a814b006c0a780ad022e02940ff8209024e19ec2a485f507e61cbc3c081c502aa1e1c202855f08f223a2093c0ad041a07fc00d814f0cf60fcc3dd8257050a16c40e584fd002e0e4426589510ee902d61f987bb038216c41c840a5815a058c05280b5013e0c7c09340a5815a058c08b81b7063e006c056867b0bea0fcc3c0889d0352049c05281c8836f06dc056801b06620c7c056867b07e61eec12b82850396009c0f48768836f0c7c00d80ad037a06dc33d81c187e6069c26541bd8bea1cbc33d41b7815a058c09381170036053c19881b7037a07643b48523003619ea0dec6510336188438e86c7037a0fb420184d3079a0d9c13b85b10e2a002443741bd819a06f41f9867a836f0ff42698285079a0a0c21385b10b75049e09384b3020624ac3c38ccc82c70cc40da82fb06921c7c139831f144e290c4b6803303da) (ReplayFast.packedGroup 6 0x31ec38e83670466127a00dc01b11f9026e086830d0135043609f800909221274303861d0cee1c7438d83670dea31dc28f810d02461a84187886906d621ca086c84d06d6211204dc8670d42210a010c0090042043426e849d0c0e126409685a5013619dc1b38792821b008426e80210012127424c85a50b6a051c096409b8d2a2412010c6190136139404d8009021a20fc38e87230cb204c4010868a826318641b4849108ae19543df410d813602b600484910c320da42a2860300161a2c056887b0c8a195410a843704aa14ba056c619062a0da204dc131015a04341d48009092205040a187a910461e9c04d83f11225050e1d4800b097224643d588250f5e026a0a0c59f0a76181c41f82f70e4611d432d410d8752002448887b10f66209c00584b9123a043448b40ad826202b409c87c5062a02b209cc83f0e46196438e87050dea002430383a90986124433b88d700820fc409c8599053504e618a865282630ea4004849111f604c41f888fc8263207c3d0879d0135049e1f182f68247235c186823b0fb9026e41f85990eba1c8c26f82f70cb2026c2e14121897207fa039c3bb00e5045e2d781fa822718242b5410f875219b2086c83f0e46196425f83510d8a137c04d41058a6e166c39887330e6a1bd433a865912f206e41d585c281ff0a942e240e992da037e55383af152502ee06f8838813710440718374810312c4004404b8012002e082894707b6115c07f8641001612ac2bc8623086602ec2de400b88ae0414320808100160bfc0258797013606c2040c10d0b9a115c07f8641010203a434487450155020608681050c82115c1ed80ff0b9a10142158080821b04141ed8457125a03fc2ff8641021e18b408684050cfe18941ab81870856157402a84af0b06020416b85d310f5043622b86410219043e08283db08ae03fc2ff86410d861894086cc830bad0416320810d0a4a175c1368104821b19042258521125a0d8a082c0ff0bfe19042e68105101e13b425a85250a3a17bc2eb833f021a179c040410d820a13b42f78641101e20442558525021e12d40ad85790b9a03fc0e881c702260434113410f862e04160878457020a065427f410f88ae173407f864109ee04341b1410588ae19042e7810507ce043c07985cd01fe06dc17f8216821f0b9c082c10501fe17fc320833d0d86115c39385ef00da0f841ff84210e11043605e80bf0b79041632085d10b9a06bc07f800b088606dc10b40ff8bfe190417d8583061a0b74173814507360ce207cc17b024103a6074892681bf0be445440cf88ae002200dc5990035031e021810281830c4409f40bb8a8210d41e0843e8137175c13784350eda0d8404d4015866e02a400a85a2816f181431b856c805700ac00c8250816b036c13d803306b5029e25d801d15950296359802e807f02dc15b803e814711f425b40a188a20022039c03500e5027e03e801c805b04040228177005901c60c680e6808f113c490402d861a04c2012c9c3138218d200dc5390152033c21b81c88013002400d887a8013006c01688c5014a1d2c06f8009051e028414583f3008e00941308549049a095c1428017045a028c04f840500e21e1a051c49b0b5e152430a8335016a07ac1854025814a0284004828f061a009418b80a30181028600480a5061a006c05380a10176031c18b88c70d42082445f84b90e75031e00d88c081770024053827909d20c5c05d4025804a1c5a053c01b118500b60528317061a00b405380c0805b1d2c00d80df00160dcc121874502460e6c025822708a606c43a082f1005a06a43fe85e907d6020431887ff0202042a053c01b014e231a060c01b117d028e00480a71236028c43a40bb8036231a053c0090d420282052c01b0a19028e11d838b1039028642d801b8622006a012c3f305e5006e012874b0142037c004828f00360a2c023824d014d006e051801b1122028c052864301420094004861909720c6444a889710a6151c10440a58146006c06f80250c520cc439388908143037c01280a1014618a411b8311014902860508311014d0286050831101630c3442940a18622009410685ff0c52037c19886350146225c05d80b10c06002444a861d04f21c8c38d84e90cb231dc05088a28177037c19880090a6a150c44a8345064902c61f986030b1a095c0a784cb0c9e09dc0cd8486814f028c052c01b1121028e06f8331004a18a41a7831111310096188867a8013028c0128009014a006c44c40a58012037c05282e11121029641880a386220022050c59904961baa012c321001100560ee82770a29002600a88c70012005441d80a301be02a409f830d004a02942bd869b0142124a052c4db0946029418a87ee814b037c2bd869b0cae0292012c0a3027e037c054850d004a08cc34d86570142029608b80a5092902863108c79014d0096051813f0a1a037c19b86930b46158c16082b3118a0284012862102721c7421b86f512d620041b383f30f46230a012c73b0d2e07d430b814b0049002600a88c7002a20ec05180df015214340588603107e1c7437a87050b0e23541f987870a160d9c00488d28163037c051850d0c520c3442e869b0466158c16088c5066e191c33386d3190223542ca85e10f75029e2ad81d506390296233814b0285028e06f8245117d015e186886c805b144c452802c8097)))) (q (q (ReplayFast.packedGroup 6 0x75a04ac01b1595008618f895e8027004c18880208117059c037c27312d9008613480210bc2177404580130342004c18f85e100421d440098095040a01bc13980210bc217744b6857714ae289c24080ad81b204f44f140958bfa05f4092403f8bc2177401f4013815a004c0a980210bca098430f4013804217842ee8013017a00fe065803e802700842f085dd0c66180400980f304c20c5410b8795019a022e1ce857680270084130808b002600243178533012a14c2009c5ff002617842ee84c6812b008413085e10bba11f42bb406f8c5e1cac1844021804203442ff85fd05b20c4405d806480c717f403183d915b1008600484730c6618bc032826914ae0884010815f095a2b2c0008025018a05e44f1402184e625b4136826901a2008405f85e10bfa178c3fd816300de12a45658681066605cc6498551144e2b6409c8c9480df17f40b1827304d2019406880210bc2178c03780c908ca324c3838ad907220f62037c5fd0ff625b4054806f02c600cc52b84730bba1794319862f06160cec0a886a71aee0254012800102da2b2c51384811b0a01da04ac601025e1d9c0da80951339034601080d11232008407580d1107e1c8c32c871d0d8e178440184d901de0b042e285c7082609a452b82770c0221bc3508849053a0a644ce8a4301ae0884183871481df03442ff890e81a303442f0802101d6200c26c80ef05722b642ff859b122503be2ff802101a218142f080eb058217742f1814f07220f342ca8431090a124430d87230cb21ad2068c5e1004203ac401857d08e617742f180d115b20b942dd882f086210b420580c3154e121455a835301de057436b40ef954e2b0416881ad075201dc5498049030603ba068c02101d61fa42f08595079a200c26c80fd053a0a644ce80d1148503f637a85e10b2a0f3407e899d103a034601c827304d225b452b80d10ad20884553870707521bbc03a40fd8bc203042cb40eb8042039e03183e315b102fe2f0808d011e02f405f84d314da2ad42db8ad90afe1ed2010c273004201961368a42804309a407382e705d20b5423985e50c6618bc30085e30d52295c4b6802115960004012812f0f2a0194385853f027605c2032cacb00ca289c06c81730de1008607382690bfa295c02f896d08e600842e58ad906761abc6cd86dd01d6130428c852515a6289c20f80d9028903ae1d483c504362a9a010c53f004202da073c2e7062a02b205bc0a900ee25b456086ab07722a4a056c5ff0bfa0d5204dc2dd01360c5407380ad04d217942f088030bba18cc300830b02021da416d81e7016d02b604d85e1100617742f281cf0b521be420580ad09b222b4134830b005a25b45218a57133a280c068889e81cf0c5416e809b0bc2200c31988330402083c2d480ad09b20a740ee8269016f17742f2830b08ee0edc08440ad8bba10a2054c889010b0c4400a40838086039c0ef40819106087a00ac30d009a020445f80150d19020642d8009010221ec04288c7107e1c7436082fd062a03aa040c10d118a0214463883f0e46196438e86c1009a02041b384a10891020602680a9066e0214463883f0e3a1b1c37a801511821e442ad87a30466230c2d182af022e09dc2d485f10e29013643d8317009a22fc41d88c70d4202b2026c085118e20fc38e86c1002a230418681130b99005608688c50b3621ec00a8317118d00f607184110285005641f87230cb21c7436386c1021a231425f878b002a20ec1a886c5058610441868143028e216c6748691107a133c1778239067608d414880b7065614f407e811d0106068a00ac83f0e3631dc39186590e3a1b1c08688c5097e1e2c1478015118608bc0c2825a802b020445f830d10b620f411984cf022a0054409803d05de0a3c3c8857d009a22ec338819e810321ec08688c502aa231c3088105010222ca0aac59b0a6e20fc05b83510cae1c8c19d864d0cb2366c0dc86c5081e038c0aa4105821a23143c5830d020a216c21c8085118e20fc1a886a10e4619640c286c48227128442d410d861a02144638009001622fc42d811305a5038608680e0833704343764195821a37aa0c6c10d09dd061e0868304830b04341c0417b821a11c20bbc10d054d056e086838482ab0434144414d821a28920a5c10d0cf9051e08684e2828b04346af4143821a1dc20a0c10d1a2504e640183d8826304c414a829714b904c65178293146504b6317863306921aa2093c769025d034e0c283c50902049c01480d30bfa12f2028c69f06060142093c3c509021a8a091c6f701e206ea08fc163068e1b62086c10d023e0c343bd411f8e3a1b1c0e6410d907e0432089c2df001104363c783210f7902b6186885a8137023404780bd017e047a010c4a90011006e24886190012008400d836908a20bac3e9401b8012186400d84e507d2230a00dc4910012008400d820b128e026c303861d0e3631dc39186590c9a1264296811311d624641f484b910f604e4489409b91f623f441f87230e36196463b852c8037006c00484910c32026c31f83d306d1026e04d80ad00121244010820b128e11441c184e1107e026c38d8c77021a1bac489410d8972049a04dc0090c32244427281470f89006e01080090c3204fc00d84e50f8a0c3c43886a1109602a422886250705006e29c80210012124404d80a90d5a006c303861d0cee) (q (ReplayFast.packedGroup 6 0x3400985e10bba18cc3178601005e159c3a885730aee0e5c053827514ae0064012812f0402003a00cc031003100be02980030b82004c014896d00d2001c00686330c5e180452b8ad9009e19740178075133a00c42c88024809f016c027819b15a5013e68584330aca0db4536400f802617fc2ee85e50c6618bc2fe8601025e1a7402881cf0f2a0404156810b0576003c0b14003801a295c009802912da01a40038053009e0b2435c86611b36000a027c5ff0c0221cc04986a1122500fe0e582a8800f25b40148ac1000e00de01f800d80522b04133800d051e074c019c0131506290c1488a6c801b099c4b6800d006e004c014806900b62a0c521803302f62b6409a80b7156a0ea42068186806f099c009802912da01a40068a83148629b401b83a900ee02dc3838ad90d4a2ad201bc00d04ce25b400985e11506290c01b8ad9057a080a006c96d002600a400680530ace18cc560804f15b215bc553807700c2099c02a404f8bc217742ca804f0ae10036029802912da00342b78ac115b2013e02782671485013e2e0803707520ee4549804f08d6267201bc0330c02170443985ff08b208ec489400d802600a44b6806904ba014c2b385ff0c022b04553866b00ee0184207859506ce10f40068a430066098c32e865f1a0a164c2468ab507fe00dc5368213016a19cc11f406180ee0f5405440558562290c1ff803304c62ad44998a4080a7004c54140378b16025a01ac013026226244bf8291130900ae2fe802a805300a44b6402b8a4a014c0bf84c0805300a401a8567002617842ee803700560ea41e283cb0aee2a9c3358a9315060af41a680db06be19743328d050d7a0e34246841b156a2b4c04783f900aa289a015c037005200d401580130bfa09d413080610a4a328a030c013006618cc3178a27025a057c0c7809503d9014e2fe80f50abe149423184b70846030a01dc5fd098212f428c80c2806f00ac52140298056290c4b68029154e00cc01a8029006e2b2c1d48567002617842ee8053150615dc33580db00760af403a806301ea19745698d05058e123455a405380520f5c01b40398312164201bc029005602a401b8acb015200ac009805312ae257403083ad12b60fec2008961127e105401c80d5052e0b8a029c0a9002618cc2fe83bb076a2a2453984010562263414b809d02be043a01bc94f14720ed451f4029806a25b456580290732114401080a68053108c319862f015200dc0f7802908e6014c020c001004900d60158013006a00244b68a8314862b4c06d803308a202a40208acb00c600dc2808aa6808311444b6802b14861494513804103e61c1c2408ab513c6105c0a04041944e25b40158a4300662a9c01d804080c70ed420d8186807f004c13a4035806a1484004403580262a0c4b6802b1486036c01f8a93006a289c02080630cca1af402a827480c701d403983a910a22b2a02ac013150604dc0578a6d051e074a020c0131506036c55380df00ea061c332841d082a1af456c8ab5026e04d45364035806a256c020894e807f1404015801312da2a0c5218aa701b600cc01d855f075201d4200865f0a52267201dc96d006600ec20a83fb156900ee4b680131506036c0c38195076a02ea015c02b04ce17742f08055005215dc1fd80e70bc209641e6402b814202a407480a912da00dc56585e10bba099c0158ad90ae61c1c1e683e28057295c2ef85fd01a6278c01584c10a4a343c513402b80262a0c52b80db02be33d2014c5ff077e07e200cc19d04c5004e139896d007e004c2f085dd00c607cc08d803f00c6004c1d380b3009e100c35d80290bc600ac094829d03560a8c01a80190c0204cc1a581f30ace18cc317856f14ae0094501803b14d900ae031803f00260e9c059804f08061aec04885ff0c0200ac037406380d6018c01f80a9002617f406f8aa700ee0ed42008acb133a0e3c25e4063807e02a400985ff0bc21774300828f00c600ac137866f04ca1adc1d180e880c70a3c031806504e625b4037c03f002601bc35d8019091e03dc05485fd006a02040af8037159612dc292899d144e02ac0da81ec810300fc00985fd06d212f45654035806a00cc51b406f84e600fc054899d080203a2032c063133a00fc054827300ee00fc00983a7009e100a031c063051e0194048803f002602cc5534065807e02a403783af00ca2a4a011c0a90bfe2b044b683ab152606cc01180490a4d019601f80230fbd018e521829514d900fe01f808d01120ea4134827314ae25b453680a5133900fe010803f04e6019400986330c5e1804513896d011605b44f180250212018a032c2730c02004c319862f00ca289c4b68081036a04bc04ac1bf0049020605385090221018e0808126807f03cc01085e10c5e17f4134834102c602f4031803f1006026a031c0f30bba17941a18081061500fe0108269017a17842ee820100c600fc2bb83970b51018e04a802104d202f4100850904e60ea4032896d00c600cc2df825305aa117c2058ac101ba066204ac02104d202f41a082730752004c032896d014e142410080b9012a361428e8ac115a610440d240bd8bfa0d040b185dd0bca07dc18540b98bc2200c00980210bfa0d040b180a701e618bc04dc5a90172026c17640a78bfa029a05dc6330c5e18044b68a27159605b40b3802501f2278a05cc0c90172) (ReplayFast.packedGroup 5 0x6607885190de5001e00b80030792001c0e184cd0a32100a00bc00f000617842fe801700322b2c1e8803b097a09ac3d681228033003c009862f0ba2005c001815f032e06440c58027159e29f44ee8ac7143e14bc07d841f0ac205dc23d8148802f006400e800f000617842ee801f002e030c006c00d004309ac2b9400d801a1c1c201401f80060f24553401d8032003c009862f0baa17742f18acf14fa2774244852b158e2aec54f841f00ba170407182bf098a0e9c1d4814c80330dfc007866b0186000c135816511f2278c23d8ad2802f000c31785fd097a12dc0c98530801f000c138801700060064009862f07a2175c1e783c9001e17842ee85fd023200744278033026a100a00ec017000600641e8801f0bfa065c1e7800f0c0225ac3884019803e005c0078003002617fc319862f0bfa1804565800108e600641e38a4310ea245411d809f109e01ec12f850f007d006600f8acb000211cc00b800f0006004c2ff86330bfa180400c87fb0e2200740b78875122a01ec5218021144e08ec100803f109d007e00f8acb003e009c001801707a20f3c0188601005a04bc0178029839e1022013c003032e00a200fc491002e000c00986330bfa180400c801f056200c4097810300f6009c00e8393040200d427e81cb04bd009e00b80030c66180403d826b06ba0404013812f0f2a040c288804500260ac424885dd0bca17f4083872b03960c2c01a86a9043205d200fc5fd001e00643fd80030c6618bc3008025007200b4513816913c5005e00b8019863e003c2fe88c6802f005c00780030c6617f430080c70e22006200bc00f0006004c31985fd01da0644138807f0086005c02482b1109e00d415d82870b16101a007c595009e007c007800304e2004c1358acb1506290c52b83d100be2b0401e8ce90675003e001800f04e20644021826b002601e2027c32d0006003c0c885950c6618bc248883f0e461964004825f00a204ac054804f0049014624880030bba17f42f1825f086e116c1e384850b861622007c5950a06003a027c4990001006600c8030806f00b401240318c5e18cc012402f8006004c2ee85e5090604b2014c18b137900865698acb154e11d40004019800618040c5812e801f002400180130c6618bc30085310a5e03c41e8819700e209c4021808302ae0ac41ed8407057200d40b58024801b000c2ff8742800f17f405140038006033c0018013010d000e0108003002600a44b68069000e014c007800d006201d432e805b0bfa2b042e08a2702da1fec07082f6801b003c4b6800d006e18cc3178601144e009452b869d020202b2007c029158225b400380a900a6))) (q (q (ReplayFast.packedGroup 4 0x178c31786330bba000c0028491000e004c1e38001000e000c009800f078e19ac03e800c8027003c56c80070006003c009862f0baa01f400285fd002e00740234017800a124400380030032005c300807d025e18bc01485328033000c003807d001e004c2fe862f0baa001400c84730b122b6400eca830b822b0200cc0050c6618bc02040178006001c1e1800509221774319862f0bc6005c000c4730916000401b40178006001c03e800f078619ac006c0050bfa192c1358164800f0014248800f000617fc2ee85fd0bc6001c006804901320df40fc818100ce19ac245826b0036059448d400d8006001c09580a9000a003c2f085dd0c6618bc5498025075a0004553847300420e92003c00f000617842ee800d0152001455383b11581001600780130c5e17440038acb000609c400183c9079e0ea40078ad900062a9c5498a4304d6001452b4007800e003c001806b0c6618bc2fe86011596060c02184bd090219ac56c8aa704e2008c180802b004a077c15a40079596005c0078003002618bc00385d1003200741d480090a12003c0098ad913c62a0c5608aa700ba0ca4071840f0c56052a00ec00f002618bc00185ff0c6617f430080a915b2278c5418ac1154e104c02e85c101c60eac54981b307120cbc513802502c203ec0ad815902ed) (ReplayFast.packedGroup 3 0x150c009830d0d0a07a412b82bb11560002001c30d10e221ec41f871d0e0a0024002864510e6003c00382150a6a1d04001401380120c340098873002e21c43ae82c10432005200bc017048a093c0264017801a015a009c00d0012002c02b400f907e1c6c63b87230cb21bac366874c801b030400a4003815212940008233053e02c2000c003001a0024000887b09e608442f783e108d20ffc036400d80061c5c43d800d0922002400d80e50cc5003644a80050006173444b883f0e4619641f1887b0b8610dc33180010c520024322830d0c321c4c270831f023e14c2003c873105a09e42c040058096000e09f88908003)) (q (ReplayFast.packedGroup 2 0x21cc124883f0e4619640088631047a21c407f82c1055209dc274886e80070c340028871000620fc39186590e3a1c140098685105a00242618509001621cc3ae87890e9a0b0c2088313000e11cc3bb818c800f0c34090831110bd00160018013061a150c3428009101607a412b800b00b204841b640038006) (ReplayFast.packedGroup 1 0x541908085113220fc38e86c100060214250800080070c34006886d00260c34001823d009600142a183bd0d09001618680030096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25744 : (runProg 6 (evenMask 217) (s25744,get4 s25744 0) p25744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h42 h46 h52 h63 h64 h84 h92 h93 h102 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s25744 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,Z6284,Z788,Z788⟩,⟨(R u102 Z1963 102),Z7463,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5437 u27 27) u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,Z6524,Z1056,Z1056⟩,Z2224,Z3415⟩,⟨⟨(R u65 Z415 65),(R (R Z5761 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1326 92),Z6760,(R u92 Z1326 92),(R u92 Z1326 92)⟩,(R Z2450 u127 127),Z3789⟩,⟨⟨(R u92 Z580 92),Z6048,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1767,Z7018,Z1767,Z1767⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4319 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5014 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z6336,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2007 71),Z7548,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u102 Z289 102),(R Z5484 u27 27),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1110,Z6640,Z1110,Z1110⟩,Z2260,Z3491⟩,⟨⟨(R Z462 u42 42),(R (R Z5786 u42 42) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z6800,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,Z2489,Z3861⟩,⟨⟨(R u29 Z618 29),Z6098,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1814,(R (R Z7105 u52 52) u116 116),Z1814,Z1814⟩,Z2837,(R (R Z4555 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5248 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z6392,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z2054 u38 38),Z7714,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5612 u32 32) u42 42) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R (R Z6682 u52 52) u116 116),Z1182,Z1182⟩,(R Z2294 u106 106),Z3564⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z5956,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u92 Z1649 92),Z6866,(R u92 Z1649 92),(R u92 Z1649 92)⟩,(R u121 Z2535 121),Z3955⟩,⟨⟨(R u46 Z670 46),(R (R Z6162 u52 52) u116 116),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1846,Z7265,Z1846,Z1846⟩,Z2888,Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5348 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),Z6464,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2076,Z7827,Z2076,Z2076⟩,Z3353⟩,⟨⟨(R u7 Z343 7),(R (R Z5663 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,Z6717,Z1223,Z1223⟩,Z2401,Z3663⟩,⟨⟨Z547,Z6006,Z547,Z547⟩,⟨(R u65 Z1701 65),Z6917,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2608 u116 116) u118 118),Z4042⟩,⟨⟨(R u71 Z733 71),Z6224,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1888,Z7296,Z1888,Z1888⟩,(R u121 Z2951 121),(R Z4801 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4942 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z796,Z6296,Z796,Z796⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z7470,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5444 u27 27) u42 42) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1073 u93 93),Z6602,(R Z1073 u93 93),(R Z1073 u93 93)⟩,Z2238,Z3427⟩,⟨⟨(R u65 Z424 65),(R (R Z5769 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1377 92),Z6772,(R u92 Z1377 92),(R u92 Z1377 92)⟩,Z2454,Z3806⟩,⟨⟨(R u92 Z584 92),Z6058,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1779,(R (R Z7034 u52 52) u116 116),Z1779,Z1779⟩,Z2758,(R Z4422 u32 32)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5018 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R (R Z6344 u52 52) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),Z7561,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u102 Z293 102),(R Z5497 u27 27),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1124 u118 118),(R (R Z6648 u52 52) u116 116),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2273,Z3501⟩,⟨⟨Z483,Z5799,Z483,Z483⟩,⟨(R u31 (R u29 Z1461 29) 31),Z6814,(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩,Z2500,Z3868⟩,⟨⟨Z632,Z6116,Z632,Z632⟩,⟨Z1818,Z7154,Z1818,Z1818⟩,Z2854,(R (R Z4567 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5272 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),Z6408,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z2059 102),(R (R Z7728 u52 52) u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3317⟩,⟨⟨(R u71 Z331 71),(R Z5617 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1205 u20 20) u23 23),Z6692,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,(R u46 Z2304 46),Z3594⟩,⟨⟨Z526,Z5968,Z526,Z526⟩,⟨(R Z1656 u95 95),Z6874,(R Z1656 u95 95),(R Z1656 u95 95)⟩,(R u121 Z2544 121),(R Z3990 u27 27)⟩,⟨⟨Z683,Z6176,Z683,Z683⟩,⟨Z1853,Z7273,Z1853,Z1853⟩,Z2912,Z4614⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5374 u42 42) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z6480,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u121 Z2123 121),(R (R Z7835 u52 52) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3372⟩,⟨⟨(R u71 Z363 71),(R (R Z5668 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),Z6724,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u63 Z2407 63),Z3691⟩,⟨⟨Z553,Z6016,Z553,Z553⟩,⟨Z1715,Z6925,Z1715,Z1715⟩,Z2632,(R (R Z4084 u42 42) u106 106)⟩,⟨⟨(R u71 Z746 71),Z6234,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1897,Z7313,Z1897,Z1897⟩,(R u121 Z2955 121),(R Z4830 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4979 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z800,Z6320,Z800,Z800⟩,⟨(R u7 Z1986 7),(R (R Z7481 u52 52) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z247,(R (R (R Z5467 u27 27) u42 42) u106 106),Z247,Z247⟩,⟨Z1077,Z6620,Z1077,Z1077⟩,Z2242,Z3446⟩,⟨⟨(R u65 Z431 65),(R (R Z5775 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6779,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,Z2463,Z3829⟩,⟨⟨(R u92 Z589 92),Z6078,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1791,Z7056,Z1791,Z1791⟩,(R Z2769 u118 118),(R (R (R Z4432 u32 32) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5212 u27 27) u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,Z6356,Z859,Z859⟩,⟨(R u71 Z2022 71),Z7618,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z318 71),(R Z5504 u27 27),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u118 118),Z6660,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2285,Z3519⟩,⟨⟨(R Z490 u106 106),Z5821,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u126 Z1542 126),Z6831,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2504 u110 110),Z3882⟩,⟨⟨(R Z650 u93 93),Z6128,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1823,(R (R Z7168 u52 52) u116 116),Z1823,Z1823⟩,Z2864,(R (R Z4573 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5277,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,Z6432,Z915,Z915⟩,⟨(R u102 Z2067 102),Z7809,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3325⟩,⟨⟨(R u7 Z335 7),(R Z5629 u32 32),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,Z6700,Z1210,Z1210⟩,Z2336,Z3633⟩,⟨⟨Z535,Z5976,Z535,Z535⟩,⟨(R u1 Z1668 1),Z6880,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2551 121),(R (R Z4010 u42 42) u106 106)⟩,⟨⟨Z690,Z6192,Z690,Z690⟩,⟨Z1862,Z7284,Z1862,Z1862⟩,(R (R Z2926 u116 116) u118 118),Z4686⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5378 u42 42) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z6492,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z2131 u106 106),(R (R Z7849 u52 52) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3378⟩,⟨⟨(R u71 Z367 71),Z5691,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),Z6740,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2428,Z3754⟩,⟨⟨Z561,Z6028,Z561,Z561⟩,⟨Z1741,(R (R Z6944 u52 52) u116 116),Z1741,Z1741⟩,(R Z2660 u116 116),Z4240⟩,⟨⟨Z771,Z6248,Z771,Z771⟩,⟨(R u102 Z1903 102),Z7377,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u121 Z2959 121),(R (R Z4861 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4989 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z806,Z6328,Z806,Z806⟩,⟨(R u7 Z1993 7),(R (R Z7510 u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3071⟩,⟨⟨(R Z271 u38 38),(R (R (R Z5471 u27 27) u42 42) u106 106),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1103,Z6632,Z1103,Z1103⟩,Z2250,Z3471⟩,⟨⟨Z446,(R (R Z5780 u42 42) u106 106),Z446,Z446⟩,⟨(R u92 (R u84 Z1431 84) 92),Z6790,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,Z2485,Z3854⟩,⟨⟨Z594,Z6090,Z594,Z594⟩,⟨Z1799,Z7075,Z1799,Z1799⟩,(R u63 Z2827 63),Z4478⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5220 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z881,Z6374,Z881,Z881⟩,⟨Z2035,Z7639,Z2035,Z2035⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5608 u32 32) u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z6672,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2290 u106 106),Z3547⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z5864,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1547 u93 93),(R (R Z6861 u52 52) u116 116),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u57 Z2512 57),Z3907⟩,⟨⟨Z654,Z6148,Z654,Z654⟩,⟨Z1831,Z7198,Z1831,Z1831⟩,(R Z2875 u127 127),(R (R Z4579 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5325 u27 27),Z88,Z88⟩,⟨(R (R (R Z942 u20 20) u23 23) u27 27),(R (R Z6444 u52 52) u116 116),(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,⟨(R u102 Z2072 102),Z7819,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3335⟩,⟨⟨(R u7 Z339 7),(R Z5643 u32 32),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),(R (R Z6710 u52 52) u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2346 u110 110),Z3645⟩,⟨⟨Z543,Z5988,Z543,Z543⟩,⟨(R u65 Z1694 65),Z6889,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4022⟩,⟨⟨(R Z701 u110 110),Z6212,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1869 u116 116),(R (R Z7290 u52 52) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u57 Z2946 57),(R (R Z4774 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5409,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u29 Z1032 29),Z6514,(R u29 Z1032 29),(R u29 Z1032 29)⟩,Z2198,Z3386⟩,⟨⟨Z387,(R (R Z5756 u42 42) u106 106),Z387,Z387⟩,⟨Z1296,Z6745,Z1296,Z1296⟩,Z2438,Z3780⟩,⟨⟨(R u92 Z575 92),Z6040,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1754,(R (R Z6980 u52 52) u116 116),Z1754,Z1754⟩,(R Z2664 u116 116),(R (R Z4274 u42 42) u106 106)⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z6268,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1923,(R (R Z7409 u52 52) u116 116),Z1923,Z1923⟩,(R u121 Z2963 121),(R (R Z4865 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4899,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z791,(R (R Z6286 u52 52) u116 116),Z791,Z791⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z7465,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5438 u27 27) u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1062,(R (R Z6526 u52 52) u116 116),Z1062,Z1062⟩,Z2233,Z3422⟩,⟨⟨(R u65 Z418 65),(R (R Z5762 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1328 92),Z6761,(R u92 Z1328 92),(R u92 Z1328 92)⟩,(R Z2451 u127 127),Z3801⟩,⟨⟨Z581,Z6052,Z581,Z581⟩,⟨Z1770,(R (R Z7020 u52 52) u116 116),Z1770,Z1770⟩,(R (R Z2741 u54 54) u61 61),(R (R (R Z4330 u27 27) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5015 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),Z6338,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2010 71),Z7549,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u92 Z3116 92)⟩,⟨⟨Z290,(R Z5489 u27 27),Z290,Z290⟩,⟨Z1114,Z6642,Z1114,Z1114⟩,Z2261,Z3495⟩,⟨⟨Z467,Z5791,Z467,Z467⟩,⟨(R u92 (R u84 Z1440 84) 92),Z6801,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,Z2497,Z3862⟩,⟨⟨(R Z621 u15 15),Z6100,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1815,(R (R Z7126 u52 52) u116 116),Z1815,Z1815⟩,(R u63 Z2839 63),(R (R Z4560 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5268 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),(R (R Z6394 u52 52) u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2055,(R (R Z7716 u52 52) u116 116),Z2055,Z2055⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5613 u32 32) u42 42) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1198,(R (R Z6684 u52 52) u116 116),Z1198,Z1198⟩,Z2295,Z3570⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z5958,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u92 Z1650 92),(R (R Z6867 u52 52) u116 116),(R u92 Z1650 92),(R u92 Z1650 92)⟩,(R u121 Z2538 121),Z3974⟩,⟨⟨Z679,(R (R Z6164 u52 52) u116 116),Z679,Z679⟩,⟨Z1848,Z7267,Z1848,Z1848⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4595⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5353 u42 42) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,Z6468,Z969,Z969⟩,⟨Z2081,(R (R Z7828 u52 52) u116 116),Z2081,Z2081⟩,Z3355⟩,⟨⟨(R u7 Z344 7),(R (R Z5664 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,Z6719,Z1224,Z1224⟩,Z2402,Z3665⟩,⟨⟨Z548,Z6008,Z548,Z548⟩,⟨(R u65 Z1703 65),Z6918,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2611 u118 118),(R Z4064 u27 27)⟩,⟨⟨(R u71 Z736 71),(R (R Z6226 u52 52) u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1893 u38 38),Z7300,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2952 121),(R (R (R Z4803 u27 27) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4953 u27 27) u32 32),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z797,Z6300,Z797,Z797⟩,⟨Z1977,Z7471,Z1977,Z1977⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5464 u27 27) u42 42) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1074 u93 93),Z6604,(R Z1074 u93 93),(R Z1074 u93 93)⟩,Z2239,Z3428⟩,⟨⟨(R u65 Z427 65),(R (R Z5771 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1393 u95 95),Z6773,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u46 Z2456 46),Z3823⟩,⟨⟨(R u92 Z586 92),Z6060,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1787,Z7049,Z1787,Z1787⟩,Z2761,(R (R (R Z4429 u32 32) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5019 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z6348,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2018 71),(R (R Z7562 u52 52) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3195 126)⟩,⟨⟨Z294,(R Z5499 u27 27),Z294,Z294⟩,⟨(R Z1125 u118 118),Z6652,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2274,Z3503⟩,⟨⟨Z487,Z5800,Z487,Z487⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R Z6816 u52 52) u116 116),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R Z2501 u110 110),Z3875⟩,⟨⟨(R Z646 u93 93),Z6120,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1819,(R (R Z7156 u52 52) u116 116),Z1819,Z1819⟩,Z2855,(R (R Z4569 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5273 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),Z6420,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2061,Z7799,Z2061,Z2061⟩,Z3318⟩,⟨⟨(R u71 Z332 71),(R Z5625 u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R Z6694 u52 52) u116 116),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,Z2310,Z3613⟩,⟨⟨Z529,Z5970,Z529,Z529⟩,⟨Z1659,(R (R Z6876 u52 52) u116 116),Z1659,Z1659⟩,(R u121 Z2547 121),(R Z3992 u27 27)⟩,⟨⟨Z684,Z6180,Z684,Z684⟩,⟨Z1855,Z7274,Z1855,Z1855⟩,Z2914,Z4630⟩⟩,⟨⟨⟨Z141,(R (R Z5375 u42 42) u106 106),Z141,Z141⟩,⟨(R u92 (R u84 Z1004 84) 92),Z6484,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u121 Z2125 121),(R (R Z7838 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3373⟩,⟨⟨(R u71 Z364 71),(R (R Z5669 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1228,Z6725,Z1228,Z1228⟩,(R u63 Z2413 63),Z3696⟩,⟨⟨Z555,Z6020,Z555,Z555⟩,⟨(R (R Z1734 u38 38) u42 42),Z6928,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R Z2634 u52 52),Z4086⟩,⟨⟨(R u71 Z749 71),Z6236,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1899 102),Z7325,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u121 Z2956 121),(R (R Z4839 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4981 u32 32) u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z802,Z6322,Z802,Z802⟩,⟨(R u7 Z1987 7),Z7483,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3058 121)⟩,⟨⟨Z268,(R (R (R Z5468 u27 27) u42 42) u106 106),Z268,Z268⟩,⟨Z1079,(R (R Z6622 u52 52) u116 116),Z1079,Z1079⟩,Z2247,Z3447⟩,⟨⟨Z436,(R (R Z5776 u42 42) u106 106),Z436,Z436⟩,⟨(R u92 Z1426 92),Z6786,(R u92 Z1426 92),(R u92 Z1426 92)⟩,(R u46 Z2465 46),Z3830⟩,⟨⟨Z590,Z6080,Z590,Z590⟩,⟨Z1794,Z7057,Z1794,Z1794⟩,(R Z2770 u118 118),(R Z4434 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5214 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z6358,Z864,Z864⟩,⟨(R u71 Z2023 71),Z7624,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5588 u32 32) u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z6664,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2286,Z3521⟩,⟨⟨(R Z491 u106 106),Z5828,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u126 Z1544 126),Z6834,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2506 u110 110),Z3883⟩,⟨⟨(R Z651 u93 93),Z6138,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1825,(R (R Z7170 u52 52) u116 116),Z1825,Z1825⟩,(R Z2872 u127 127),(R (R Z4575 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5317 u27 27) u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z6436,Z917,Z917⟩,⟨(R u102 Z2068 102),(R (R Z7810 u52 52) u116 116),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3326⟩,⟨⟨(R u7 Z336 7),(R Z5633 u32 32),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1213 84),(R (R Z6702 u52 52) u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R Z2342 u110 110),Z3635⟩,⟨⟨Z538,Z5980,Z538,Z538⟩,⟨(R u1 Z1672 1),(R (R Z6881 u52 52) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2556,(R (R Z4011 u42 42) u106 106)⟩,⟨⟨Z692,Z6202,Z692,Z692⟩,⟨(R Z1865 u116 116),(R (R Z7285 u52 52) u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R Z2927 u116 116) u118 118),Z4702⟩⟩,⟨⟨⟨Z163,(R (R Z5379 u42 42) u106 106),Z163,Z163⟩,⟨(R u92 (R u84 Z1013 84) 92),Z6506,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2189,(R (R Z7851 u52 52) u116 116),Z2189,Z2189⟩,Z3382⟩,⟨⟨(R u71 Z368 71),(R (R Z5753 u42 42) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),Z6741,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2431,Z3756⟩,⟨⟨Z564,Z6032,Z564,Z564⟩,⟨(R u102 Z1744 102),Z6955,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R Z2661 u116 116),Z4246⟩,⟨⟨Z776,Z6252,Z776,Z776⟩,⟨(R u102 Z1905 102),Z7379,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z2960 121),(R (R Z4862 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4992 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,Z6330,Z808,Z808⟩,⟨(R u7 Z1995 7),Z7518,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R Z272 u38 38),(R Z5473 u27 27),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1104,Z6634,Z1104,Z1104⟩,Z2251,Z3472⟩,⟨⟨Z452,(R (R Z5781 u42 42) u106 106),Z452,Z452⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z6791 u52 52) u116 116),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,Z2486,Z3858⟩,⟨⟨Z599,Z6092,Z599,Z599⟩,⟨Z1805,Z7078,Z1805,Z1805⟩,(R u63 Z2830 63),Z4486⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5237 u32 32) u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,Z6376,Z882,Z882⟩,⟨Z2048,(R (R Z7641 u52 52) u116 116),Z2048,Z2048⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5609 u32 32) u42 42) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z6674,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2291 u106 106),Z3548⟩,⟨⟨(R Z515 u15 15),Z5866,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u92 Z1643 92),Z6863,(R u92 Z1643 92),(R u92 Z1643 92)⟩,(R u57 Z2518 57),(R (R Z3935 u42 42) u106 106)⟩,⟨⟨Z657,Z6152,Z657,Z657⟩,⟨Z1833,Z7199,Z1833,Z1833⟩,(R Z2876 u127 127),(R (R Z4582 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5342 u32 32) u42 42) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z943 u23 23) u27 27),Z6448,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨Z2073,(R (R Z7821 u52 52) u116 116),Z2073,Z2073⟩,Z3341⟩,⟨⟨(R u7 Z340 7),(R Z5644 u32 32),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),(R (R Z6712 u52 52) u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u62 (R u46 Z2351 46) 62),Z3649⟩,⟨⟨Z544,Z5998,Z544,Z544⟩,⟨(R u65 Z1695 65),(R (R Z6899 u52 52) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4028⟩,⟨⟨(R Z702 u110 110),Z6216,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1870 u116 116),(R (R Z7292 u52 52) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4782⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R (R Z5433 u27 27) u32 32) u42 42) u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1046 u23 23),Z6516,(R Z1046 u23 23),(R Z1046 u23 23)⟩,Z2207,Z3388⟩,⟨⟨(R u1 Z389 1),(R (R Z5757 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6746 u52 52) u116 116),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2440,Z3783⟩,⟨⟨Z576,Z6042,Z576,Z576⟩,⟨(R u102 Z1757 102),Z6988,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2665,(R (R Z4275 u42 42) u106 106)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z6272,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u102 Z1951 102),(R (R Z7421 u52 52) u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u121 Z2964 121),(R (R Z4866 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4927 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z794,(R (R Z6288 u52 52) u116 116),Z794,Z794⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R Z7466 u52 52) u116 116),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5439 u27 27) u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z6528 u52 52) u116 116),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2236,Z3424⟩,⟨⟨(R u65 Z421 65),(R (R Z5764 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1339,(R (R Z6762 u52 52) u116 116),Z1339,Z1339⟩,(R Z2452 u127 127),Z3803⟩,⟨⟨(R u92 Z582 92),Z6054,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1771,(R (R Z7029 u52 52) u116 116),Z1771,Z1771⟩,(R (R Z2743 u54 54) u61 61),(R Z4334 u27 27)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5016 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),Z6340,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2012 71),(R (R Z7550 u52 52) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u102 Z291 102),(R Z5490 u27 27),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1116,Z6644,Z1116,Z1116⟩,Z2262,Z3498⟩,⟨⟨Z472,Z5793,Z472,Z472⟩,⟨(R u92 Z1443 92),Z6802,(R u92 Z1443 92),(R u92 Z1443 92)⟩,Z2498,Z3864⟩,⟨⟨Z626,Z6104,Z626,Z626⟩,⟨Z1816,Z7145,Z1816,Z1816⟩,(R u63 Z2842 63),(R (R Z4562 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5269 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,Z6400,Z897,Z897⟩,⟨(R u102 Z2057 102),(R (R Z7725 u52 52) u116 116),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5614 u32 32) u42 42) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z6688,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,(R u46 Z2297 46),Z3589⟩,⟨⟨Z520,Z5960,Z520,Z520⟩,⟨(R u92 Z1651 92),Z6871,(R u92 Z1651 92),(R u92 Z1651 92)⟩,(R u121 Z2541 121),Z3982⟩,⟨⟨Z680,Z6168,Z680,Z680⟩,⟨Z1849,Z7269,Z1849,Z1849⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4602⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5356,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),Z6472,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2105 u42 42),(R (R Z7830 u52 52) u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3357⟩,⟨⟨(R u71 Z361 71),(R (R Z5665 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),Z6720,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u63 Z2404 63),Z3689⟩,⟨⟨Z550,Z6012,Z550,Z550⟩,⟨(R u65 Z1704 65),Z6920,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2612 u116 116) u118 118),(R Z4069 u32 32)⟩,⟨⟨(R u71 Z740 71),(R (R Z6228 u52 52) u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1894 u38 38),Z7308,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z2953 121),(R Z4809 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4956 u27 27) u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z798,Z6304,Z798,Z798⟩,⟨(R u7 Z1981 7),(R (R Z7472 u52 52) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5465 u27 27) u42 42) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1075 u93 93),Z6610,(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2240,Z3443⟩,⟨⟨(R u65 Z428 65),(R (R Z5772 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z6775,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,Z2459,Z3826⟩,⟨⟨Z587,Z6074,Z587,Z587⟩,⟨Z1788,(R (R Z7051 u52 52) u116 116),Z1788,Z1788⟩,(R Z2766 u118 118),(R (R (R Z4430 u32 32) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5198 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z6352,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),Z7607,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z306 7),(R Z5500 u27 27),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u118 118),Z6654,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2275,Z3505⟩,⟨⟨(R Z488 u106 106),Z5818,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u126 Z1539 126),Z6822,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2502 u110 110),Z3880⟩,⟨⟨Z647,Z6122,Z647,Z647⟩,⟨Z1820,(R (R Z7161 u52 52) u116 116),Z1820,Z1820⟩,Z2858,(R (R Z4570 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5274 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z6424,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2062,Z7800,Z2062,Z2062⟩,Z3319⟩,⟨⟨(R u71 Z333 71),(R Z5627 u32 32),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R Z6696 u52 52) u116 116),(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,Z2332,Z3620⟩,⟨⟨Z531,Z5972,Z531,Z531⟩,⟨(R u1 Z1663 1),Z6878,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2548 121),Z4002⟩,⟨⟨Z686,Z6184,Z686,Z686⟩,⟨Z1857,Z7275,Z1857,Z1857⟩,Z2924,Z4654⟩⟩,⟨⟨⟨Z152,(R (R Z5376 u42 42) u106 106),Z152,Z152⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z6486 u52 52) u116 116),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u121 Z2126 121),(R (R Z7844 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3375⟩,⟨⟨(R u71 Z365 71),(R (R Z5670 u42 42) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1232,Z6728,Z1232,Z1232⟩,(R u63 Z2418 63),Z3706⟩,⟨⟨Z557,(R (R Z6022 u52 52) u116 116),Z557,Z557⟩,⟨(R Z1736 u42 42),Z6934,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2635 u52 52),Z4102⟩,⟨⟨(R Z754 u95 95),Z6240,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u102 Z1900 102),Z7336,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u121 Z2957 121),(R (R Z4859 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4983 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z803,Z6324,Z803,Z803⟩,⟨(R u7 Z1990 7),(R (R Z7484 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z269 u38 38),(R (R (R Z5469 u27 27) u42 42) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1082,Z6628,Z1082,Z1082⟩,Z2248,Z3469⟩,⟨⟨Z440,(R (R Z5777 u42 42) u106 106),Z440,Z440⟩,⟨(R u92 (R u84 Z1428 84) 92),Z6788,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R u46 Z2469 46),Z3833⟩,⟨⟨(R u92 Z591 92),Z6082,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨Z1796,(R (R Z7066 u52 52) u116 116),Z1796,Z1796⟩,Z2825,(R Z4450 u32 32)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5218 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,Z6360,Z869,Z869⟩,⟨Z2024,Z7627,Z2024,Z2024⟩,(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩,⟨⟨(R u71 Z320 71),(R Z5590 u32 32),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z6666 u52 52) u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2287,Z3545⟩,⟨⟨(R Z492 u106 106),Z5829,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u126 Z1545 126),(R (R Z6837 u52 52) u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2507,Z3884⟩,⟨⟨Z652,Z6142,Z652,Z652⟩,⟨Z1827,(R (R Z7172 u52 52) u116 116),Z1827,Z1827⟩,(R Z2873 u127 127),(R (R Z4576 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5323 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z938 u20 20) u23 23) u27 27),Z6440,(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,⟨(R u102 Z2069 102),(R (R Z7813 u52 52) u116 116),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3327⟩,⟨⟨(R u7 Z337 7),(R Z5634 u32 32),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),(R (R Z6704 u52 52) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z2344 u110 110),Z3642⟩,⟨⟨Z540,Z5984,Z540,Z540⟩,⟨(R u65 Z1689 65),(R (R Z6883 u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2560,(R (R Z4012 u42 42) u106 106)⟩,⟨⟨Z695,Z6206,Z695,Z695⟩,⟨(R Z1867 u116 116),Z7287,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2928 u118 118),(R Z4738 u32 32)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5380 u42 42) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6508,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2194,(R (R Z7852 u52 52) u116 116),Z2194,Z2194⟩,Z3384⟩,⟨⟨(R u71 Z369 71),(R (R Z5754 u42 42) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1282 u93 93),Z6743,(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2432,Z3776⟩,⟨⟨Z573,Z6036,Z573,Z573⟩,⟨(R u102 Z1750 102),(R (R Z6957 u52 52) u116 116),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2662 u116 116),(R Z4256 u27 27)⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z6264,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1911,(R (R Z7381 u52 52) u116 116),Z1911,Z1911⟩,(R u121 Z2961 121),(R (R Z4863 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4994,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z809,Z6332,Z809,Z809⟩,⟨(R u7 Z1996 7),(R (R Z7520 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z287,(R Z5481 u27 27),Z287,Z287⟩,⟨Z1105,Z6636,Z1105,Z1105⟩,Z2252,Z3488⟩,⟨⟨Z454,(R (R Z5783 u42 42) u106 106),Z454,Z454⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6794,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,Z2487,Z3859⟩,⟨⟨(R u29 Z605 29),(R (R Z6094 u52 52) u116 116),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1808,Z7079,Z1808,Z1808⟩,(R u63 Z2833 63),(R (R Z4553 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5239 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),Z6380,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2052 u38 38),(R (R Z7671 u52 52) u116 116),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5610 u32 32) u42 42) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z6678,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2292 u106 106),Z3550⟩,⟨⟨(R (R Z516 u15 15) u27 27),Z5869,(R (R Z516 u15 15) u27 27),(R (R Z516 u15 15) u27 27)⟩,⟨(R u92 Z1644 92),Z6864,(R u92 Z1644 92),(R u92 Z1644 92)⟩,(R u57 Z2521 57),Z3939⟩,⟨⟨Z663,Z6154,Z663,Z663⟩,⟨Z1836,(R (R Z7200 u52 52) u116 116),Z1836,Z1836⟩,(R Z2877 u127 127),(R (R Z4583 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5345 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z6450,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2074,Z7824,Z2074,Z2074⟩,Z3351⟩,⟨⟨(R u7 Z341 7),(R Z5647 u32 32),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),Z6715,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u62 (R u46 Z2358 46) 62),Z3651⟩,⟨⟨Z545,Z6002,Z545,Z545⟩,⟨(R u65 Z1698 65),Z6901,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2596,Z4030⟩,⟨⟨(R Z703 u110 110),Z6218,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1871,Z7293,Z1871,Z1871⟩,(R u121 Z2949 121),(R (R Z4789 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5435 u27 27) u32 32),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1050,Z6518,Z1050,Z1050⟩,Z2220,Z3390⟩,⟨⟨(R u1 Z392 1),(R (R Z5758 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6750,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2448 u127 127),Z3784⟩,⟨⟨(R u92 Z578 92),Z6044,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R Z1762 u106 106),(R (R Z6990 u52 52) u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2719,(R (R Z4276 u42 42) u106 106)⟩,⟨⟨Z785,Z6276,Z785,Z785⟩,⟨(R u102 Z1954 102),(R (R Z7442 u52 52) u116 116),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u126 (R u121 Z2992 121) 126),Z4868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4939 u32 32),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z795,Z6292,Z795,Z795⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7469,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5441 u27 27) u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,Z6532,Z1072,Z1072⟩,Z2237,Z3425⟩,⟨⟨(R u65 Z422 65),(R (R Z5768 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1370 92),Z6764,(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R Z2453 u127 127),Z3805⟩,⟨⟨Z583,Z6056,Z583,Z583⟩,⟨Z1773,(R (R Z7032 u52 52) u116 116),Z1773,Z1773⟩,(R (R Z2744 u54 54) u61 61),(R Z4356 u27 27)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5017 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z6342 u52 52) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2013 71),(R (R Z7559 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u102 Z292 102),(R Z5495 u27 27),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1119,(R (R Z6646 u52 52) u116 116),Z1119,Z1119⟩,(R Z2264 u42 42),Z3500⟩,⟨⟨Z477,Z5794,Z477,Z477⟩,⟨(R u31 (R u29 Z1458 29) 31),(R (R Z6804 u52 52) u116 116),(R u31 (R u29 Z1458 29) 31),(R u31 (R u29 Z1458 29) 31)⟩,Z2499,Z3866⟩,⟨⟨Z629,Z6112,Z629,Z629⟩,⟨Z1817,(R (R Z7150 u52 52) u116 116),Z1817,Z1817⟩,Z2852,(R (R Z4565 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5270 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),Z6404,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z2058 102),Z7727,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5615 u32 32) u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),Z6690,(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z1204 u20 20) u23 23) u32 32)⟩,(R u46 Z2299 46),Z3591⟩,⟨⟨Z522,Z5964,Z522,Z522⟩,⟨Z1652,(R (R Z6872 u52 52) u116 116),Z1652,Z1652⟩,(R u121 Z2542 121),Z3988⟩,⟨⟨Z681,Z6172,Z681,Z681⟩,⟨Z1851,(R (R Z7270 u52 52) u116 116),Z1851,Z1851⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4603⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5373 u42 42) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z998 84) 92),Z6476,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u121 Z2121 121),(R (R Z7832 u52 52) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3359⟩,⟨⟨(R u71 Z362 71),(R (R Z5666 u42 42) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1226 84),Z6723,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2406,Z3690⟩,⟨⟨Z551,Z6014,Z551,Z551⟩,⟨Z1712,Z6921,Z1712,Z1712⟩,Z2613,(R (R Z4082 u42 42) u106 106)⟩,⟨⟨(R u71 Z742 71),Z6232,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1895 u38 38),Z7309,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u121 Z2954 121),(R (R (R Z4828 u32 32) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4961 u27 27),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z799,Z6308,Z799,Z799⟩,⟨(R u7 Z1984 7),Z7480,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5466 u27 27) u42 42) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z6614,Z1076,Z1076⟩,Z2241,Z3445⟩,⟨⟨(R u65 Z430 65),(R (R Z5774 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1423 92),(R (R Z6777 u52 52) u116 116),(R u92 Z1423 92),(R u92 Z1423 92)⟩,Z2461,Z3827⟩,⟨⟨(R u92 Z588 92),Z6076,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1790,Z7054,Z1790,Z1790⟩,(R Z2767 u118 118),(R (R (R Z4431 u32 32) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5209 u27 27) u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z6354,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2021 71),(R (R Z7616 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R Z5503 u27 27),(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R Z1127 u118 118),Z6656,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2277,Z3506⟩,⟨⟨(R Z489 u106 106),Z5820,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u126 Z1541 126),Z6825,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2503 u110 110),Z3881⟩,⟨⟨(R Z649 u93 93),Z6124,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1822,(R (R Z7165 u52 52) u116 116),Z1822,Z1822⟩,Z2863,(R (R Z4571 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5275 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,Z6428,Z910,Z910⟩,⟨Z2064,(R (R Z7801 u52 52) u116 116),Z2064,Z2064⟩,Z3322⟩,⟨⟨Z334,(R Z5628 u32 32),Z334,Z334⟩,⟨(R u84 Z1209 84),Z6698,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2334,Z3632⟩,⟨⟨Z532,Z5974,Z532,Z532⟩,⟨(R u1 Z1666 1),(R (R Z6879 u52 52) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2550 121),(R (R Z4009 u42 42) u106 106)⟩,⟨⟨Z689,Z6188,Z689,Z689⟩,⟨Z1859,(R (R Z7276 u52 52) u116 116),Z1859,Z1859⟩,(R (R Z2925 u116 116) u118 118),Z4666⟩⟩,⟨⟨⟨Z159,(R (R Z5377 u42 42) u106 106),Z159,Z159⟩,⟨(R u84 Z1008 84),(R (R Z6488 u52 52) u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2128 121),(R (R Z7846 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3376⟩,⟨⟨(R u71 Z366 71),Z5685,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z6729 u52 52) u116 116),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,(R Z2423 u15 15),Z3729⟩,⟨⟨Z559,(R (R Z6024 u52 52) u116 116),Z559,Z559⟩,⟨(R u102 Z1739 102),Z6939,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2658,(R (R Z4216 u42 42) u106 106)⟩,⟨⟨Z758,Z6244,Z758,Z758⟩,⟨(R u102 Z1902 102),Z7370,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z2958 121),(R (R Z4860 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4987 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z805,Z6326,Z805,Z805⟩,⟨(R u7 Z1992 7),Z7508,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5470 u27 27) u42 42) u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1088,Z6630,Z1088,Z1088⟩,Z2249,Z3470⟩,⟨⟨Z443,(R (R Z5779 u42 42) u106 106),Z443,Z443⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6789,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,Z2472,Z3835⟩,⟨⟨(R u92 Z592 92),Z6084,(R u92 Z592 92),(R u92 Z592 92)⟩,⟨Z1797,Z7070,Z1797,Z1797⟩,Z2826,(R (R Z4474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5219 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,Z6370,Z873,Z873⟩,⟨Z2030,(R (R Z7628 u52 52) u116 116),Z2030,Z2030⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u71 Z321 71),(R Z5591 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z6668 u52 52) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2289 u106 106),Z3546⟩,⟨⟨Z493,Z5832,Z493,Z493⟩,⟨(R u126 Z1546 126),Z6860,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2509 57),Z3895⟩,⟨⟨Z653,Z6144,Z653,Z653⟩,⟨Z1829,Z7181,Z1829,Z1829⟩,Z2874,(R (R Z4577 u42 42) u106 106)⟩⟩,⟨⟨⟨Z87,(R Z5324 u27 27),Z87,Z87⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z6442 u52 52) u116 116),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u102 Z2070 102),(R (R Z7815 u52 52) u116 116),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3328⟩,⟨⟨(R u7 Z338 7),(R Z5639 u32 32),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1217,Z6708,Z1217,Z1217⟩,(R Z2345 u110 110),Z3644⟩,⟨⟨Z541,Z5986,Z541,Z541⟩,⟨(R u65 Z1692 65),Z6885,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4014⟩,⟨⟨(R Z700 u110 110),Z6208,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1868 u116 116),(R (R Z7288 u52 52) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R Z2930 u116 116) u118 118),(R (R Z4741 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5382,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1023,Z6512,Z1023,Z1023⟩,Z2196,Z3385⟩,⟨⟨(R u71 Z370 71),(R (R Z5755 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,Z6744,Z1288,Z1288⟩,Z2434,Z3778⟩,⟨⟨Z574,Z6038,Z574,Z574⟩,⟨(R u102 Z1751 102),Z6978,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R Z2663 u116 116),(R (R Z4273 u42 42) u106 106)⟩,⟨⟨(R Z780 u15 15),Z6266,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1914,Z7392,Z1914,Z1914⟩,(R u121 Z2962 121),(R (R Z4864 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5012 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,Z6334,Z811,Z811⟩,⟨(R u7 Z1997 7),Z7547,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u102 Z288 102),(R Z5483 u27 27),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1108,Z6638,Z1108,Z1108⟩,Z2259,Z3489⟩,⟨⟨Z457,(R (R Z5784 u42 42) u106 106),Z457,Z457⟩,⟨(R u92 (R u84 Z1437 84) 92),Z6799,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,Z2488,Z3860⟩,⟨⟨(R u29 Z609 29),(R (R Z6096 u52 52) u116 116),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1813,(R (R Z7080 u52 52) u116 116),Z1813,Z1813⟩,(R u63 Z2836 63),(R (R Z4554 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5243 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),Z6386,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2053 u38 38),Z7682,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5611 u32 32) u42 42) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1177 u95 95),Z6680,(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2293,Z3563⟩,⟨⟨(R Z517 u27 27),Z5954,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1646,Z6865,Z1646,Z1646⟩,(R u57 Z2522 57),Z3947⟩,⟨⟨(R u46 Z665 46),Z6160,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1845,(R (R Z7225 u52 52) u116 116),Z1845,Z1845⟩,Z2878,Z4590⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5347 u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),Z6452,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2075,(R (R Z7825 u52 52) u116 116),Z2075,Z2075⟩,Z3352⟩,⟨⟨(R u7 Z342 7),(R Z5648 u32 32),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z6716,Z1222,Z1222⟩,(R u62 (R u46 Z2364 46) 62),Z3661⟩,⟨⟨Z546,Z6004,Z546,Z546⟩,⟨(R u65 Z1700 65),(R (R Z6915 u52 52) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2607 u116 116) u118 118),Z4036⟩,⟨⟨(R Z704 u110 110),Z6220,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1885,Z7295,Z1885,Z1885⟩,(R u121 Z2950 121),Z4797⟩⟩,⟨⟨⟨Z189,(R (R Z5436 u27 27) u32 32),Z189,Z189⟩,⟨Z1053,Z6520,Z1053,Z1053⟩,Z2222,Z3413⟩,⟨⟨(R u1 Z398 1),(R (R Z5759 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6757,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2449,Z3787⟩,⟨⟨Z579,Z6046,Z579,Z579⟩,⟨Z1765,(R (R Z7014 u52 52) u116 116),Z1765,Z1765⟩,Z2735,Z4306⟩,⟨⟨Z787,Z6280,Z787,Z787⟩,⟨(R u102 Z1957 102),Z7461,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u126 (R u121 Z2996 121) 126),Z4869⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25744 ok25744)
