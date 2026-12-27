import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s37881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441003) (lf 936842186350477334) (lf 57349)) (node (lf 1026915284114751620) (lf 918817891967893528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 954873077803057210) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892553) (lf 1103496271471706186) (lf 1892553) (lf 1892553))) (node (node (lf 684626317392527492) (lf 100059182333963) (lf 6494019616045590200356) (lf 684626317392527492)) (node (lf 130304007577741) (lf 9150566928849641881624) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 8412634141893413404744) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7231889363602151653384) (lf 1859795) (lf 1859795))) (node (node (lf 663569) (lf 1026920777309929483) (lf 1071947978161979430) (lf 663569)) (node (lf 34638307581975) (lf 1026937269984591912) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 9150593986731289870426) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 7305604284502109274124) (lf 3211543) (lf 3211543))) (node (node (lf 86871821664394) (lf 1008918473160097803) (lf 86871821664394) (lf 86871821664394)) (node (lf 6644359235) (lf 8486529189186280128556) (lf 6644359235) (lf 6644359235)) (node (lf 15101321375) (lf 16443179030) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 3408249) (lf 6125057707475405668378) (lf 1597573)) (node (lf 1035923583015338118) (lf 9150359763266782461976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1035947767908483130) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 630578720528236552) (lf 1941613) (lf 1941613))) (node (node (lf 3020005381) (lf 123154362794024) (lf 891813892295540772) (lf 3020005381)) (node (lf 7449468971) (lf 954857684640038952) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 8486511190180933402696) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007723) (lf 101164197281800) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 123154631229498) (lf 909828291610361904) (lf 14161191059)) (node (lf 136901614297241) (lf 7379517379178834346028) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769369) (lf 134699302215688) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162407) (lf 7305658327697637818380) (lf 3162407) (lf 3162407))) (node (node (lf 516127) (lf 1026937272601968724) (lf 516127) (lf 516127)) (node (lf 55531042054213) (lf 7822284278442500816950) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709958095056) (lf 1103478676735262756) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293515) (lf 7231916391796985692180) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483134469) (lf 83571943604235) (lf 7305676349792728727578) (lf 2483134469)) (node (lf 58827831861283) (lf 1035911484024504344) (lf 58827831861283) (lf 58827831861283)) (node (lf 59928551710789) (lf 8486403099391829803072) (lf 59928551710789) (lf 59928551710789)) (node (lf 1648378493627121710) (lf 792708304429301768) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 647185) (lf 918828891312324652) (lf 828755801064947750) (lf 647185)) (node (lf 35737416622121) (lf 1116992771199516712) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101206729) (lf 8412697194487219961932) (lf 15101206729) (lf 15101206729)) (node (lf 1818814) (lf 8781559980984648679432) (lf 1818814) (lf 1818814))) (node (node (lf 954846693886673028) (lf 954868683447631936) (lf 104465953390654) (lf 954846693886673028)) (node (lf 35738356244535) (lf 8043645201829859950636) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 1103512759717183496) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440941) (lf 7453367388276404027404) (lf 3440941) (lf 3440941))) (node (node (lf 794689) (lf 119853881704459) (lf 794689) (lf 794689)) (node (lf 125908377247941) (lf 918834386655871030) (lf 125908377247941) (lf 125908377247941)) (node (lf 55531981545509) (lf 134702523826218) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473749) (lf 8781532965983954173972) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 954846692946640920) (lf 7453376403172240179226) (lf 1105927)) (node (lf 59926403964941) (lf 9150485864056349065240) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 8412697187890150195264) (lf 121509793800333) (lf 121509793800333)) (node (lf 1712305) (lf 7010501413119470108680) (lf 1712305) (lf 1712305))) (node (node (lf 1302663) (lf 1116987274916986924) (lf 7231979452087373643814) (lf 1302663)) (node (lf 1466419) (lf 1116998268757737512) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 8486484175180238897236) (lf 1728659) (lf 1728659)) (node (lf 3211529) (lf 666609716570521612) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 954873081225707592) (lf 891820484265033796) (lf 48929945346057)) (node (lf 175926223028272) (lf 918828889097732140) (lf 175926223028272) (lf 175926223028272)) (node (lf 761933) (lf 134700106694676) (lf 761933) (lf 761933)) (node (lf 3424567) (lf 1071938082556788756) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 125351439925259) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106405347334) (lf 8486529194683838267446) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13208400242012121219142) (lf 134703731900490) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408225) (lf 747687700647411734) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548869) (lf 3162479) (lf 936845484885409814) (lf 548869)) (node (lf 56628003282983) (lf 1026904284635398168) (lf 56628003282983) (lf 56628003282983)) (node (lf 12101460473106039078920) (lf 1035937872303685690) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16711983305) (lf 1103512764549021776) (lf 16711983305) (lf 16711983305))) (node (node (lf 900803498022609030) (lf 9328607272) (lf 7453250307880231714852) (lf 900803498022609030)) (node (lf 8707709976289488486564) (lf 9150593950447406153752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 8043735289215570313288) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 765686709349597192) (lf 2040053) (lf 2040053))) (node (node (lf 14026940557) (lf 105562176487482) (lf 792726998811541546) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 1008926169741606952) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1818834) (lf 1035947768177016922) (lf 1818834) (lf 1818834)) (node (lf 3326231) (lf 6125057699778824273932) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 1035940071326973963) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 9150620983040286703660) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 134704133701654) (lf 14967070879) (lf 14967070879)) (node (lf 3227973) (lf 828753600833699860) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3506553) (lf 7305649328194964455450) (lf 1204363)) (node (lf 26940786663461) (lf 7822239225953552613400) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 1035951066443415610) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 6124985639985762959368) (lf 7315693645) (lf 7315693645))) (node (node (lf 95117487743109) (lf 125353654517800) (lf 7453340379872779288612) (lf 95117487743109)) (node (lf 11879702699) (lf 1035922479140667432) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 1026930673317609544) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 893021) (lf 7674701293364533772296) (lf 893021) (lf 893021))) (node (node (lf 1220629) (lf 126450682773515) (lf 855780692129726512) (lf 1220629)) (node (lf 136351858475160) (lf 8264961094718503436332) (lf 136351858475160) (lf 136351858475160)) (node (lf 1794139) (lf 1103466580228128776) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 765688908372852748) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 116555346771979) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 9150449851752004452406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 1103492970386636836) (lf 6913040483) (lf 6913040483)) (node (lf 3490125) (lf 8781442893991406600212) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 126452897726475) (lf 7231916395095520575514) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 7527136356769936703512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947140) (lf 8265060184905422045248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958095) (lf 909801896485765128) (lf 1958095) (lf 1958095))) (node (node (lf 385055) (lf 981879286095626284) (lf 7231916401692590342182) (lf 385055)) (node (lf 91880723694654925561987088) (lf 119852807700520) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8265082710607389065360) (lf 8412724216084984234060) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195139) (lf 666609712141336588) (lf 3195139) (lf 3195139))) (node (node (lf 116558434312324) (lf 1008911876090232843) (lf 936857586492899398) (lf 116558434312324)) (node (lf 96111964126363120197550110) (lf 7822320301741961707564) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 990912328639266970) (lf 1103466580496564236) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178801) (lf 7674755338759085572108) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 1117012563684425818) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 8412670160794827784246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134568224772871192612) (lf 134701583630378) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3277145) (lf 7674755343157132083220) (lf 3277145) (lf 3277145)))) (node (node (node (lf 581639) (lf 981868287690473483) (lf 909811793030365210) (lf 581639)) (node (lf 11068532859376786292772) (lf 8412634115505134338072) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707800064226900869260) (lf 8412724209487914467392) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 7674584199774221926408) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 900819990092513334) (lf 7453367402570055188518) (lf 1695903)) (node (lf 3959873587) (lf 1008916274136809512) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076821) (lf 8486511196778003169364) (lf 51133264076821) (lf 51133264076821)) (node (lf 3326217) (lf 738667307118805004) (lf 3326217) (lf 3326217))) (node (node (lf 5972893705) (lf 1008916276754251848) (lf 999906875724726340) (lf 5972893705)) (node (lf 106115557171377) (lf 8412670155297269645356) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305045) (lf 1103475377126588436) (lf 15101305045) (lf 15101305045)) (node (lf 3440955) (lf 6493947549655459119124) (lf 3440955) (lf 3440955))) (node (node (lf 3020234789) (lf 126450951569419) (lf 3020234789) (lf 3020234789)) (node (lf 15503794375) (lf 9150620988537844842550) (lf 15503794375) (lf 15503794375)) (node (lf 15504007367) (lf 134706147819630) (lf 15504007367) (lf 15504007367)) (node (lf 3375461) (lf 882795691481792534) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 909831583300042774) (lf 286739)) (node (lf 88858040197222780681601030) (lf 774702702684110872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 1026932871938015290) (lf 14027399367) (lf 14027399367)) (node (lf 59930565173323) (lf 630578716099051528) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 352267) (lf 112159246352424) (lf 7010555471708161441828) (lf 352267)) (node (lf 8707709976289488437388) (lf 1035911484293300248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 954873079279550536) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 7305703361494888349704) (lf 8121147447) (lf 8121147447))) (node (node (lf 936845489248239752) (lf 112159246352442) (lf 7305793452179133595690) (lf 936845489248239752)) (node (lf 105015642841255) (lf 1117012562409111592) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332425) (lf 1026943867457142880) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490077) (lf 7010501415318493364236) (lf 3490077) (lf 3490077))) (node (node (lf 1812111373) (lf 1117004866834595916) (lf 1812111373) (lf 1812111373)) (node (lf 15235342531) (lf 918834384642457654) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 1103475377529241626) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 7674593213570546450452) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 3375485) (lf 828753601236353050) (lf 1597587)) (node (lf 1333091880732508196) (lf 8486322012608304431128) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8043708269824413548682) (lf 1117018059967332410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941709) (lf 7305577260705321746440) (lf 1941709) (lf 1941709))) (node (node (lf 774698310208405636) (lf 9329000488) (lf 7674737337554715590692) (lf 774698310208405636)) (node (lf 11745452199) (lf 900819985864507432) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 1117002666804592712) (lf 14027448525) (lf 14027448525)) (node (lf 2007229) (lf 882780299661443080) (lf 2007229) (lf 2007229))) (node (node (lf 5704458261) (lf 136348502523962) (lf 882802289893998640) (lf 5704458261)) (node (lf 32439015923739) (lf 918828887084318764) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 1103478674856214536) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522857) (lf 792710506137124876) (lf 3522857) (lf 3522857))) (node (node (lf 14966579355) (lf 1117009265149542484) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 8265042165009354391606) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181459491) (lf 1103478676869480486) (lf 7181459491) (lf 7181459491)) (node (lf 3260753) (lf 936849887495585812) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221568645) (lf 819738704125280280) (lf 891813891624452122) (lf 13221568645)) (node (lf 94569476931722) (lf 864774698452910104) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724082829) (lf 9150503900445091135552) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 6272586614173472079880) (lf 1958125) (lf 1958125))) (node (node (lf 1187979) (lf 1026915279751708683) (lf 855785095410728998) (lf 1187979)) (node (lf 11215908654132681310224) (lf 136347495383080) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6107586579) (lf 8486529206778466173004) (lf 6107586579) (lf 6107586579)) (node (lf 3293443) (lf 6272559594774731063308) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856673923078) (lf 1035933476472012864) (lf 114361558040656) (lf 10256632915856673923078)) (node (lf 12953575607) (lf 8486403088396713525292) (lf 12953575607) (lf 12953575607)) (node (lf 6241869909) (lf 134702523580428) (lf 6241869909) (lf 6241869909)) (node (lf 3375413) (lf 693635708220522516) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 1035951068926492768) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 8265123229802647207990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 1103490772168654896) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440987) (lf 936830092259754004) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 1026904286984699928) (lf 6494001601647080685604) (lf 1122313)) (node (lf 97318390292645) (lf 8265096191712208519192) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 8486529200181396406336) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 7010510420318724866056) (lf 1007667) (lf 1007667))) (node (node (lf 1140957193) (lf 954863182198259723) (lf 7674737338654227218470) (lf 1140957193)) (node (lf 3422855189) (lf 1117002666804314152) (lf 3422855189) (lf 3422855189)) (node (lf 12544200349672429731860) (lf 1026937270387376212) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3293453) (lf 909804095509020684) (lf 3293453) (lf 3293453))) (node (node (lf 101165338624136) (lf 1035937874518523976) (lf 999910174259609674) (lf 101165338624136)) (node (lf 106115624272048) (lf 8265123224305089069100) (lf 106115624272048) (lf 106115624272048)) (node (lf 1826911) (lf 1103489670777962516) (lf 1826911) (lf 1826911)) (node (lf 3211583) (lf 7305604288900155785236) (lf 3211583) (lf 3211583))) (node (node (lf 6778363941) (lf 1117019159478976523) (lf 6778363941) (lf 6778363941)) (node (lf 1646665) (lf 954868679756480570) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1103492972534120516) (lf 15503777959) (lf 15503777959)) (node (lf 3506533) (lf 101166210138134) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 936859778536783894) (lf 1106053)) (node (lf 127005338427555) (lf 7822194189957278826520) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912455598217) (lf 116555346772026) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261609002) (lf 828739306377019400) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1400971) (lf 116553870016523) (lf 7674638258362913259556) (lf 1400971)) (node (lf 4228259887) (lf 94561892663336) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 8486484168583169130568) (lf 16040845519) (lf 16040845519)) (node (lf 25233924214) (lf 882806691161735176) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812127763) (lf 116553870163979) (lf 7674755355251759988778) (lf 1812127763)) (node (lf 104465954168998) (lf 1117015860944044072) (lf 104465954168998) (lf 104465954168998)) (node (lf 48933972287513) (lf 1117015860944126048) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277089) (lf 738667310608580620) (lf 3277089) (lf 3277089))) (node (node (lf 1279072873453092876) (lf 981901276328181844) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1613893) (lf 100062672142390) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 909811795379175450) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457353) (lf 7231889370199221420052) (lf 3457353) (lf 3457353)))) (node (node (node (lf 872488965) (lf 3473789) (lf 6494019610548032061466) (lf 872488965)) (node (lf 1400875) (lf 954846689523875864) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 7822320312737077985344) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906480301) (lf 8191020976244990836744) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891447050372) (lf 94561892663307) (lf 8191264186018032074788) (lf 918828891447050372)) (node (lf 16040452263) (lf 1008906378532012072) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 8486457149184428113996) (lf 114912724066449) (lf 114912724066449)) (node (lf 134156258083004) (lf 891787498916200456) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 696341) (lf 900825487650652224) (lf 909823887658270768) (lf 696341)) (node (lf 11585104749883086422042) (lf 1116987273641410604) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350219) (lf 1103492968507588616) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260715) (lf 936849886958714892) (lf 3260715) (lf 3260715))) (node (node (lf 204817) (lf 1026940571136852058) (lf 204817) (lf 204817)) (node (lf 117111747322053) (lf 9150485880549023481910) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007363) (lf 1103492970520854566) (lf 15504007363) (lf 15504007363)) (node (lf 3342675) (lf 7305793440084505690132) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11074183301) (lf 864774695634010119) (lf 1071957876719599642) (lf 11074183301)) (node (lf 26941055131661) (lf 8265042148516679974936) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 8486457142587358347328) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040730801) (lf 7674539163777948139528) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695889) (lf 94565113888779) (lf 936849888703545382) (lf 1695889)) (node (lf 12953460909) (lf 981890277923356712) (lf 12953460909) (lf 12953460909)) (node (lf 14295916739) (lf 9150621000632472748108) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 7231790286609372577804) (lf 3449251) (lf 3449251))) (node (node (lf 13745439023113) (lf 1116998268757737483) (lf 7674755366246876266558) (lf 13745439023113)) (node (lf 12819292319) (lf 8043699245025388494892) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 1103496267310956556) (lf 6510321741) (lf 6510321741)) (node (lf 3506485) (lf 101165002047508) (lf 3506485) (lf 3506485))) (node (node (lf 12013854883) (lf 1117015860944044043) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 8412724203990356328502) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 1103512762401538096) (lf 1892455) (lf 1892455)) (node (lf 3162463) (lf 101165404733462) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79791760533807327459983364) (lf 1116976279800709144) (lf 7305658340891777351716) (lf 79791760533807327459983364)) (node (lf 103915460059277) (lf 9150539907251877609496) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 1116998268758081600) (lf 7449747535) (lf 7449747535)) (node (lf 13651140118577370775602) (lf 7674593206973476683784) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 139273) (lf 1008906381149601846) (lf 8191264187117543702566) (lf 139273)) (node (lf 20669825044) (lf 112157300195368) (lf 20669825044) (lf 20669825044)) (node (lf 117112149942421) (lf 1117009263874359380) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 6493947545257412608012) (lf 3260687) (lf 3260687))) (node (node (lf 3959676955) (lf 1117002668079775816) (lf 3959676955) (lf 3959676955)) (node (lf 5033730115) (lf 8412724198492798189612) (lf 5033730115) (lf 5033730115)) (node (lf 15101321435) (lf 134700107235348) (lf 15101321435) (lf 15101321435)) (node (lf 3350935) (lf 6125057704176870785044) (lf 3350935) (lf 3350935))) (node (node (lf 94569074278532) (lf 819738698689347608) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 1035933474257109050) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892581) (lf 1103492972668338246) (lf 1892581) (lf 1892581)) (node (lf 3424615) (lf 91265370996758) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 90117) (lf 3457387) (lf 882802288551657494) (lf 90117)) (node (lf 125355869642884) (lf 954846689523728408) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 981894675969933370) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711999689) (lf 134703731114058) (lf 16711999689) (lf 16711999689))) (node (node (lf 7379382255801213173892) (lf 100064886702120) (lf 828755800930730020) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 8412724187497681911832) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 8486421118188385828936) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 7305676339897124077576) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 1035927976698888203) (lf 828759099868315690) (lf 5436219409)) (node (lf 65425170161687) (lf 1035944469373550632) (lf 65425170161687) (lf 65425170161687)) (node (lf 1098999269653250196) (lf 8486529214475047567450) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227927) (lf 7453178237092054122508) (lf 3227927) (lf 3227927))) (node (node (lf 981871590588432522) (lf 1008918476045942860) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97322144410151951708749891) (lf 1026915280154820652) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1827035) (lf 134703328296982) (lf 1827035) (lf 1827035)) (node (lf 3391811) (lf 738671708655091732) (lf 3391811) (lf 3391811)))) (node (node (node (lf 1204359) (lf 3424633) (lf 6272631660065350516762) (lf 1204359)) (node (lf 1035927981061849222) (lf 819738698957897752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 119853881704506) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742821) (lf 666607513118081032) (lf 7315742821) (lf 7315742821))) (node (node (lf 5167489029) (lf 123151745089547) (lf 909828290805055524) (lf 5167489029)) (node (lf 4228243495) (lf 981879282806915112) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 1008916274808094792) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007707) (lf 1071957875511640072) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 125351036928011) (lf 1071957878195994672) (lf 12013756563)) (node (lf 136902151184537) (lf 7527091331768779194412) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426767385) (lf 1103458883646619656) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211559) (lf 7453232280287582666764) (lf 3211559) (lf 3211559))) (node (node (lf 778271) (lf 1035944471588290644) (lf 778271) (lf 778271)) (node (lf 55530236715013) (lf 8043645207327418089526) (lf 55530236715013) (lf 55530236715013)) (node (lf 15101313232) (lf 134702523777060) (lf 15101313232) (lf 15101313232)) (node (lf 3342667) (lf 7305703368091958116372) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 9060024331) (lf 7453250302382673575962) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 83569997725720) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 900825485704495168) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648378493358686254) (lf 101164196741128) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 253963) (lf 954857684640038923) (lf 7231889380094826070054) (lf 253963)) (node (lf 35737416605737) (lf 109955995090984) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085524113) (lf 8486484170782192386124) (lf 123709085524113) (lf 123709085524113)) (node (lf 15973728446) (lf 936823495189987336) (lf 15973728446) (lf 15973728446))) (node (node (lf 116558434312338) (lf 981890277923356683) (lf 891820490707484740) (lf 116558434312338)) (node (lf 35738356211759) (lf 8412580083304722071596) (lf 35738356211759) (lf 35738356211759)) (node (lf 999920078253867210) (lf 1103463281961631756) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457325) (lf 882782498684698636) (lf 3457325) (lf 3457325))) (node (node (lf 6510092313) (lf 119856096428122) (lf 6510092313) (lf 6510092313)) (node (lf 117111747289221) (lf 9150503894947532996662) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603340847750594628) (lf 1103489672254357546) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3490133) (lf 7674737328758622568468) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 954846689523597323) (lf 7674737332057157451802) (lf 73735)) (node (lf 26941055082509) (lf 7822338305145354944536) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 8486484164185122619456) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857723101360) (lf 7231862342004387381256) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1433735) (lf 100059450884107) (lf 7453340380972290916390) (lf 1433735)) (node (lf 450611) (lf 918844280247222312) (lf 450611) (lf 450611)) (node (lf 14698569923) (lf 981901274113589332) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 8191020978444014092300) (lf 3227913) (lf 3227913))) (node (node (lf 1677893641) (lf 954873077803057163) (lf 7674755369545411149892) (lf 1677893641)) (node (lf 106115691421881) (lf 9150503889449974857772) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305051) (lf 1103466581033435156) (lf 15101305051) (lf 15101305051)) (node (lf 3522871) (lf 6051225691885624573972) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 125353654567012) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1026920777712959542) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208400242012121219110) (lf 134704134553680) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440993) (lf 765702099425329174) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3244399) (lf 96762929217558) (lf 155659)) (node (lf 56628540153895) (lf 1035911484024356888) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455614661) (lf 109958276907066) (lf 114912455614661) (lf 114912455614661)) (node (lf 2040009) (lf 134705073340504) (lf 2040009) (lf 2040009))) (node (node (lf 1138699) (lf 105562176487464) (lf 7674611236765148987428) (lf 1138699)) (node (lf 8707655931444491223180) (lf 8486529178191163850776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989007) (lf 8265096218100487585864) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 828759097586614280) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 105557411708939) (lf 909828291207708714) (lf 11879456905)) (node (lf 105015777091763) (lf 1026940568519524392) (lf 105015777091763) (lf 105015777091763)) (node (lf 1720518) (lf 9150621008329054142554) (lf 1720518) (lf 1720518)) (node (lf 3375389) (lf 6272631652368769122316) (lf 3375389) (lf 3375389))) (node (node (lf 221205) (lf 1035940073810214988) (lf 221205) (lf 221205)) (node (lf 15235326147) (lf 1116987273641803820) (lf 15235326147) (lf 15235326147)) (node (lf 1827023) (lf 16442392598) (lf 1827023) (lf 1827023)) (node (lf 3342661) (lf 7231871355800711905300) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 3539321) (lf 7453223280784909303834) (lf 1335435)) (node (lf 22542605918217) (lf 8043600154838469885976) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 123152416636986) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693613) (lf 6493920521460625080328) (lf 7315693613) (lf 7315693613))) (node (node (lf 112709673787525) (lf 126452897726504) (lf 7305793448880598712356) (lf 112709673787525)) (node (lf 11879702695) (lf 94565113888808) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 9150611991234194735176) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 208915397443676) (lf 855758701897170952) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 172051) (lf 126453166161978) (lf 7305793455477668479024) (lf 172051)) (node (lf 1116998273120780440) (lf 8412535047308448284716) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 51133398278219) (lf 1103472077786349576) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326247) (lf 828759097855049740) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 116557561544788) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 7527172402059630149686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 1103496268921569316) (lf 7181475939) (lf 7181475939)) (node (lf 3178833) (lf 855785094202769428) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 136348502523915) (lf 7305703371390492999706) (lf 9463472261)) (node (lf 783720904639398026) (lf 7822284261949826400280) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939107644646129676) (lf 8412634137495366893632) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958063) (lf 936823494652641288) (lf 1958063) (lf 1958063))) (node (node (lf 647199) (lf 1008900880973791243) (lf 7305703377987562766374) (lf 647199)) (node (lf 11215908654132681343016) (lf 123151745237032) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1728595) (lf 8486511192379956658252) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 5682263784414951669772) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 1026926277217255488) (lf 108863999901766) (lf 84022336846697872777953286)) (node (lf 11732417495893667069982) (lf 8043681230626878980140) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999919527894007962) (lf 1103472078054785036) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211569) (lf 909804096448970764) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 1026943869403299936) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 8486457137089800208438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603340847750348836) (lf 1103512761998884906) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3342681) (lf 909808494495481876) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122439) (lf 981868290979348504) (lf 8191264180520473935898) (lf 1122439)) (node (lf 11068532859376786292748) (lf 8486421091800106762264) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898132620) (lf 8486511185782886891584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 738665111585325064) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 900819990360948790) (lf 7674728331454972461094) (lf 1695919)) (node (lf 12282388643) (lf 1026930672914726952) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 1008922871877861460) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 765688905285681164) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 1008916277022687304) (lf 1071964470836396100) (lf 101715094446217)) (node (lf 869299194305118384) (lf 8486457131592242069548) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305037) (lf 1103478675661520916) (lf 15101305037) (lf 15101305037)) (node (lf 3473723) (lf 828747003763834900) (lf 3473723) (lf 3473723))) (node (node (lf 55528357437477) (lf 126453166194790) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503777987) (lf 1116992771199942710) (lf 15503777987) (lf 15503777987)) (node (lf 15504007335) (lf 1103492972131467326) (lf 15504007335) (lf 15504007335)) (node (lf 3391845) (lf 909817289648668694) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 107758045659158) (lf 548883)) (node (lf 88859811084653856798556166) (lf 7084324427007554584600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 1117004865827602490) (lf 114912455614601) (lf 114912455614601)) (node (lf 59930564976683) (lf 5682227753418909384712) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 614411) (lf 112159514787880) (lf 7231916400593078714404) (lf 614411)) (node (lf 1433647) (lf 9150620972045170425880) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 9150539933640156676168) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 7453277314084833198088) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 112155286781963) (lf 7453367404769078444074) (lf 1204243)) (node (lf 855785096552530086) (lf 1026943867054456872) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526963769429) (lf 9150612004428334268512) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522845) (lf 7305649320498383061004) (lf 3522845) (lf 3522845))) (node (node (lf 6241345549) (lf 1117004865827602443) (lf 6241345549) (lf 6241345549)) (node (lf 14161633475) (lf 954863182198292534) (lf 14161633475) (lf 14161633475)) (node (lf 6510338137) (lf 1103489671180615706) (lf 6510338137) (lf 6510338137)) (node (lf 3260743) (lf 747678907909849108) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 3391869) (lf 7231871359099246788634) (lf 1597603)) (node (lf 1333088032240467976) (lf 819738702179123224) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 927853687049044106) (lf 1117019159478976570) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941677) (lf 7453151213295266594824) (lf 1941677) (lf 1941677))) (node (node (lf 918813498284261508) (lf 136348502523944) (lf 891802892078989348) (lf 918813498284261508)) (node (lf 12819226795) (lf 918834384642424872) (lf 12819226795) (lf 12819226795)) (node (lf 15101206735) (lf 8043735291414593568844) (lf 15101206735) (lf 15101206735)) (node (lf 1941725) (lf 8781532959386884407304) (lf 1941725) (lf 1941725))) (node (node (lf 5704458261) (lf 136347495383051) (lf 7453376415266868084784) (lf 5704458261)) (node (lf 11585104751532957909034) (lf 1008900880973905964) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 134702523547656) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162411) (lf 882806691430170636) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 1008926169741606923) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 8412616117599299239990) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 134702523793446) (lf 15504023779) (lf 15504023779)) (node (lf 3293521) (lf 101165002588180) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10000375941) (lf 819738704393715736) (lf 909828290133966874) (lf 10000375941)) (node (lf 95668988559498) (lf 9150449835259330035736) (lf 95668988559498) (lf 95668988559498)) (node (lf 121509793849541) (lf 8043735284817523802176) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040960177) (lf 6493947543058389352456) (lf 16040960177) (lf 16040960177))) (node (node (lf 1187975) (lf 1035922479140667403) (lf 882806693175001126) (lf 1187975)) (node (lf 11879702701) (lf 900825483422728232) (lf 11879702701) (lf 11879702701)) (node (lf 12470404363979179180050) (lf 1026932872340865100) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3318163) (lf 6493920523659648335884) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 1035933474257109003) (lf 130854232637528) (lf 10256632915856606773254)) (node (lf 12953575599) (lf 900814490588217388) (lf 12953575599) (lf 12953575599)) (node (lf 6241869901) (lf 1103489670241091596) (lf 6241869901) (lf 6241869901)) (node (lf 3391797) (lf 738671705165316116) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 123152416636939) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 8486484158687564480566) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676901) (lf 1103492971191943216) (lf 15906676901) (lf 15906676901)) (node (lf 3473755) (lf 999880487445659668) (lf 3473755) (lf 3473755)))) (node (node (node (lf 40134926016521) (lf 1035911486239457304) (lf 828753601907441700) (lf 40134926016521)) (node (lf 103915728511147) (lf 8412670144302153367576) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 1026926275271098432) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 7231871349203642138632) (lf 811091) (lf 811091))) (node (node (lf 139277) (lf 954863185889493046) (lf 891803991590617126) (lf 139277)) (node (lf 20669939748) (lf 954875276826345512) (lf 20669939748) (lf 20669939748)) (node (lf 12544182333624451366932) (lf 9150611997831264501844) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162383) (lf 6051225687487578062860) (lf 3162383) (lf 3162383))) (node (node (lf 12349284488) (lf 109960223342664) (lf 999913472794493008) (lf 12349284488)) (node (lf 106115490054320) (lf 8486484153190006341676) (lf 106115490054320) (lf 106115490054320)) (node (lf 12913153249393756454942) (lf 882786899080019988) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244351) (lf 7453178241490100633620) (lf 3244351) (lf 3244351))) (node (node (lf 88255274378863047984037892) (lf 1117019160754192486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 981890277923356730) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 1103496271069052996) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539301) (lf 882796790993436694) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 111056580591638) (lf 1138821)) (node (lf 127005875298467) (lf 8043555118842196099096) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490495625) (lf 1117009263874179130) (lf 13490495625) (lf 13490495625)) (node (lf 109412288176133265261412394) (lf 7231754255613330292744) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1663115) (lf 116557561364520) (lf 792723700276658212) (lf 1663115)) (node (lf 7449485359) (lf 864785690750451752) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 981894677043822664) (lf 1712209) (lf 1712209)) (node (lf 206716307161176) (lf 891813890416492552) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570224147) (lf 116557561364538) (lf 909820589123387434) (lf 5570224147)) (node (lf 104465887019174) (lf 1117018059967332392) (lf 104465887019174) (lf 104465887019174)) (node (lf 66526426865689) (lf 9150621013826612281444) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178789) (lf 8781388846397831544844) (lf 3178789) (lf 3178789))) (node (node (lf 1302559) (lf 1008922873824018516) (lf 1302559) (lf 1302559)) (node (lf 55530505150531) (lf 1116992771199549494) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025212113) (lf 134700509888538) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490121) (lf 7305676346494193844244) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 828755800259641370) (lf 1409359877)) (node (lf 32438613270563) (lf 981868287690752024) (lf 32438613270563) (lf 32438613270563)) (node (lf 1679437) (lf 8043681241621995257920) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 693629111150755848) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 94567328596012) (lf 8781559996377811468324) (lf 139275)) (node (lf 16040583343) (lf 1026920777309929512) (lf 16040583343) (lf 16040583343)) (node (lf 15101206733) (lf 954875278302806092) (lf 15101206733) (lf 15101206733)) (node (lf 16040845503) (lf 7674755336560062316552) (lf 16040845503) (lf 16040845503))) (node (node (lf 117108257235091) (lf 900825487919087680) (lf 936845485422542896) (lf 117108257235091)) (node (lf 12953559213) (lf 7379562415175108132908) (lf 12953559213) (lf 12953559213)) (node (lf 122610379350171) (lf 1103496267042521096) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309867) (lf 7305766414088694906892) (lf 3309867) (lf 3309867))) (node (node (lf 532505) (lf 1035947770123173978) (lf 532505) (lf 532505)) (node (lf 125907840344261) (lf 7822338321638029361206) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 1103496269055787046) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 7453367392674450538516) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 864774695634010123) (lf 7453340374375221149722) (lf 13221666949)) (node (lf 59926672416811) (lf 8412616101106624823320) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323589) (lf 954868681233039424) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941713) (lf 6272631650169745866760) (lf 1941713) (lf 1941713))) (node (node (lf 1302667) (lf 94567328989228) (lf 101166210547750) (lf 1302667)) (node (lf 11879686289) (lf 1008911876090232872) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 1117004865827848268) (lf 14295916691) (lf 14295916691)) (node (lf 3547567) (lf 7305577262904345001996) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346069) (lf 918844280247222279) (lf 909831584239665214) (lf 48929945346069)) (node (lf 864796144030826654) (lf 8265060173910305767468) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 794717) (lf 134699570364428) (lf 794717) (lf 794717)) (node (lf 3522869) (lf 891794094777614356) (lf 3522869) (lf 3522869))) (node (node (lf 15235080355) (lf 1117015862219309152) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 8486511180285328752694) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029808365639) (lf 134702926594110) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277151) (lf 855768595756695574) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760605864921497911300) (lf 94560953106443) (lf 7453232293481722200100) (lf 79791760605864921497911300)) (node (lf 103915728511141) (lf 8265123213309972791320) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 7822338331533634011208) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 747672310840082440) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 1008906378532012043) (lf 8781559997477323096102) (lf 3288473609)) (node (lf 1499191) (lf 1117004865827602472) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 8412724223781565628506) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293455) (lf 828747003226963980) (lf 3293455) (lf 3293455))) (node (node (lf 3959644179) (lf 954875276826345483) (lf 3959644179) (lf 3959644179)) (node (lf 5570601027) (lf 8486511174787770613804) (lf 5570601027) (lf 5570601027)) (node (lf 1843423) (lf 1103512760522489876) (lf 1843423) (lf 1843423)) (node (lf 3408193) (lf 6272631656766815633428) (lf 3408193) (lf 3408193))) (node (node (lf 125355869642914) (lf 83566776352792) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 105560230330426) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999717) (lf 1103496271203270726) (lf 16711999717) (lf 16711999717)) (node (lf 3457383) (lf 792726996127137814) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3506539) (lf 891809487940616214) (lf 155653)) (node (lf 1368103) (lf 981868287690604568) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 1008916274136809530) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040037) (lf 134704133767248) (lf 2040037) (lf 2040037))) (node (node (lf 900799099506311300) (lf 9060171816) (lf 7010528450110397169700) (lf 900799099506311300)) (node (lf 130303739076749) (lf 8486511163792654336024) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 918844282260521032) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7453250292487068925960) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 100064887128118) (lf 7231916403891613597738) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 116555346772008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005383) (lf 1026940568922259546) (lf 14967005383) (lf 14967005383)) (node (lf 3277079) (lf 7674539165976971395084) (lf 3277079) (lf 3277079))) (node (node (lf 119857371897994) (lf 1026932871938015243) (lf 119857371897994) (lf 119857371897994)) (node (lf 13356277955) (lf 9150611975841031946284) (lf 13356277955) (lf 13356277955)) (node (lf 14967070879) (lf 134703462531094) (lf 14967070879) (lf 14967070879)) (node (lf 3178821) (lf 6272640663966070390804) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 3449251) (lf 6493992588950267789338) (lf 1335431)) (node (lf 1035927981531652230) (lf 7379517368183718068248) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 1117012562409111610) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 5682263782215928414216) (lf 7315742797) (lf 7315742797))) (node (node (lf 5167751181) (lf 125353386082344) (lf 936849888569327652) (lf 5167751181)) (node (lf 7449468967) (lf 1008900880973791272) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 9150593976835685220424) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007675) (lf 7231979435594699227144) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 125353654517818) (lf 7231979457584931782704) (lf 14161240211)) (node (lf 105565532897432) (lf 7822239236948668891180) (lf 105565532897432) (lf 105565532897432)) (node (lf 12691792317210304249880) (lf 1103463281693196296) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227943) (lf 828755799320117260) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 1035944469373550603) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 8412580088802280210486) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101296848) (lf 1103489671851704356) (lf 15101296848) (lf 15101296848)) (node (lf 3391821) (lf 7453277320681902964756) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 100064886702087) (lf 7674611231267590848538) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1116976278525132824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 9150485886046581620800) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958119) (lf 882780298318888968) (lf 1958119) (lf 1958119))) (node (node (lf 385035) (lf 954857688331354156) (lf 7453250308979743342630) (lf 385035)) (node (lf 26941055115281) (lf 112155286781992) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027399313) (lf 981896876067078220) (lf 14027399313) (lf 14027399313)) (node (lf 3162371) (lf 999873890375893000) (lf 3162371) (lf 3162371))) (node (node (lf 954846693886673028) (lf 981890281211904064) (lf 909834889216999492) (lf 954846693886673028)) (node (lf 34638576148527) (lf 864785693569187884) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253867162) (lf 666609718919331852) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506477) (lf 7453376395475658784780) (lf 3506477) (lf 3506477))) (node (node (lf 10625756967207314849808) (lf 1117012563415990362) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 125907840311429) (lf 8043735279319965663286) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603340847750594596) (lf 1103492970789290026) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3539285) (lf 891794095985967124) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 954846693215076376) (lf 891797394520850458) (lf 188423)) (node (lf 59926403915789) (lf 8043699234030272217112) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 981890278997311552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007735) (lf 7305649318299359805448) (lf 1007735) (lf 1007735))) (node (node (lf 1695879) (lf 100064886734902) (lf 855775194571587622) (lf 1695879)) (node (lf 483379) (lf 954873077803057192) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 8781316788803793485836) (lf 3260681) (lf 3260681))) (node (node (lf 5972893717) (lf 954873081494143048) (lf 909834882774548548) (lf 5972893717)) (node (lf 106115691421873) (lf 8043735273822407524396) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832853205) (lf 1103472078591655956) (lf 14832853205) (lf 14832853205)) (node (lf 3359035) (lf 6125012668180596998164) (lf 3359035) (lf 3359035))) (node (node (lf 2751766563) (lf 1117018059967332363) (lf 2751766563) (lf 2751766563)) (node (lf 13490512067) (lf 9150611981338590085174) (lf 13490512067) (lf 13490512067)) (node (lf 13208400238163494748198) (lf 16443179096) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490145) (lf 792723697592205334) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 111063023042582) (lf 286731)) (node (lf 56628540137507) (lf 83569997578264) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512069) (lf 1117002666804314170) (lf 13490512069) (lf 13490512069)) (node (lf 136354878750920) (lf 134706147213400) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 106507) (lf 105557411561483) (lf 765702102512386084) (lf 106507)) (node (lf 8707709976289488486540) (lf 1026904285038542872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 8412670170690432434248) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 7010555456314998652936) (lf 2007253) (lf 2007253))) (node (node (lf 14026940553) (lf 105562444922938) (lf 101166478983210) (lf 14026940553)) (node (lf 101717107957927) (lf 1035947767908483112) (lf 101717107957927) (lf 101717107957927)) (node (lf 1818822) (lf 1117012562409242714) (lf 1818822) (lf 1818822)) (node (lf 3391773) (lf 6493992581253686394892) (lf 3391773) (lf 3391773))) (node (node (lf 221197) (lf 112157300195339) (lf 221197) (lf 221197)) (node (lf 13624729795) (lf 864791188308705334) (lf 13624729795) (lf 13624729795)) (node (lf 1826975) (lf 134706147213334) (lf 1826975) (lf 1826975)) (node (lf 3162439) (lf 7305658332095684329492) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 3187075) (lf 6272640667264605274138) (lf 1597579)) (node (lf 26940786663433) (lf 8264961083723387158552) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 1117015860944044090) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315497005) (lf 828743704423596040) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 126450682626059) (lf 7674728330355460833316) (lf 112711552868493)) (node (lf 12819243183) (lf 1116987273641295912) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632368042000) (lf 1035937872572366920) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007277) (lf 7305793433487435923464) (lf 2007277) (lf 2007277))) (node (node (lf 5704425491) (lf 7114014731) (lf 7453367408067613327408) (lf 5704425491)) (node (lf 136352328261784) (lf 819749697295401004) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398278171) (lf 1103473177297993736) (lf 51133398278171) (lf 51133398278171)) (node (lf 3408169) (lf 7305703363693911605260) (lf 3408169) (lf 3408169))) (node (node (lf 6375858207) (lf 1117009264881107028) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943860034904068) (lf 7822320307239519846454) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181492323) (lf 134701180977188) (lf 7181492323) (lf 7181492323)) (node (lf 3211601) (lf 882806691967041556) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 83571943735320) (lf 7453277323980437848090) (lf 10000343173)) (node (lf 783720904639398026) (lf 8265006119719660945432) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114897932) (lf 8486421113790339317824) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911055) (lf 74772696449032) (lf 16040911055) (lf 16040911055))) (node (node (lf 647215) (lf 1008900883859898412) (lf 7453277330577507614758) (lf 647215)) (node (lf 11215841098488869093392) (lf 125351036928040) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 1008918473831350348) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 6051198665889813790732) (lf 3252619) (lf 3252619))) (node (node (lf 10256524826167014998022) (lf 1026926274868150283) (lf 936859785516154954) (lf 10256524826167014998022)) (node (lf 106115691372719) (lf 8265042159511796252716) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810525) (lf 1103473177566429196) (lf 1810525) (lf 1810525)) (node (lf 3244337) (lf 8781559983183671934988) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 1035951068658057312) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 954863183674900534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789637) (lf 134702523875376) (lf 15369789637) (lf 15369789637)) (node (lf 3359067) (lf 8191264177221939052564) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 1008889888475185176) (lf 8781559990880253329434) (lf 1368199)) (node (lf 11068532857727317475340) (lf 918817893981454360) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854107422429315212) (lf 1008911876761583680) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007715) (lf 6494001586253917896712) (lf 1007715) (lf 1007715))) (node (node (lf 7600842271574581133446) (lf 918834388870463542) (lf 882796792335859750) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 1035937872303685672) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 9150593983432754987092) (lf 51132995510293) (lf 51132995510293)) (node (lf 3195149) (lf 792710503452557324) (lf 3195149) (lf 3195149))) (node (node (lf 10268868744) (lf 1026930675263766600) (lf 936857580050448454) (lf 10268868744)) (node (lf 106115624304824) (lf 954857686116761644) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832804045) (lf 134702523645972) (lf 14832804045) (lf 14832804045)) (node (lf 3506491) (lf 7010456383720266088468) (lf 3506491) (lf 3506491))) (node (node (lf 2751766533) (lf 1117019159478976519) (lf 2751766533) (lf 2751766533)) (node (lf 15503843527) (lf 900825483422728250) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 134702925807678) (lf 16040911047) (lf 16040911047)) (node (lf 3424613) (lf 90165859352598) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 909835981346619414) (lf 548899)) (node (lf 88859811120685952419553286) (lf 7379472332187444281368) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512009) (lf 981901273039798330) (lf 13490512009) (lf 13490512009)) (node (lf 61030076604459) (lf 6051162634893771505672) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155211) (lf 116553870016519) (lf 7305703376888051138596) (lf 1155211)) (node (lf 3288719403) (lf 1116976278525526040) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 8265123239698251857992) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 7674638242969750470664) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 112159514787898) (lf 882798991359115306) (lf 1543675923)) (node (lf 104465954169010) (lf 1035951066443415592) (lf 104465954169010) (lf 104465954169010)) (node (lf 53332287332377) (lf 1035951066711900256) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178785) (lf 7453223273088327909388) (lf 3178785) (lf 3178785))) (node (node (lf 172045) (lf 1117004867103031372) (lf 172045) (lf 172045)) (node (lf 15235375299) (lf 1008906378532044854) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 1103490770692259866) (lf 6510338129) (lf 6510338129)) (node (lf 3293511) (lf 8781397857995132813332) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7305658335394219212826) (lf 7158066364012550996100)) (node (lf 1333091880732508168) (lf 864774695634288664) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 981897982156300426) (lf 136347495776314) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906676941) (lf 7674512142180183867400) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 136348770959400) (lf 7674755351953225105444) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 954863182198259752) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 8265096220299510841420) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941693) (lf 7453376393276635529224) (lf 1941693) (lf 1941693))) (node (node (lf 172037) (lf 136348770959418) (lf 891809489148756016) (lf 172037)) (node (lf 11585104751532957909018) (lf 1026915279751823404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 1103489669972656136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195179) (lf 891813890684928012) (lf 3195179) (lf 3195179))) (node (node (lf 532511) (lf 1008926172627337306) (lf 532511) (lf 532511)) (node (lf 125907840311491) (lf 8486403093894271664182) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 1103489671985922086) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 7453340371076686266388) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 83571943882776) (lf 936849887898239002) (lf 11074117765)) (node (lf 1417261) (lf 7527172385566955733016) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958097) (lf 7305604282303086018568) (lf 1958097) (lf 1958097))) (node (node (lf 1302673) (lf 1035922481624170540) (lf 891813892429758502) (lf 1302673)) (node (lf 12953460911) (lf 918839882200645672) (lf 12953460911) (lf 12953460911)) (node (lf 1745107) (lf 9150611993433217990732) (lf 1745107) (lf 1745107)) (node (lf 3326211) (lf 828743704692031500) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 1035933476740448320) (lf 7453376422963449479230) (lf 1253401)) (node (lf 12953575583) (lf 9150485875051465343020) (lf 12953575583) (lf 12953575583)) (node (lf 761947) (lf 1103490769752735756) (lf 761947) (lf 761947)) (node (lf 3424565) (lf 747678904554274836) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 123154631311456) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 981884781439172662) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1103496269726875696) (lf 15369543845) (lf 15369543845)) (node (lf 3490139) (lf 738675003700232214) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40134926082057) (lf 1035911484024225803) (lf 7010510435711887654948) (lf 40134926082057)) (node (lf 97318390292621) (lf 8486457120597125791768) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 9150611986836148224064) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 7305658325498614562824) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 981884780365135883) (lf 7674755353052736733222) (lf 3288473613)) (node (lf 20669939732) (lf 1008918473160097832) (lf 20669939732) (lf 20669939732)) (node (lf 12544200348022960848916) (lf 1035944469642133588) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3211535) (lf 6125012663782550487052) (lf 3211535) (lf 3211535))) (node (node (lf 101165338624136) (lf 109960491778120) (lf 1071971067906162768) (lf 101165338624136)) (node (lf 1597507) (lf 981879283881033772) (lf 1597507) (lf 1597507)) (node (lf 1576312652513787934) (lf 1103492969312894996) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3277119) (lf 7674539170375017906196) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565667) (lf 136348770959466) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 1008911876090232890) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 134703328460868) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359079) (lf 909818389160312854) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1071967769371164694) (lf 1204357)) (node (lf 127005875364007) (lf 8412490000317058220056) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399305) (lf 1008926169741606970) (lf 14027399305) (lf 14027399305)) (node (lf 109412288167125515646877738) (lf 7305541231908302716936) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1155085) (lf 119855827861544) (lf 8781442902787499622436) (lf 1155085)) (node (lf 3154468903) (lf 900814488306286632) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 9150566955237920948296) (lf 53331750412365) (lf 53331750412365)) (node (lf 25233924184) (lf 909828288926007304) (lf 25233924184) (lf 25233924184))) (node (node (lf 10403094675) (lf 119856096297018) (lf 8191264189316566958122) (lf 10403094675)) (node (lf 106115288719513) (lf 1117019159478976552) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526963769417) (lf 1117018059967381604) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195173) (lf 6272640659568023879692) (lf 3195173) (lf 3195173))) (node (node (lf 253979) (lf 1008922874092453972) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 7379562420672666271798) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095056) (lf 1103473179177041956) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162443) (lf 7453250299084138692628) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 7010528444612839030810) (lf 2483101701)) (node (lf 58827831877675) (lf 1008889885857628184) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 8265042170506912530496) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 738665108095549448) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253969) (lf 864785690750451723) (lf 936838888352776228) (lf 253969)) (node (lf 1450033) (lf 1035927976698888232) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 9150539935839179931724) (lf 123709085556881) (lf 123709085556881)) (node (lf 1949918) (lf 909801897425715208) (lf 1949918) (lf 1949918))) (node (node (lf 117108257235077) (lf 954868679756480519) (lf 999895880608448560) (lf 117108257235077)) (node (lf 12886450348) (lf 7527136367765052981292) (lf 12886450348) (lf 12886450348)) (node (lf 122610245066955) (lf 134699301928968) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326251) (lf 7453340366678639755276) (lf 3326251) (lf 3326251))) (node (node (lf 794649) (lf 1035947767908483083) (lf 794649) (lf 794649)) (node (lf 125908377215173) (lf 8265060179407863906358) (lf 125908377215173) (lf 125908377215173)) (node (lf 1035953273856082082) (lf 134701315194918) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391829) (lf 7674728321559367811092) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 900803497418096664) (lf 7305793443383040573466) (lf 13221798021)) (node (lf 24741897609229) (lf 8486403077401597247512) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 9150539929242110165056) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941681) (lf 6493992579054663139336) (lf 1941681) (lf 1941681))) (node (node (lf 1433739) (lf 1116987274648551468) (lf 999900283486847014) (lf 1433739)) (node (lf 12953460881) (lf 1026926274868150312) (lf 12953460881) (lf 12953460881)) (node (lf 1794259) (lf 8265123246295321624660) (lf 1794259) (lf 1794259)) (node (lf 3383707) (lf 7453151215494289850380) (lf 3383707) (lf 3383707))) (node (node (lf 1677910025) (lf 918844284475113544) (lf 936853182003937342) (lf 1677910025)) (node (lf 1581121) (lf 8412634126500250615852) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 1103503963892465676) (lf 6241820749) (lf 6241820749)) (node (lf 3359031) (lf 909808493555531796) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 1035953267681312868) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1008906379203444790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391780423) (lf 134703329247300) (lf 65428391780423) (lf 65428391780423)) (node (lf 3318163) (lf 891797393312530454) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014209030) (lf 94567328481320) (lf 747687704002871332) (lf 79791760605869320014209030)) (node (lf 97318390243469) (lf 8486484142194890063896) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 8043699260418551283784) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 6494019600652427411464) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 1008906381418037302) (lf 936839987864404006) (lf 5435957257)) (node (lf 34638307680279) (lf 981901273039798312) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098999269653364884) (lf 8486511200076538052698) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326223) (lf 7010456379322219577356) (lf 3326223) (lf 3326223))) (node (node (lf 6107389979) (lf 954875280517398604) (lf 6107389979) (lf 6107389979)) (node (lf 5033746499) (lf 1008900881645305900) (lf 5033746499) (lf 5033746499)) (node (lf 15101321375) (lf 134701180551190) (lf 15101321375) (lf 15101321375)) (node (lf 3440961) (lf 6493992585651732906004) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284114751620) (lf 864774695634141208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 1116998268757737530) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504023753) (lf 134703462678598) (lf 15504023753) (lf 15504023753)) (node (lf 3359083) (lf 882798990016725014) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3539307) (lf 909823886718533654) (lf 286725)) (node (lf 30239724216359) (lf 1008889885857480728) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101460473106039095364) (lf 1026930672914726970) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1876169) (lf 1103503968455868496) (lf 1876169) (lf 1876169))) (node (node (lf 900803497552822404) (lf 3892641803) (lf 7231889378995314442276) (lf 900803497552822404)) (node (lf 6936768500368374268044) (lf 1008889886529028120) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 9150503904843137646664) (lf 14027448523) (lf 14027448523)) (node (lf 134155586912434) (lf 7674611221371986198536) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 11879456909) (lf 1116992772475125814) (lf 7453277332776530870314) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 1117009263874179112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14899888326) (lf 9150612001129799385178) (lf 14899888326) (lf 14899888326)) (node (lf 3293463) (lf 693631314334793740) (lf 3293463) (lf 3293463))) (node (node (lf 119857170497674) (lf 1026932874555457612) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624713411) (lf 1035922479409578028) (lf 13624713411) (lf 13624713411)) (node (lf 14967070927) (lf 134703730999318) (lf 14967070927) (lf 14967070927)) (node (lf 3195205) (lf 6494001592850987663380) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3473785) (lf 828752501724708890) (lf 1597575)) (node (lf 8486322024707295297670) (lf 7527091320773662916632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 1026943867054456890) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742765) (lf 6051198663690790535176) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017446539126980612) (lf 125351036780555) (lf 1071957877390688292) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 1026915279751708712) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 8486529204579442917448) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007725) (lf 7453340364479616499720) (lf 1007725) (lf 1007725))) (node (node (lf 945853788618653843) (lf 126452897726522) (lf 7453340386469849055280) (lf 945853788618653843)) (node (lf 136352328261814) (lf 8043600165833586163756) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900407449987383320) (lf 134699301388296) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260711) (lf 7453250294686092181516) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 1035944471856726100) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150469) (lf 864791191127326774) (lf 55530505150469) (lf 55530505150469)) (node (lf 1859683) (lf 1103490771363348516) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 792714904183635988) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 9328607239) (lf 765696604954247194) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 7379562404179991855128) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 7822338327135587500096) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 891787497707847688) (lf 16040911023) (lf 16040911023))) (node (node (lf 647179) (lf 981879282806915083) (lf 828759099599880230) (lf 647179)) (node (lf 35737416572945) (lf 116553870164008) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101206673) (lf 9150566957436944203852) (lf 15101206673) (lf 15101206673)) (node (lf 3187075) (lf 1071931485487562760) (lf 3187075) (lf 3187075))) (node (node (lf 116558232961156) (lf 1008911876090232839) (lf 936856486981271620) (lf 116558232961156)) (node (lf 34638576148511) (lf 7527172396562072010796) (lf 34638576148511) (lf 34638576148511)) (node (lf 999920078253801626) (lf 134699569823756) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522861) (lf 891789697939456012) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 1117012562409111563) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 8265096208204882935862) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603336999258325028) (lf 1103496269324222506) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178841) (lf 8191246162823429537812) (lf 3178841) (lf 3178841)))) (node (node (node (lf 319495) (lf 981868290710913048) (lf 7674755346455666966554) (lf 319495)) (node (lf 11068262641749675245580) (lf 8265060162915189489688) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8117504253868195217548) (lf 9150566950839874437184) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 7453223270889304653832) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 864791188308672523) (lf 7305793449980110340134) (lf 1433759)) (node (lf 417811) (lf 981894675969933352) (lf 417811) (lf 417811)) (node (lf 51132995625029) (lf 8412724220483030745172) (lf 51132995625029) (lf 51132995625029)) (node (lf 3293449) (lf 693631310174011404) (lf 3293449) (lf 3293449))) (node (node (lf 48929945329673) (lf 981894678989979720) (lf 936856480538820676) (lf 48929945329673)) (node (lf 106115691389105) (lf 8265096202707324796972) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853197) (lf 1103473178103300116) (lf 14832853197) (lf 14832853197)) (node (lf 3391803) (lf 6272586620770541846548) (lf 3391803) (lf 3391803))) (node (node (lf 6778298403) (lf 1117018061242564708) (lf 6778298403) (lf 6778298403)) (node (lf 13893181639) (lf 1035927976967716918) (lf 13893181639) (lf 13893181639)) (node (lf 13208400242012120989734) (lf 134705074077790) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3514795) (lf 101166075904022) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 12348751894) (lf 548875)) (node (lf 56628540203047) (lf 1116976278524985368) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 1008918473160097850) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030211084363) (lf 5460866824533992112136) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 221195) (lf 109960223064104) (lf 828759099465662500) (lf 221195)) (node (lf 8707709974640019669132) (lf 9150611964845915668504) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 8486457146985404858440) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 7231916385199915925512) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 109960223064122) (lf 7453340383171314171946) (lf 14027202705)) (node (lf 105015777091751) (lf 119853881704488) (lf 105015777091751) (lf 105015777091751)) (node (lf 14899888326) (lf 8486529217773582450784) (lf 14899888326) (lf 14899888326)) (node (lf 3440925) (lf 828752500785184780) (lf 3440925) (lf 3440925))) (node (node (lf 761883) (lf 112159515033676) (lf 761883) (lf 761883)) (node (lf 14161600707) (lf 900819985864540214) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 1103472078994309146) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 7453232284685629177876) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 3219847) (lf 6494001596149522546714) (lf 1335443)) (node (lf 26940786647049) (lf 8412535036313332006936) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 125351439925306) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941733) (lf 7231790284410349322248) (lf 1941733) (lf 1941733))) (node (node (lf 112711552835717) (lf 126453166161960) (lf 882795692824231972) (lf 112711552835717)) (node (lf 16040468655) (lf 100059450884136) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 9150620998433449492552) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007261) (lf 7674728314962298044424) (lf 2007261) (lf 2007261))) (node (node (lf 204821) (lf 9329000506) (lf 7674728336952530599984) (lf 204821)) (node (lf 34638576050203) (lf 9150404810258172526636) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1103475376321282056) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 7453277316283856453644) (lf 3457321) (lf 3457321))) (node (node (lf 12819095707) (lf 1117009263874179083) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 8043681236124437119030) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913024067) (lf 1103503965503078436) (lf 6913024067) (lf 6913024067)) (node (lf 3244369) (lf 909828289731313684) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 83565568262155) (lf 882806692369694746) (lf 11074084997)) (node (lf 95669055742090) (lf 8412580072309605793816) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082885) (lf 918839884214009920) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 6125012661583527231496) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590002182) (lf 1026915282100977708) (lf 792724799788285990) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 7114014760) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586627) (lf 9150593979034708475980) (lf 6107586627) (lf 6107586627)) (node (lf 3260675) (lf 6124985642184786214924) (lf 3260675) (lf 3260675))) (node (node (lf 10256632912558071889926) (lf 1026926277485690944) (lf 111063023157322) (lf 10256632912558071889926)) (node (lf 106115691372703) (lf 8412616112101741101100) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321755) (lf 1103478675124649996) (lf 6510321755) (lf 6510321755)) (node (lf 3309873) (lf 999876089399148556) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 1035951066443415563) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 9150539923744552026166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789605) (lf 1103489672657010736) (lf 15369789605) (lf 15369789605)) (node (lf 3391835) (lf 8781559987581718446100) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 1008889885857349643) (lf 6272640672762163413028) (lf 1630343)) (node (lf 11068532859376786243596) (lf 9150503878454858579992) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854109071898083468) (lf 9150593972437638709312) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007699) (lf 828753600028393480) (lf 1007699) (lf 1007699))) (node (node (lf 1187857) (lf 954863185621057590) (lf 7453376409769309945894) (lf 1187857)) (node (lf 100067571941522) (lf 109958276907048) (lf 100067571941522) (lf 100067571941522)) (node (lf 12544200349672429731908) (lf 8486529211176512684116) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3244301) (lf 891789696731103244) (lf 3244301) (lf 3244301))) (node (node (lf 12349284500) (lf 1026930675532202056) (lf 999907975236354118) (lf 12349284500)) (node (lf 106115624304816) (lf 9150539918246993887276) (lf 106115624304816) (lf 106115624304816)) (node (lf 1008927827197329612) (lf 1103486372243030036) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3522875) (lf 7231817312605183361044) (lf 3522875) (lf 3522875))) (node (node (lf 6778331173) (lf 1117019160485757030) (lf 6778331173) (lf 6778331173)) (node (lf 8486430125394151096454) (lf 918839882200645690) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 1103490773510832196) (lf 16040911015) (lf 16040911015)) (node (lf 3457381) (lf 792724797103849494) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 108857557303318) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 7527046284777389129752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399365) (lf 1008922871206674490) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133265261609034) (lf 6272523563778688778248) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1269899) (lf 116557292929064) (lf 7453277329477995986980) (lf 1269899)) (node (lf 3288719399) (lf 819749693805658152) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 8412697192288196706376) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161176) (lf 792708307113869320) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570207763) (lf 116557292929082) (lf 891806190613872682) (lf 5570207763)) (node (lf 101167352135846) (lf 123152416636968) (lf 101167352135846) (lf 101167352135846)) (node (lf 66526426865737) (lf 9150621011627589025888) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244321) (lf 7674584201973245181964) (lf 3244321) (lf 3244321))) (node (node (lf 761877) (lf 981901276059746388) (lf 761877) (lf 761877)) (node (lf 8338874188302428700867) (lf 1026920777309962294) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288977) (lf 1103492969715548186) (lf 6510288977) (lf 6510288977)) (node (lf 3342663) (lf 6494019607249497178132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 3441021) (lf 7453232287984164061210) (lf 1089541)) (node (lf 1333091880732491784) (lf 918817891968040984) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 981896882577490058) (lf 7527172407557188288576) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676909) (lf 666607517547266056) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401546) (lf 819749699509993516) (lf 909817290588504100) (lf 918828891648401546)) (node (lf 12819226791) (lf 981884780365135912) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 8412670172889455689804) (lf 14027432137) (lf 14027432137)) (node (lf 1810621) (lf 7674737322161552801800) (lf 1810621) (lf 1810621))) (node (node (lf 5704425477) (lf 900825483422728199) (lf 7674755358550294872112) (lf 5704425477)) (node (lf 11585104751532957843482) (lf 94565114003500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 1103490769484300296) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244331) (lf 909828289194442764) (lf 3244331) (lf 3244331))) (node (node (lf 794655) (lf 1026940570868416602) (lf 794655) (lf 794655)) (node (lf 125908377182403) (lf 900819988146356278) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 1103490771497566246) (lf 15369789603) (lf 15369789603)) (node (lf 3277139) (lf 855765298966937620) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221601413) (lf 83572212318232) (lf 101165405241370) (lf 13221601413)) (node (lf 26941055131685) (lf 7822320290746845429784) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849485) (lf 8412670166292385923136) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958065) (lf 7453178234893030866952) (lf 1958065) (lf 1958065))) (node (node (lf 1433745) (lf 94567060553772) (lf 909828290939273254) (lf 1433745)) (node (lf 106114751766673) (lf 954868679756480552) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 1035940071595622476) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 7010429357724455305228) (lf 3350935) (lf 3350935))) (node (node (lf 1677910037) (lf 1116998269764829248) (lf 891817185730150462) (lf 1677910037)) (node (lf 12819292335) (lf 7822338316140471222316) (lf 12819292335) (lf 12819292335)) (node (lf 6510321749) (lf 1103492968776024076) (lf 6510321749) (lf 6510321749)) (node (lf 3473717) (lf 765693303332192276) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 1117015861950873696) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 9150566945342316298294) (lf 56629748359235) (lf 56629748359235)) (node (lf 9003074083391570215076) (lf 134701986283568) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539291) (lf 765696601867108374) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79790579942186610048679940) (lf 1116976279532273688) (lf 7231871364596804927524) (lf 79790579942186610048679940)) (node (lf 95119232770189) (lf 954846691000483864) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 9150620994035402981440) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 7453232278088559411208) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 981884783653765174) (lf 909818390100131878) (lf 5435957261)) (node (lf 169328146415636) (lf 1026932871938015272) (lf 169328146415636) (lf 169328146415636)) (node (lf 12544200349672429617172) (lf 9150621005030519259220) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3244303) (lf 6272586616372495335436) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 1117002667811340360) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 9150566939844758159404) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 1103496267847827476) (lf 15101321435) (lf 15101321435)) (node (lf 3309887) (lf 693635712381304852) (lf 3309887) (lf 3309887))) (node (node (lf 125905692565637) (lf 774702701744554008) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1026926274868150330) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071983720075411622) (lf 1103512763743715396) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408231) (lf 936839987327189014) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 114355115524118) (lf 1335429)) (node (lf 819750800901554310) (lf 8486276976612030644248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936859236700815496) (lf 1026940568519524410) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 109412288176132714901618730) (lf 7453115184498247565320) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 5167521805) (lf 119856096297000) (lf 882806693040783396) (lf 5167521805)) (node (lf 4228243499) (lf 918828887084204072) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 8412724213885960978504) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712106168) (lf 936849886690279432) (lf 16712106168) (lf 16712106168))) (node (node (lf 12013707411) (lf 123154362794042) (lf 8781559999676346351658) (lf 12013707411)) (node (lf 136902151184567) (lf 136347495776296) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287234073) (lf 1117019159479009382) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227941) (lf 828753600296828940) (lf 3227941) (lf 3227941))) (node (node (lf 253975) (lf 1026937272333533268) (lf 253975) (lf 253975)) (node (lf 55530505183301) (lf 7527136373262611120182) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101313244) (lf 1103475378200330276) (lf 15101313244) (lf 15101313244)) (node (lf 3195211) (lf 765693306419363860) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 7231889373497756303386) (lf 4630585349)) (node (lf 58827831894059) (lf 1026904284635545624) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 8412616123096857378880) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 747672307484508168) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385041) (lf 918828887084204043) (lf 999889283538681892) (lf 385041)) (node (lf 26941189365801) (lf 100062672109608) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432081) (lf 8265123241897275113548) (lf 14027432081) (lf 14027432081)) (node (lf 1949886) (lf 8191264170624869285896) (lf 1949886) (lf 1949886))) (node (node (lf 83572884127876) (lf 954868679756480523) (lf 909831590682116158) (lf 83572884127876)) (node (lf 1564735) (lf 7822284272944942678060) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 1103503963624030216) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375405) (lf 7305793435686459179020) (lf 3375405) (lf 3375405))) (node (node (lf 794641) (lf 1035947770391609434) (lf 794641) (lf 794641)) (node (lf 117111478853765) (lf 8412634131997808754742) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 91267720216614) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 882786896731209748) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7231862348606289805445) (lf 918817895927611416) (lf 7453367395972985421850) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 900803495471939608) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301325) (lf 8265123235300205346880) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906513073) (lf 828752500516749320) (lf 15906513073) (lf 15906513073))) (node (node (lf 1695883) (lf 1116987273641295883) (lf 1071957877524906022) (lf 1695883)) (node (lf 864788446912544912) (lf 105560230330408) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728707) (lf 8412697198885266473044) (lf 1728707) (lf 1728707)) (node (lf 3178761) (lf 7674512144379207122956) (lf 3178761) (lf 3178761))) (node (node (lf 5972893719) (lf 954873077803057159) (lf 7674737355146901635140) (lf 5972893719)) (node (lf 4362592305) (lf 8486421102795223040044) (lf 4362592305) (lf 4362592305)) (node (lf 761941) (lf 1103512759985618956) (lf 761941) (lf 761941)) (node (lf 3408183) (lf 81369766215700) (lf 3408183) (lf 3408183))) (node (node (lf 15235113123) (lf 1035953265466703883) (lf 15235113123) (lf 15235113123)) (node (lf 12027736542807803314182) (lf 9150593966940080570422) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029808136231) (lf 134703463465030) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 909811792090447894) (lf 3342687) (lf 3342687)))) (node (node (node (lf 110511187435657) (lf 100064618266664) (lf 8781397866791225835556) (lf 110511187435657)) (node (lf 103915728511117) (lf 981868288764755992) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 8265060189303468556360) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 828755799051681800) (lf 2007219) (lf 2007219))) (node (node (lf 401425) (lf 1026920779659116598) (lf 999890383050309670) (lf 401425)) (node (lf 30239992635415) (lf 1008922871206674472) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 1008926170412744794) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162391) (lf 7231817308207136849932) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 981896878281670732) (lf 50031738740763) (lf 50031738740763)) (node (lf 5570617411) (lf 9150593961442522431532) (lf 5570617411) (lf 5570617411)) (node (lf 15101321423) (lf 134701985955862) (lf 15101321423) (lf 15101321423)) (node (lf 3522881) (lf 7453223277486374420500) (lf 3522881) (lf 3522881))) (node (node (lf 125355399856260) (lf 900803493189976088) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852101) (lf 918844280247222330) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040039) (lf 1103512763877933126) (lf 2040039) (lf 2040039)) (node (lf 3391851) (lf 909820588183601174) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p37881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bee06786fb25d31f744078642a5cf4a1439b52e388e6018c1be92e2a5cb018c971c3fb07b94b7e96f80cea5c3018c1fd83e0a443488406752df8dee4a1403d46fd8dfa033a96ec737103a1c0c96dc06302ba0532215c61508554afe2ca92be8d9b4a143d7430380c61b3217ec30305fa463a96cc6f3019d4b5e2fc81faa43709541664817a436084a394c835102e19e2378c6f10e514b56031822b007a01da969c2d906dd4b461978348a59f4a143a6524380c601e492186dea59b057407c822d052e489a965c35f05a1499e2ca84aaa44f018c92d87dd0e5208440088007244d496e03186e70e0e499a10ad25b04294b26031815d02a11dd640687748e2b033c38a81c4a58f095416f52c586ee11d491bc017019e48dc36452c38fba1cea91dc09924751e2640e8788a583074414647978ef21e5a927d24f019d1bd637a80cea343033c8d084a4a57f033c25591a1a3421bca955c09925554af608382dea5770b641465249839e492295cd2850ddd4ade08c814a84870cbc121520f80da483a95ac091048549de41a92768ecf20d43b34753904220d43a992988de31f7437852b38b2e12aa958c10704fa0b7a957c255059d4ab604a810704fa48b2955c1d70562094a954c12f027229da953c699254b1aac410883510654a8e3ab872f90261cba949c09725254a8693e82f4a41f0aac907529f848a48be91787368f9f20d43e74823904a208a94ec6fb019d4a6e26085a48f7b20d43de529985ca0bd293ac1cd24ea486294bc4bb0cc54a5617282f2a52704740c346dd85ca1b72948c48d01d94a3e08286d6a5030b94940528d848a033c91b87348e6720b4399528b80d6043420e8088a5130d741685287903a1c9238bc717250b2074371527980ce08b493c528380ca053292bc06524ad4a0617991f706691d9641f8764a4ff0bcc93ed2010d3149ee39a9263059949e601d8076a4ef1d4c17946ed905e1bb290bd2170599463e33c86ab231e2052935c09100ce07349359275848a1c8c939c82f0e69496e92d8724a4a7019c935524f8de620b4375472181ea098c16646d7812a493a369c797019e1b5c37e46c78e421ca436386d30dbe1e5492952718dee033a366c0cf0de61bdc36386cd0dbe1e44929d25300f549be40e8790a4db1ca43ee8794a4d70734109526982324962933c077000a052a932c04f2351498e417874aa4c3026c24380eca4bb49740675259a4b2033a92fc81d0e054976381925b903a1bda92cc6f9238a052a92bc0cf0dee4956366870302a51d3e369874ea4a700241ee5213812a484a928c82d0dfd493e02580b0a4670194919408182aa0202926c065007a03e40ae924b80ee485606792150dbd492615b806d061e087a923c40b0799488e9118720a48b06940a552438d8e1bfc0a65241905a1c8291fc06b010148f604c82b324770744129478d905a1e3291cc0cf0dee1b343c883daa46f20bc37a5221a4421bea38ad2150e2948d606a82dea4670464918c0cf0dee48be3668703029948b602a80b0a45705ac04052298e0a20343935227829601dc912c6ff244720b436f42038132080a8dac09b23694886108921f8da61ca290ec04b01011ffe41a87fea4371ca406786d30df5080e159824e83f707ec00f8202830b025c0c25219839a084290bc0cf0e92485641686f2a427014c058521180da0adc907c1cf043d021e0358086a41b008401981f8a33701448cd483190621aaa0c4c0970311482e1ea850aa41315448f852078c8a1afa902c31d05d60c523b1c68d077215b427d46db8db61d8a36ec3350eca1b7440f8698a3ef47dc3b2520383b2076c3435201904247fe41a87528db3208c36c877d06c147f609482f48d3f1a2418f869ea3f7075401a475d907e1d728fcc6910d3147de41f8750a36f0bd43aac6ab236e1d528fac12923e70b8c17a51f1899a13c28f7c6310d7147b6171820b0609206640c8678a3d712fc33147bf904a1efa8f4c05903f9479e3ea87e70ed91f3641f87cca3cb14cc33c87d1104a20628f1d1db0d0d478638791df904a1d528eec2dd05aa03b2328c6510d71476e01780310b79092e159824aa3b30ac412651d78ada18d41e08464a3ab166441188250fc53d0e7a182632261474e035810b0101474608f813e96630cec598519f871a467a8e7c09b091e0e3421c51cd827e00bc0ff51cb859a1c844168748a3930cec35c400180120014000847507f20f6c0a691c78f2647164068704a38701bc24791c187de46fe2f48686a37b037c0728034a377172c8dcc6ab0fda46de412883683ab074c0ea8686a36b124421c51b3893203b28d8c56b08d546be3408508a35b11cc25447d9905a1f628d5c56b08dd46a6035841d0109469e344869ea34b01ac0858084a34701ac20d8084a34320b43d5519f8136123c218459b8b361ae28cbc09b070e465a8cec48900de102c1c283eea33701ac086841901094666035848908260fba8cbc44f090e10c28cac6ab06c220cc41a877aa327154c35184250c4a464629886ab0f9a463e41f8830a31b0ad4127518b8d461894212861aa3131a642e2918790421fae41a87eaa30b1aac3a188131071460e2b586b8a3031a8c2a984250a6d45fe2a78532830704940c1517d8a3a1a7234dc6910d3545ee26c84db006945e633582f2a2ef1a9417483410665089e0eb82b1044d) (ReplayFast.packedGroup 6 0x1e043ad47478f021d1a398c7810e611c4e3c087128fcb1f9c3f247d58fce1f523e1c7e70f851ea63f387a88f371f9c3cd47118fce1c423fec81310051fee40987fa8f4f204c3d3479990261e623f7c8130fdd1e0e41f87828feb20fc3fe4779907e1fd2269c77909a520363bc88108fbf1de43ef47cb8ef21f2a3dac7790f691e2e3bc878a8fbb1f7440746d5901a1b523edc80d0fb51f2640687c88e33203438c46c9905e1b223c3c82f0f0d1c76417871c8d5720f4355481b90761aaa40ac8330d551ee641c86aa8f6f20dc3554679903619e23c1c8150cf1134e3dc84d28dab1edc26943838f060e0a00bc6d5002d1b4636880168d9f1b3c00b46cb8d96005a364c6c9002d1b16362801686930cbc0d3829f06914cd61598252a5fb019c97e5245823201949225333820a012c91f51d981324762125c0990495474602c91d08863026c21840b9812a02e205ac0950169087e036821e8867026c2194437813610da111c06d044508860368220844b01b411242538132094a126c0990499093e04c824e84a3026412844fd8d1a13f21f7c06f07dd020e0358082811301ac04440b3812a02ca058c095016102de04a80b68baf1a2c2eb45038d1a140a27fc68d09fd13ee34684fa8a031a34280408580d602120c1c0970305060604b8180830f025c0c351a5809e4692932c10d24c9089e03682268dff01ac23880ed057643ec23c84830dfd4b7696e904ca663063470f52ef8b2e1014977532d82d2446a371c6e3103a1d34168531784da4c4e3ab874390261d0a981c35f05320b4293cc0fb24f14bfe19d8288a5bb063479752d18c720a22965c10d082a419c23a9060a4c7063479b522f831a062c76e473585321cd27d7c18b1f5d1cd607f835f0591053693187348103053491790e3224e416c887901101024a7e0c68f3c8103416c08c81a5011e4adc025810500d6020494f52b7820a4c4a94fc1cd052e019c94f525584520b32917d22f209a43348839007011e069c197811900ce0a8c0e68301267948be36b922f24aa4abe8219275831a3c9a92ad2551fbe496e0c68ef0a4ab0734048829924aa3c0c07a825906be091439a882f0e960b3a92ac301035207340488299065e092439a882f0ee20d7c968522fa06e1d260c68f228e07120437fd0f5082643ba36bc06b020a012c392870320863ffc0408105053248b437f882d0e9203fc1af92af0dad1c0e91787031fbd48ae025810500d60202381c301035207340258105053248ac40e870320a548ae04881050e6e4c4c122470380ce01ac381932924563dca917c1cd01220a6419782490e6e2074381804b020a01ac040804b020a01ac916900d031648ac7ae522d834e019c18092b68e4b1c9481b521982321cee032922e8e4b012c082806b01023fd408c8065034e43141978105053248bc39d414da4aa1c94871912720b6443c75390110232069407d81cd011e08b414b814ca2b704640d286df105a1bfc96d414da66a057407d822d00ce025412a825721520154058810922b205348ad86ff080a20b498146f3a62e11dc2ca86f3105a1eac2544725a4aa1c9486690c51cee40dc7fa832f034e04640c58f8f25ba014c04882990492091c0e381cb04aa07e483d473b81220254124824703960954916907a8e0b4cc40d380fb00c60cbc0488299256e1bfc3828703105a203440e86df0e761ce43b9824705864b4239dc0630122496c3ee873b25fe0922392c2a30e4a0c047ef90071c923ffc047822d01f60cbc0e682490e6a20bc3a592ca8e4b1c9472b904d1fbe06a496647258546019c04781a724ea0cbc0e682490e6e1cd440e882f0e061c943b8921925a24cb41ae9333200e4adc0aa8324a667069c033933aa4eb069c1519333220d495699b925524ea43348628e77206e3fd4791829901220cbc0d3811904b2091c39b881d0e06018c0a6933182c243da93ac30126623f7a92ad33724ea4cdc04781a7267243348628e771fea3c8c14c832f00c6046412c9255048d4ce60d3808f00ce0a8c99c9107200e0cbc0e68119267b092492ad2550e6d4ce61518067034e023c99c832f039a092439b881d0e061c9490c933b845a392408c8152a6730a8c0d393339ffe3a141169332a66f438c893905b221e3a9c79e8297011e073411680fb04b24cd693d8244a4eb40dc72b904d1e06410c03382a3045a023412c9274a66703ec913816122354cc604782a30602401c7248fff1de208b407d832f039a096493d82488eef1f743bb532f8d6e0daa996d121045a3a723d1c7790f454cae02791d2a65304540ab814aa64f00c41e853258c160c9a991c1cf05724c8603685ef04411be61f4850a819f033c37c880d0fb615ca8c6c09923194c7e035804f01094c762458662a637012c98cc60101094c5e0818477019d4c5637c80cea627095436b53118202495a987c025003e4c3620a8084a617043c24480eca613043c927c48b01d91e4692780a68def033c37b881d0f224b82983c78d0dbd4c1603180930da64b8a981c6df00f94c0639487f688570df421552ff800e01da10ac215019d4bf614e9218a5f71e3c3cfc82f0f3d4be604c82a901d910d604d8434a5ef018c06786f3105a1b7c03d8007102d4bd616d80ec8873026c21c52f380da0aac07652f188021292977c07d0e2f1c5c0e252ed8602489a975c039014d)) (q (ReplayFast.packedGroup 6 0x4d9c75f928900a601547bf5373880a01f2874d367039a019c14a8091268202540409373045208b47338e571d7601540ce810321d14dce9a093731cae3f7c0ae8a0ca69b073414a816324f24b6436f902b0e6601549a65373a6ce3afc9ac805300aa3dfc9b8c16302ba3d729b7c07b00120f6a7bfd2d903163dfa9a0d34126db012c08291a8a6cf1bfc81b5341a6824134999816b03163e929a0d34120864ccc0b5936183163e729a0c04b020a024414a9341206e419c03381cd020602147ef819f256e091493986f508ea10548305341852a0244025810500d6025404086ff00ce073407f933302d64d347e6c19d24e63f3437a5289a68a3b0607f93369d7f1bfc040934101ae035408281091d7603fc0ce81cd00ce0a540488ebf253a487c3a7821105f64a241ad4ebf88ee11e475f86bb1d814d0637f9361033a4d9c9a081551c920464029934526d7073414a8702a6af02549b553418dfe4d849b380ff1a724d049ab8e66a6d70244874ceb5253a4b0c9a64eb588e211dc23a84791d7e3ad476081b300de43a29b3c05326cb05ac91f5361a6ca4d849b3935ea6d311e494e87dd0c814d9e0aa81cd052a012c9a6819d0e6e497c0c5828b1eb93f360c584711f9211dc23c8fcd1f9e06cc8745365820a4d7a9b1c74f25124d6a9b0d33326bf062c719535d804a07e29adc1cd2482084417d835a86630cc48c7535981f6073493dc2950162095493d535780aa4b6c0598149050a0a0c9aac56d0d714d4e0ea8200a6a34a1403d534f870a0fba9a6d34504894b6607d829504ae4b629a5c7830ea14d261ad82bb0d794d1e1bb83dca68b09540585343834a0a2e08c9282850f0a2c35a8286a683073499fc29504ae49ea99ec385081a0f3a99dc7ab09494ce68e29282a66f0734975c29524f543be8dc85c8a1d30aec07646ff810243a437f8e7721de1d2437f8e77045e41ec07f829500aa4bac12a818b1f1e4ca640881fb005e02c40a380b90212475a98dc5d5079d4bae975907aa6331f34298530b86ba0c9a975cff5023243dc97586df2616001c122873724be20b2986c40d23814c2e9858079080a43d2985c0551b72042405880b3050a0a0c22f86b8a3a320f48e8813f0b9e4c160908686a1f30d741ad50e9a1f239dc8748748a1df05747fa50e981fe0a540c58f8f00a63fd40ae90f721de095412b907b22b601dc01f90e925e317540fd50ef82ba4b6483d92eb0dbe01dc03e803f07e210141fe90e921ea43bc977c5d508ba0e141e652eb82324b9e928882c8cf30c1436d8678a5cb0e141e752db80a6052409f80b1017200bc08491d704014b660e5803d048a4b9c03b50f981021bfe3a48095020a4ccc0aa80ff033a0a540488ff500ca046487c907b263e1bfc91850f9852a095c0e587038e76091237fc6ff036643e423b8702a4f749ec122438b87160e2434352cd80ee4abe9129244a50311e4253526d8af61af2935c07724cf1b7c8acd25125051dc6182871f8eba1d4236bc71f0e6d020636b808125b91c96026923e81031b5c04092ae848f206c3f285988103091c14b86d7039a1dc4939874b0102416c781835f01e609641674081848e020417d81cd052e1b5c3b887390eea06343928f3c8ee309143b882591e05449e39391c502a51dc61248245065e096479e46d7848e020417d86d70ee2449c82691071d260a7c19781cd04921cdc92f900722ab057492247718dae091c04082fb0ee23a144128ffe8ee3091c36b808105f61dc4753882520211dc60e6829705f645541168e5706be0cbc1a4824924e61dc28aac1cd052e0bec97e872324e609241978e57104a3f7a871d25f02a51b5e36b904d03163e94999816b22411b5e123829700960414033808105f61b5c808910f20b6069408c809101fe438c1149333010a42a40aa9265082a052c8ac9155238a11d498a50e3a5fa1c9c8e2922b24891c1693683dc848f020417d903721c64314866832f053e1c147918259048e1ce43ba872586be0d22382d03721c64314866808105f61c9473b87051fe91c96871872521991bce08186f2a49b018c9774791811a1e4240bc067102d085603382148dbb1a4436e51c180de470290ec47b26091b1e03486c6a39b067c92651c3871a470a121c091048545fe07e92f0907f11dc933442b812610aa41ec059239920ee0cf9328907301ac98d483780d64c6241ac06f261920ce085921c905f01bc985482d833e4b6a412c19f2599207623a92e4903302349754815853a49aa409c6a52501204602c81f880f7018c03d407780c601da03cc06300f101f6031807c8c3f1a8430f461b8d42186a30ec6a10c39186635086188c2f1a8430b45358d4614d2298c6a30a6108460338210814f02340534245812209121efc06907bd0f7603483dc8853024c21443db80d20f6a1f1c06907c50f8603483e0842f019c10b421380ce084a0a9c06502a5053e032814e82a301940a8414b80ca052a213c093084d0926048824886671a9419945378d4614da299c6a30a65203e351917e86731a9419c43378d4a0cda19ac6a50669091e04882469013209440c47f9904a1fe23b0c8250ec11fb641287ec900720d440a4383906a0e0a3d2c8350f491c3641a870c8d972074365471f903a1c7a3f3c82d25b11b1641686c48f3b20b44044781905a1e723bfc7810efd1dbe3c0876e8eb7) (q (ReplayFast.packedGroup 6 0x38cc14e81cd2152404419782490e6e4a1496a80771fd600e477850a9a26e0a749138301253e0a7489b92270602046485b8f3da55a42a2778d2ad1de138ce04080011e7a38cc72b8fdf033e042c03582ad053a0734048806724ce0b7c12a824524e61bd423892b720d606cc944928ca56f121423b906d0cb2419a946cf7301da02540ca8f02a513414c93dc10b23a1499e1b390529c6738cc0858fcd820e4cc2719cfcd1c663922926d27308f21bd2719d331012a069469c829d039a024403390f503160954140827f1c66091402992730dea3ad4921cebb1b321ae28b2d1650de93f360c68fcd1e6e48bc8e8c04d26c93f367e6819d053a073487a8255048a1cdc92f828b20193f3602582ad053a0734033836722b60b7c0428255048a012c04a806b012202cc25b8fcca2cb0b7c939825504893cf60008f3d0216041c9988e569e7b02040008f3d20b6395c7ef91651e06474490cc1951ee5474618091651e0606848e8902b265605ac82951d1853a073412e824523671cdc92f8150a2cb0a740e6928f04aa091439b925f1fbe019c180883b1ee6456c8294f3d831a3cf280ac54f0f6d1cee39d92b704893cf60008081053a0734899829d039a3cf40ce829d039a0244033928f04aa091493986f5202a062c7da913f22b701ac8ad5015839a0a749478255048a1cdc92f804b0166405425b8084a02b48b4025901908ea20d480a515b82d620ca89bc1a7034a4042899cea7065e092439b925f245a392279ecf3d065e0924778912d8e6e43ee92f922ca1eb4a3c058805326bd197e32f86b89cef0a84938474981d61322040d0370e92000408380811cee018c81b808f218a4ab483d81cb033a03e40c58f8f00a602c412a86570cc243ec87a82a108f24a32874c4790fcd43360d9835a810340dc3a48001206e020486b50b9855a06cc9844f4b8366065a36bc1cb048a1b5c0f94f4589aa1d8a7a0c59709493b061bb83da810301ac419816b03163e3a000c0010102448212dc5d907dd020600080812215065e15d91b281030004829818d0002414c0008f3704b6000404081971d3a3b040b4914e9d834034116819d01fe0a5c76080d701aa04248a6924d229d3b068a7822d02323ebc029819d01fe4dac12a80b522b601dc03e803f080a451422e914c832f48ac000900d04b64adc0ce8297039a48641224001832e000496e46ff8b9e1a1a000c19704b6019c14b80ff0002410c7818091039a0964122873724e64a147ef819f0dea1bfc72b822d0072057403b46ff9e0606547b9804d02d648fc96580868003000437f9274902b0b9419946ff831a08b407f8ef10232057496c8f150dfe00fc7a085d503f6095476046ff82ba42e403b4001a4ea00040c68ef1031a057c7a540018dfe000492d4703821a46a2000c067052e07341148815000a0674998800104b21c0a000c037033a3c549328f49245e05ac04384151e9600047a24f9d8ada13f240ac0ff031a387c78a8ef124ca3d24027819d011e046440a808702d648ba40ac41b082a3d049628f448dff063470f922f02d628321ecc6df24a24d0a12dd0370dfe43120cbd341032e433482691071d26019c0e690e904b644dc1ec822b212e3e7440a90069f3b015401f912d08ba175420b83cd006607fa40ac11921d203e40ce9243011e067408c90e91f3a425c89c840307fa44b4899805525dd0f6687480f9033a023c1ec9007023249aa1ecc109053a07340338037007e44b422e80b504aa091440a873724e6176494286f5233a01f41ec9132a1d30574803425b81f20674803829d039a0464874822b212e096c921803f225a17540fd82550e05447e0ea81fea1d304648ac86df04b601f27cec411082e44cc896837725063dfe8e286ce9d7f1224264465b8cb61ae212dc4052271065e9a08081032e43146e290431d0a019c14b822d01f6096c7ce80531ffe069408c8f7f223204246cc90e91d7e4222874c15d216f499c96a4f7f9ffe410c0d2808f1efe11e423b911f0d7644727bfc15d0fce1b7c03e84052235096e0c59042832f4d049b381970212096c114822d1cce01546cc80551a723afe0588285850a0a0c35c4d998212117c059425b832e04249b3934104b6395c9a68f7300a64a22379c7651061096e0cb93671d7e1bcc029825a8de74dc47bf805504b704249ac4197a6ce07349a08197045208b47338d391cae01540ce818b1c66392408c825b02aa474212dce4900aa0a5439d825b0489065e87480ef26ce07349a080810de6366472b81971ee6014c7ef815d25b24bac815825b84aa4ca20cbc1cd052a0cfc0b192790dbe49043998211048a092412d82e9066a1d940cb88308de743a407780d501ae4d9c14a80811d7e1bcc0aa92d91d82095496d927b00ee01f401f840522ca4bc485b52db9d82095496c90b5203207ec2ea9163007e456c03b524da49a10141ae807d26b61b7a85cd2e70dbd1bce07781cd26c61bcc0ae933f1fd64cdc12a92da8de74d8c96c8ec126ea0954029819d01de019c14a8091017210ec37992db21721aec9b490baa6eb3b0412a92d925b642d29b7c03307994d8e9b88a0ca6af1f9c37e86df0f2e4dba93dc6df26c61b9a874d367039a019c14a9341010243a4114822d1cce395c75d8055033a040c9ab50e9a6ce07349a080ff21d2395c9a68f7300a649ea874d0e902aa) (ReplayFast.packedGroup 6 0x175a833c11d030127c63b491df253127a633b82f4939f0eac3c387ac937b208434b47e38fc21f8c3de882309e219a434b49898b6e16d401a492989ae150a385c4dd0a891b764f486dd139e26244de85790e161f5c3b7808f012224a485d86c293131b744e7857b1311277e16992f493131c2c3e987fd0dba273c4ef856b13121af4048863b231627a24efc6dd0b3e273a494c70b0fa61ff43eb876f011e024c048863b0c3e19d419c89288e17023c049870b0996277c4de85550a6d277e26e870a934b154483348078c9603b2385c6dd139e15ec385859d0dba273c2bd86bd0c92192c360870b1092022c26384bb01da26240d785610a8a201c4de49538e861daa481c1390331234e3a3826c90eb1ff43dc48078dba273c385808f0126419c29a8537134a15c426585070b3a467427d470b811e024c2a685630ad242da36ed10b100e1c2c3b687d5011e06f443a81c112a61adc35389df067e0d4449489032266234c16c837306461b744f850b7937a419c4d2470b8e1644fa4efc80722161aa404780930d8215c429a89e9137a189485b470b900e1adc88586a9011e024c87486c10ae2277c38587cd0a6a26f42b389890c5a4b4c46949df8d6e1aa4047808d03320dbc09c89a50ada262431682d911a5201e885880713be188c4f44807900e1a2c89988d3239244fe0e08952a26f1d943855133a216189c4f4510b8ab6442a895c6ab0cca1a5a885c08f012224a487dc6a510620b943b28338a1eb160c36050e9811e024485dc33f066e24a285bc567131141ae1728338900f1884403906b0fea27a43508830915b024c0489068900f1884049808d012215644c486390c6a234c4f489df0b561874403874704da07ac45650b5a54a1a5a836c76910461a5a835c093012218bc4ef89e920d316ac30e5067899a14da82fc01d03f1416e35a86b708c940762b38548a0374c042f1501980ae02ca806c43508720e1c8d54fcd80b207fa7dac3dd260e01ea7b9c68b03fd3d3601f83f707ba3aee98380789d6b3a9c89a840322553a9e1fb83fd2261387e07c8e1e9caf012c0594e3380460622419c63908d914fe29f81828e73042c392c0512345194e0d48301029506e626e85630aee150a05fc0f70086111c05340818302061409285428003000405f808103724cb474241b9a0860554035883324e9020604081b9017d092632986b8810302fc040816902ba406a0d3c5bd0d0d020604080bf0002069c72b866104910eb613f86b884933a7475d82491d4e3f340ce933106ce0ab414e81cd00ce024404a8eb522c9092672481cd053a0cbc12487390eea0c040dd8348834f000405f83ad02aa069a1d6c3ad1ee6055c7ef43ada45648ba1a3c391071e1a1a0d3c10b0e4902fe00081a7017e0d1c74280fd0cc244621a3c0bf075a000205fc1a701f202fa145c48907dd02fe0d380bf1cae0a2c0809067009603bc8d4428b81e63c0a05fc1a7010200041a3828b017e38cc70fc0f31c3d38ce93d8e328e77135427d40bf851602fc08086611d7502fe05f80bd22b6073480681190e750a2e145922e9c6703cc79b428b85164d7a39bc8090fa214c2145c28b02de4cca145c2ad039a02f405f80ef06ce0b7c12a82450e6e497c0808661051640621a3c347000206347198e1f24f63cda719c0010102069c1a38e33017e06347a64e3381de43d413f828100a649ec69c810124850d1e04081a7017e07341a3832f04921cdc92f922d1c653d360e68f4d039a44ca7a6cf37251e09541228737227e43ec8064e3383163d721a3c18b1f69069e0408001068e38cc0d38f4d22153ebe32486bc9e9b410c93a8fff023206941b382ad256242dc84441a7868e410c0408e330002069c1159089255a49d20d3d10f0546410c0d392ed1ffd3bc60e492d524460842719c34700023a141d6d10b208649ec9b043478102019c0008091053a38cc1a383ad1de23c0c01c866120ce417c03c86df0cae3f7c836819f21d13bc61d682ad1de208ac815905306ce4ac2778c3ad20a60ab414e8367256240ac96a8ef10dbe066c9ad4ef1855a0a74048806725aa1b7c3f3935b256e06cc83543ad833a0a740e68067075a3bc49314f49881a0fba778cf4901aa3bc41b382ad01224a7493887dd24be0d6c17d92450c82195c80e4f4986ce0ab404882df04aa091493986f51de3063433086571e9211e47a643ad853a0eb436f81cd0e66091412a8ef11f5e041c9094ef1875a1b7c14e81cd0e66091412a8107055a0d9c16f43ad855a4b541d68367255a428a1d6c107053a0734048806725620b7c12a86610cae091485a924d21750d1e778905b034238cc778800101020d1c1d6905aa0bf419c2029068875b499c115902b1e0600e414e81cd226e01e436f86e10e661e1c1228255032a02947b98059102207ec01785bf0baa051c82f84e5075944de933822b20560a740e68fdf060246cc122825503f6175482f840320d142a690c8f02868f416c9449137068e1b7c96a90a8868f0a740e692410e664bf41a38248a513416c89b9267853a4bb47ef525b86d21ae289bc22b21534ab481550118af61b027f5c40500f23cf637487b509553bc671980811de208ac0008f3d253e00040408e331de208ac79e829d039a0cbc124873724be48b492d4f3d9e7a0a740e6832f04921cdc92f922d255a3faa778c0010102)))) (q (q (ReplayFast.packedGroup 6 0xda435a90851386398612a801b005607e41b4836301ba087c068939b23a2431447b8e61113d421612a801b005607e4986817d204a41bc84248a983d207c4454539d847a1bca842c1e9112541be04d8095097611aa441c255003600ac4dc8883210a14a47b3823d0c5e18c40fe89e320de263a842c9b91106270e7b3823d1385420604d80972101270e04d8097138642062bc85469ecf3d9c0c68f67012a02640c58ed09cb7025404c818d1e1526e604d801b013200ac04b86b90cfa4e447b985491372270c44f81e9047a367a4dcc095012e05f46a481951ac5220e9cd90c501a2474401582551022037410f8095012e26e444188f702fa18c447680a521023bca4dcd39b218a03448e8802b04aa204431889b9210a396a986c0950132025c0be80a5204a3be412b8ef69cb7026c04c80971cb6227c44988b102fa4f02842d3910cbe1692837c095012e22c49d48fff814a07ac77949b98056095440880d123a24e6c86286310252026c04c906f06ce18bc4c389b91ffe278a837c63106de0cfc04a809720de08f4458898f2752029481290819dea08ac709506f85d20ccc3b687110c5e26e404c80970aaa05f40cc93cd2049396e04c81eb204a4ea411e90811cb608b483750758c4e263a730c09903d24094842832f20ea39841169090a10b42147f1830120dd47c628a91f09ea300ac01482ef06463d44014801b027e037c016868909aa44fc986850aa18b026c04b856527913d460148323003604fc04a809710ca4314472885311e60b9417a855f0eb21f0c7a8939d0136133447b81b9037a23f2887c1b911ed2196097813910c94316887855f2189443e0148323003604fc191886501a2006c91f8095012e3d440af815d1c6d43160148323003604fc862885705c60bd43ac87c3221e026c04a80971ea206e448e84cd273b057c278510f90ae06f449050c580520c8c00d813f01ba00ac10f80d1247e025404b93a7218a443c7a8939d02fa06f44da539d812e38940b0939c9ea33d440c68ec8a21f037c016926d0af614342d185ed08220fba862c2e9012e21ac17a817d0ea23d447b2876506020cd2810c935204205f49d389c89fff08f4212910f1ffe0c0486253d7884a18729eac4f127a70bd49e8c75b0f894f3e77b93cd84c640e2812c0950132025c779902304b240929e4c4d70a914f0611e8425208540869e09021116a07a440953c1a042241c06e802b012e4f0410f88b503d23f529e0c2552577006c01581f8a043241c06e801b0056238419d93c9043e22d481081ff0c6e4aec9e05021812a026404b828f0c6e279c0f78fd5a0420c047ea4e3b860238ec1158fd4a7974f0c1808f51032a3b9a9e4c33b012a026445a881303c607bc147863713cd4f1e32286bca78b00e403b53c3812a025c7b281951de91bce35286f306714f0619d80950036026401591c9277f3dcc14753bd8c660a329ddc627047a0ce430c93b98ffa1daa9dbc23d13e94ed619191a6a7671ee43f785c29ecf025404c80971dee06547b353b18ffa18629d7c5b30d0d4eb614793ab803600ac0ff487590ea186236dc6db0d314aee35b86b3012a026495d53a982fa270a9d3c09b012e4e9626e85830a954e8e3528802a743026c46481b911994dde3529376a70b47fc94a43078d220c1a7b6c095270a025404b8f6ca0af0cfc82b539d812a025c9ce8f76860f0c1c9cfc6970db71b6c415539d832a3c1a9cdc0290036051a9ccc57b0b3d4e5e3138904a72b15548db539385ca46da9c8c02900361a340a3538f89ba15229c6c18d1e49450601c807925722062886c9ab0a26275282bc099012e415c886832f22813c160ca818b1e094e2e19d82d906e54e2691584eea70f1fac401866d0b893db67b681951df94e160c5818d1dad4e0e31492a6a7030ac40eb8220a6ff0aac9b5537d80ae02d29bdcb0115e60e7c572537989aa13ec284850b092a3d22132d1ff1006099417c53778c4e08f4418876506654dd60ee81df0d0d4dc6048829525394dae0e782208d8b019c0e486c49e930e147a4536988fe0df42ef83e2a6cf10cc21c85670e154d960b08150a6c716442ba4fb1835e06027d6cfb108023eb28c3d1870d314d862d585c8a6bf10fc21e8ed8a2c70e7c2129162a6b74a9434d53598b5216b45f14ebb9d760f6a9a6cee102c23b229a0c325234d4cfe037850ca66f125c35e5331852e0a6c7ca5013880a1004809532d80b20512995c61508514ca6867910101f611fc91846418c2a1902983c099056603b2980c1230b06062297ac11502323b2a978c38500ae118c05a863707a148c60329230a5df0174975c5d503fd4b9e02e8034a5bb16e434352db85ae0cec31c80ad0519053614a82c9029a4ad296cc2950396095c12252cb81d60364110801f01094a262479288a4bb067c92e8150a58b06bc159835a8fc7155c3f1859885030a0408380b4a56f16a42e2529f8ad21ae20a4c56909f5050e0a4801d02854a3626b84faa5130e341f752758e260662933c7ed1001498e17b86750b910f4e31786b887930f2401083d2a49b042405a524385c61d6c179522b8f86206a90cc56509ae13f28d9c623115946a63de87eb0b8619cc27751a38aba0e94225518b89ae14028b2c3c10a01456e1de913f89aa13fa899c3bd0a05442e3dc87fd0c3943a626a84fca1771fd439f50b78782) (q (ReplayFast.packedGroup 6 0x20ea429c56b20dd09ae86288f702fa026404b885320750986000865f04ca09ac8628261136a15a4432862d20de41d2432d0c50ad221948378f6c90cb1a94355875b253204a40b7886484c3037404a80990056025c2aa817d05d21a9481d8efb1fb20984355876f066a0c0410f903084d7197c132800104d621f446a899d120a1584837897c920b08f431382e90de605f4840899891ab08f431382e9012a02642af938d0de521f6132887d13a921ae355875b10d521f632f800104d6025404b906f131e029477d9081275112d625a85a484d7000432f826511aa158c2b5887d05d208f4313854d0d4a4ddc35586f3067e1d1c135908490fb197c132800111aa15ac2b1898f275221f246ac54d11aa159c4da817d13aa23ae1748627273923560008983014a025404c80971e4a40f477d48cd8f8613ba435c1f125291d8e316907484cb197c35280010132025c2ad826510d64e5c47986ab218a1c4c47b817d09aa1d8c8238853847a24123b1c55b0a42147442988eb0ec623b40528199025205ba435c2650cbe00042ad86a5119a18ac355876f05d21a442c788d5218a278c9d4833520ae147443549e38d4a18ac41887f505d208f42d593770c32236e19f927491ab1a9431586ab0e8e20c404d8097135608f42d593770de61e0c19f817d0996266480e854912fa09ae99780a5057a09aa466c6910ab6163c35280950132025c466880310421a5c28e886b047a4e3481d486b812a025c8868975218a13549d4876310d63bea466c09b012a1884316862720ea278c4d5856d078211b2132c65f00020992464c80310421a72132c55b0a2623243e184e50d4a0254014801b0272051c27886690d2e3b54132882091931a94414881b0d364e5a32fc0010cbe231404a80290036025c0a38139116f3dac0c68ed490fb026c04a802d0036025c77d9053088610fc827905509820f2a32fc00101ba00ac86288c9043e21f445b809b0132025c0be903b20a640c410588d50c8a416430a88da80033d44810865f1cb6246c45b82e901ba034400d802b012e087c43e8001272a23341b181f913d604a48e8939b05ea43143a888c90eca05f419a8fd51c7640bc1178e4e919b21f417486a50136006c0158097272223349e193a1118a1a3486286b9119205f4837862f1182236c0fe8425206e40ac114904ca74323342af93a102fa0ba435286ab0ede0cd49e4c33f202141be318906ea787026c04a802d0036188477e86b911821a34345846d08d612d41e753918d22156c9e08621278623142899390a7871a3435c53c18d224a9a9cac2e90d221a942a69395118a15b44608efd254d4ef64108698a72b21f400d802b012e13949cd93910a264e840fc817d02724f0c7b482291ec54e4609c938585ea4c363ad882b0d2d000606e802b043e246c45b836706d200049864efd8c4a236a000c6210136025404c809713d64e449cd86b9218a15b446488c102fa189477e844500014c3648d80dd06ce00ac10f88b705d21a944f58129273643149ca88c8a577477c17a52758c761afa7b6c5610aaa25fa7b3c0950036026401581ff051d27ae7b38f6d065e27aa848c09501320a341438637275540962e28f118fde1d5a72dc65f1176246e19d809501320b649de48a985c604bc17a465f9ea2408406e802b0cbe239410f891b115224842ad91f91042200c4e1c6a1125d246e313892e9153026c4e1939b1236396c45481b9123922a6454888904aa006c0158f110d7215ac48a80a503f207a404a80971de6062c76648a9803600ac3458f73115204e46b24e5b9112095400d802b06c607e47b681e902723d4c1808f789387222412a8095003600ac34690c50ad2247478886b906c60da40fc81e91cb6270c8378915014a3ba41808f089e23222412a809b012a006c015862f0c6224bc49281fd122a07ac05284251e2939862b490e89c2f11fc37d489f8fba4a72435c0a5131d219643290c5025e21aa449d1df252920460c68ecc8cbf025404c80970cbe20447308e171ece4e6c862856d113e224c0be80a51ded385e0158255003607e472d80dd0056087c04a80991e22409470b818d1e39385e04a80990456063470b502581a247447b34f1181a2006c04c8097205a08ac72886070109398640882550056006c0fe88a91cb7026404b8e5b2045204632f8f5120420374015821f047a20441b38e609dfb3b9c77a83011df939862a686a5120a39844f58129273615b44c7862d014a49d435549eb812a025c9e58f6c902308f432f8f5120420374015821f04aa006c81e8f11204a07f4408890511624f0c10585f913d540f611e8e618a9a1a9448293a90d2215942b18567221a263c31690b4937308ac1148e7c91071d5494a465f9ea2408412a801b0056220c0fc8e610cbe40f44dc862f1152396a81ec23d116207a481e508582fa25fa81ec90527521a44862910d1fff1a5c9c288208cbf398432f823d04aa025400d802b012e26e4318862f131e22c40fe8fff13c5197e73080dd0056087c12a809b012a026404b8d911dee3f5c81690432576408c131903906ce197c4dc903d0c624114180843f11d9398604a8099012e0da48428e61279e3c4604a809704ba095c77c4e6186c605f47308f111ecd42161b1836904aa006c01581f9204a05f472d8e611e230cbc7b649c39e22096484848839106) (ReplayFast.packedGroup 6 0x25c243fc67910fe182c2cb8968a0f318141e74f4d86ee3d324a5c1ef129523e6037806d00d639d4477d079045e432a43fc06f00da01ac1fc84051ce919e6037806d00d6469c99f93a1064221fc9e693b70c0a23e44b386791cf243c41fe860b2796258233cc5ff0996195435f833f2796160c47789a3133e265c34985a905c61a8c33c496780de142a47cc06f0a164f349db86050bfe4f9447c896713994f969e6860b0bfe4edc302851111d225c44b3c5830996006401281ff0c161394036802700320f3c4b38511139607bc1d0907692cf1a4c4b6896705c607bc2d486a326960bca9e6c8a1279a4f7e305888ea79b14449e58896a76f428c9e685ff276e14449e589a2a79b176410593b70a224f2c47750a38bfe182c85145fb8bf61824851515d83de23fc10589dc90ff469c9d0832102aa4cfc305887ea20308a41158e9691e73c44179487f80da01ac00c80250c0a07fc43f8e7b21fa41f43308655007a23cc8679101045e03ec14d93d500ed21fe00c80250c0a07fc2ff806b10fe457411593e4a2bb01ac73590bd045a4f7a43fc06f10fe22ac107915d0caa4fa433093cd27ce44d29f4c06f00d63b1c2ef8eb8a7cf006401281ff00de03ec9e690b311e64b549ead2cf05994f36447802700320fdc2ef916b22eb4f2c1e7515d80de407c8b683010bbe457435d9174a77f4f549e593bea7434e849e653d590da21749e5851110c14f369e693cb27a94f36426806b279a4f96761806d00d639ec00c80250cc2181474b81ff045239aa9e6c84d003200949e6822b045a4f7c84290bca7bf006401286610c0a07fc84d53cd8c0a21c29d0c605274201ac00c802503fe4f349ef93e327ca3b0c9a882290cc23a5a9f2c22b26a14f8e0358fed02ba39aa9f0c22d02ce3df29efd3cb0c164efa9edce4102b638aa9e6c01900464f749ed93cca7bb01b40358e7b02ba3fe29d0d1a700da01ac011801906464e849ec8e7b1ff2181443881591f264f6e9e5814490e321340368019004a07fc43881ef20f94f660118019279605149e693d590da218428893cf8c1621729e6c06d00d64f3471f81671ea94f36036806b02c2056c71453a1a34e0c7c19193a127534ea49e5c06f2787135428553a9a752180c9df886d10c2144442e53bfa77e146428a8968a77f266c28f8960a75347449d493b70a2a268c10588eea76f23e410589cca753228428a8896a743469c9d0806b1c9a0c7c191806f0046006428584d5028a38dc2ff815723a14e868d393a1063e0c8c03780230032142c26a81451ebe058c2ff91d0a7430c7c19185ff02ba474289ec6612279474642691d110a14e769ce8169273a403e0ae900ea73b01ac721cea102be390a9cbd3911c5a01ac9cac1571c854e460ae81631eb1449e8938216a71b0394069863109914d4645081c311154c9e3f2855b0b31498e4b4885d038624e28f2c115246147461058872a37b09c416f48f7825e23da887d3d125314436116822b211d428e474820b12e1421e00c802503fd421630281fea10301b41a88318a0eb1ac49df506f8dca1e4c1fd83db001201e282cd22502a11b1e3638212a0af0ddc1fa83daa0ab0724829c2a50425413e9a887aea07b012c0828082a05f0084013802d006645ec27f5027a37a0fba810c49707dd3f662f8936a9fab0e1c2184f6d853603d49384f6b8242135c0a347a1885218fc3ee87a09ea301940d5929c9e4b137c1ca86869cb715048cf4e4f853a085a71dc1a902a527ae082808493c7091439e880d0c7d227e44f863e93ab275434344bd897a16824eac493072a10ca4ccc1770842151a4bec7b90ffa185a3e9c7fd0fa524963fa8750920b04bc09c8a7291fb01ac0b648f782722182479c1f103d22292476c06d044200ac07648eb90421fac2e148e58aaa1a8c174817d23c9235626a868684cb18a413248bb809a021a279c3a1117613cc33986770b923c4417a48bb8f821f143f7875b24c522262d585c290fb19a433593d4908f0d4436046f389ba150c944850e84cb0e7c2e14261803a4c9a11dc0570171081e86090d70c2a437a09bc91b000104b62ad90b48003000409688bb11ca03740688095003600ac10f8889026e081c105892b106e17e449281fd03d6397c78780f11fce025c813809b214624ac423808b034a191470b90a6826f22ec04d80950036026401590c11e3e435c12c825d218e41cc32e866103fa175423490d921a610f448a412d8002469c09b812d000223844298995014a4edc04a80991e4904de13282e9025a098409b89db13ea43144e4854f11c2189c11e90c5139205f43794137825a09844d8813713b6155c47082650002026c04a8631047611ac2b389c902fa23ac4fa423b896e08ea432c33f240d211619f86be8477238406e802b13ea08f410f8099116a08ec2fc89f30416430211dc8b512f226c4470802d0036026401589e7079e08ea32fc2631e4904de000812d04c204dc30388b5132a26c4470802d003600ac4f383d103fa0e940f5909e826f26544d889db01be0344016801b026e25e2135c37d246d0996096890704c300048d3423b83fa0e840f59086826f13241e584a1073a451a096c0010136197c132826111fa09ac88788f30abe4e5c42286a5012a022c04c809702fa1aac41887130f9a269442988ed014a108c77b8ee7033208ec09b812d1efe))) (q (ReplayFast.packedGroup 6 0x389611588a091fb0fc442583f707fa0fec7e98e610aee3f4401380191f7e0f2c22e884911af3b840c68f76909701ac71c884b0bf638dc1fc83f51c6a235c717484b823601ac71c88fd00d6212c1fc83f51c6a38bc46b886d0a46275a46bc06b07e2009c00c85771cc20f2c22e88491c49212e0358e3686c71a5c3c1881e823701ac2c7811b10960d8c71b489d8f2649bc8e2927100164a0a1b1c58f06c5212e2c785fb11ad0d8e2fd88d706c6046c0358e6b093e3b0c0368e7b0bf60064012865503fe4fa42fc889c8fc716ac31185c48f371a0428543638046006409f811b1096198424f85fb06c61e6c28e851113591e6e036806b1cf63a5c11487e286c701ac0b983f101ca034c264849f0bf615b41b1873b0732387c28e869d08121e6c4144e1f8382255a1b1c3f101ca034c264856d271a1a3435c802700320cec1b180b11c3e13ec23684d70871387e1f880e501a613242fd83c111bb481c306484b893e17ec03588d71d8517762a081888237127c46e83fd22ea046a17fc2a325d9046e46e83fd07ee0bfc24f85fb00da009442589ef023636fc2ee85d51f9936fe8b3865522d5212e03680250bf23f342eec8b30bb7176c115822f21fa198486745dba0fa42f411686612135046e241863b0bf6212c1fe83f707e20394069806d0bbe176c2ee90fd21da1324330844f219e43dc14d811b27ba21da08dc06d219e03ec7fc8dbf00c205540cf925d26520b8c08d934b05e923762fd88d7093e17ec037806d22da43cc3309135045a387a46bc51d0a224f2c4d6489da2ea27ba448d1ff05f10bfe24f83f10bf60394069806f11223f0c264938d05fe147428889ad080f15b487442ff80de3f0c3308fa305fe078c8ba84070d6e117c76d829104c62372203c06f1f8619847d1806d1f1a08b4459869d104e20a43cc87e5080e16641cc85570a9e225c8c5889c85ff01b40378f8d1f8619847d1822d1eb622cc34e882123fe209417f82f29123127c1f883f707fa1bc47de88d711223d748438f809ebb01b47c8822b0bf6387e8ba88b2912301b47c885fb078217547c0822b1166224434e855923a9235e1fe83f107ee1bc47de806d1f2217ec8b28f8104561f8a378c0e501a6132432a88d700da3e2c7e085df054a120c21d80e3004a1bc47dd837d0f4218541298f988de301b47c586611f4208b407d8fc1054a10ec071802508a23b640468f5d049a3e6412c92530de2206246bc43b0cc2113c22e88d71f96024c23d8e1f1ebb0384011825503023d74769818d1ed13d7603080fb045a0a5c90b82cd0e961bb440c8f57833e3b2246bc06d00c23e1c7aa8f8f1d9e03ec998847b0072235c12a819f0f21235e0368f951f1e038c012824d1f0a096430a88d69c3f018470f8f611f523f3c77280fb045a0a5c0ae819f012611ec01c924a9c3f01ac03084831eae387c7ae8fa51dba05740cf822d011a00e48e84f578bbe0a9424180e300c20094049837d0f4218541268f571da23e5c01c80f1045a05740cf91d180ee4a147b651758d3a4c9c414516f87ee451a8b2c02700324c6a3f1c8b30fc6225a851c0230032051a80bc5d5210d3c060ca818b1e013d7e928814a893f45bc20290a3093d0f4e34583d28df705747af44a389aa15b48b2449fa2de100420286fb093e128c1f89016a2af0c04151925ca02f01bc013801922c245d40379017033e01b487980250b7e1754859822b007a4b540e486df0dc2494438e882d02a207cc005830104aa47348ab829d0496445a8b7c5970df601ac0378eb88da71b4c1f14ec78d3a189c95246fb87e60fec1fc806b0df63ac2762c37d084d38ce0d292329093038471946fb804e00641f893cb079e17542fc83fb07f2127c251806b1d8a39ac035806d1cf6393476386bb27d221240cf86fa9d8f01b40358e7b039239340308eab0d7e06a418082a30cae3a5c114884324411bee036806b1cf6018476393e9054a1bea8aed2771041450e0f792948ea71d4c34e50f19c263896707818d1c49384e0ca818b1c25432e43f8e9a802b00540038fb4a10b10ec1e843ab807e01e41d587870dc123fe09c896091d301ac9cb487f87f610048a148718dbe1e341ed467983fe180e31b86b88bf719e4474860310ba18142fd460391fe1a7c474887f0c12180c2fd91d110e117ee84285fb10fe006401281ff27ba08ac9f150858cf24f7a47fc8e90bf619e443f88ff279e006401293dd045642149f148ffa6a221322fdc67911d221fc8d385fb0c16498a2fdc06b004600642fd884d2796051444b81331c6d17ee34f806d00d639ec7268019004a17ec0ff8e6b04523a5c1b38eab060207bc47f467991d221fc33c806f00da006401290f107f6428c87990cb109943c61f8806f00d6009c00c8eb907e63ac430291749d8b01bc0358ec507f645ba851c06f07f6057480b48e990fe19e49e591a7064223a444b8605114a4f7c037806b004e00641f883a1079e3ac41fd916091d301bc0368019004a23a485183fb21e6432e302822b03fe42ca851c06d00d600640128e7b0c0a07fc73585ff22b923a6302806d003200940ff90a320fa182c0f7896c90ff4f3443f93b50d3e4ea49ec487f90fe23a430593be91d301ac190817290ff182c43f867901c60384037806b0032009430281ff11d20fe42028e6504523a4432b835b0d7d23a6474820b0bfe) (q (ReplayFast.packedGroup 6 0x414e1558224a0a300bc00e81fea0970f3c20383cca06b0c341115029839e088a80bc685062d3fe691280788e6b042405b46c784ae1cd200ac0150d8d393e0e68e4e9fbb13742c185069f83160c3854f8180b2051a7b8c56909f93d3e09c8c8c9e770e941d08ae2832f01ac08281969e5b10149594f23a4520542790c1c90546084272bc1051cad3c1e13885d503a207f2759c4d70a893a9e0d8906681ef03dc23c87909c4b1a1c1c58e138b7600d2213c379087a109a708c5ed204137fe0eb91d891df23bc11690289bf3008409f467b8cf61a049018dbf855608826dbc2751b2b015c0584d8587fe111c02180f708ea0ddc82b878f24de1e1c3d783a90a2a12924cdc08f0232069491b48eb86ee11d405f86ef24de0f6a439c6290b8521b634785a911d61a6208dc5a90d3220843f587290d4e170a070c86d0a2617ec43b40d38bbe414a030c06d01a6018408d80e107fa3fe403583fb203e1984805822d025205b40b1884c81c301ac72683f907ea392c72280e1032a384242fc551099a13ba424c1291cc1210636c869c8f77067c6ca479d83f2175a362c2fb2589127e8e383e281cb02340498f2281a70fc40698061093e0fec1fe83f701ca37e48b340e581a6046c24f815900c20fdc1fe8115025201ac0b68fc101ca39842bb886110ce13342a884ef0f761f340c58532850706540c58f0681cb0fc403083fd07ee046c09491690506038403083fb023600ec1fe806d21fe3d3c8b88f81011a0df493c86df0d8a405c85f40d381a6127c08d8159025201ac2fd816d10ed034e420811b093e056403083fb07ee0ff4036866101a63a9c8768dbf24f20a5c24185df0dbe1e7432140d380c2127c1fe83f101ca034c42084c9023605641fd812908b243a4036806b22ca176c0b6884c9083127c03083fb07ee0ff41f8806f22ce14342b893cb22ea01b487e91651c49127e030811b025201ac24f83f907ea2104757885f07e2009c00c884927960f2a42fc061093e0fd41fc806b10823abc08d812907e2217c43980270032398483c48738252398409c89ac90bf127c035811b02b604a428b8e6102da2182420c11b093e21040304849880e17ec4cd85110a2e275a420c15b025201bc035816d0a1a21cc2bb884101c2212442f487390da17ec28e887690bf01ac709484187ea04a4036806b227e39cc430851710ee17fc43985df0caa3aca24fc11b00c204a41f8806b1b0a05b424f847508f63b0c75e93cb05062184758839d10be06542288e20893f3614035811b025205b44208db700d6046c094816d00c20fc476183f3093e3ac44368df99ee216926dbc19f00da01ac73d81150cc23a5c14b8d9581fe48c26c2c1570235265e0cf8463822a4a0a1d6c1ab25050a0e0138019089e465c90c83ca84f3132473083ca81c3034c00c845d0165018613c811b01c201bc011818b00c2060483140618046038408d8997080206040c5816301f201bc069806d00c200646ca8f01206a41447ee905d0166067c230845508c641841d6809308e6412c93c8297242909e6070806f004609e40cf819d03023f7213cc99702360fc407280e101a601bc0118283099209e46db8d851bf2196c2b381891e0137e603781951aa9361607280d307e213240b1806f00c2114422f865b1b0a37e404986610caa37446ff847f1f5136de07280d307e21324037811b00da36dc0ca8f211ddf117c32d4279932e046c037806d04f24194330806f1dde08b40ca8f2c9ddf058c07c803b01c60384037806100ee1b7c37392510e9e06547778f2d10764c0c14b82d105f643e479d5065832a3c8213cc0e501a60fc414184c9132e046c22e845104f140a611590949eb700649ae4283932e046c070806f00460a0c0c08f008507062c07080d300460064059845d08a20a0c72ac1b903110a0e037905d0806419213cc0d3003202c40c5816301f200ec070806f00da018401182790506060483090292082417481a8fdd06f24b5408a8e550dc1265e4cb811a893f165424f4e5581220734364499780de01ac75c89970a2201ac0378e4702b604a4070802302da062c4368e551eb614324cbc06b00de04a407080232146265c0c48e54932f01ac0378129214644f470e80d3003202cc203899702fa245a89ec06b00de21240c88e54a14701bc90c850d0aee17ec4cdc99b0a3a26b2843c0e1004606027b8c027003215a47b84fd38d0214027e8c56d0a053f3e046829701ea1bf27e5c30110493f1e13180a6875b038c069925b075a0b7a254c6fd0f6a12a27e2c1c904213f0e11e91768237046c7e0c571267d3ee690082f49f5303ec11682971f4b1f9c91886df000a01da7d1c3fb22a13e8620291489f33073440b4f958c5607c417c8f8f9e22172a7c2c29d24a53bc61158ef09f0344f48b94f718ad60f2a7b4c3f51d213d8694382129ebb13540a44f5b8aee062271cd27d23e538d698692989c6308ac8524e259c4a42f208dc11b2796428a717c56d0e7523f633582f48de320848ff91f282371bc4037806b1c62046c7e184051f89046e035806f0de238c47e383f102363f142018fb900de009c00c8e610aee0f2c424845d10973dc40c68eda8237046c378806b00de38c40368f8d0cc238d47d146f190960ff41fb811b07e223f43788e2e9c6b08b44504e2f87ee0fec7de8e2f202e3e02717c06d1f22) (ReplayFast.packedGroup 6 0x135c02e80590a010e563178394a863339c5b3905d15fd50be3128623196d442e319910aa85b15542ad8cdc8db31b6434c542b8d1e4a9aa14c2bd0cc5461e31191871111509e1d08889119b23343f84a9b83e207bc54d5425a37222228bcc75b22f11df63f6877ca84701741e75389899a4e221b1c2e306c550860c8844aa83f144c5ec459d8ad61672a0ec4c10b45506e9e984f6a8331d5c3f792b6a82f0b8c3498782a82b20848ff82f30cea4622a09cf1105f1141e26e8506a2bb457434d541183d20be22cec4bb0b39503e171940da81a1d5c179540d8b561fbc2e2497d8c7625f2a05c693254d502635e863b0c2d501e35092a6a80b07c49db540383e2500617182f296bb188c5ae4395806600841ca5243814a112a8c2c10f05bd2e0e92186aa96c32e0c315862916c12e0e5c1862d19a52d76313862516b91e768c2826c872b0e541c3879c8797175c30383caa7ff144c8f053fd8abe156c2b08cb4a7f7015405953f98ac232ea9fbc1ef15c14fd615e8288a7e7144c43e53f18c46312a9f7c66b0d314fb6312862319914fae312862319a94fa63478698a7cf078c17953e583de4ada9f1c1391c714f7e24384328cdf1d643ad87c30d5619bc27a53d98c5221b28f0c13910f927a631291e090fb21f44f453cf894211229e6c38d091e10ca9dfc4cd24ed4ef60f793b78d424ea62d58623274346e42e2515d85c645729cbc6a10b56188c4be538da5320bd41718b96a6c707040dd8a82a6c33d14306535d85c62e629a8c51d0a42296a9a5c33b22794cc640087ed11114ca603089769273018449c532780c225ca98dc10d01094c0e0949298a567137c01a50698c4641a2952c32d1b4549e61ca8438a4ef1a842d6868f0e524ef2931c6a52725497624982b504a600cc21c52538a26145c65149e98d2e20848ff87bd13d149368ae869ca467208c34e522b90061edc41091df11fb23f434c52219e4a10e290ed22b09e93eb67d68e2ca3e31d4417951e18b5a42fa8ecc1ef23a32244410517589c21a1a8b9c4e10a1d45c60e08ceaa2d7188c6345169804207fa8b2c3e91fb9454601280e304a544f634486b8a23b01641485119a0d647dc94a51138eb60bd2378c6f10d353ee617181391f721a6a885c2d90cc5441e3db91df23e543fe032925ca17f1a8488550bb8a22144c65550758a22144c658506f82720be2832c1bd149d40d609c902389ee4f4417c496180c225827e7c0d701aa094c01781809f8f1a843118fc693d327a42784fc78b56442a7b6ce050b2a382a797c3271bc91e8623f87a09e5b03f47964f278d5a41d2786c0fd20dd3c1e26e85089dfb02347b64e8588ee4d8a733c1b32601385607e921c832f02540cb404180823f1a6dbc0671f9d36662a891f093d71a3446a4243853e090a41fc101107d10ae23d842a93c3076481a49c380ba3c1a213c473084d26160d885dc91a7041c6db48d18c464d82461c109016520e608288389077019441d4835821620d240cc0f1103119ee2f5867a90f718b477e48378d4a270a39fc04b13d514fe0d8853e816b014c6cc4015816a005404680930c6618bc39f81fb1e291cfe317863310f5039621a843309ae0e1c28040158c6602d44c2843b011a0244317801501b203942198033004220da00ac015016a023404886330c5e07ec39f483784021cfe43d8f0a802b18cc4c2843b0d6a1acc356873f0cb6005239fc01f004209340758432802b1cfc00a86210d42024c048883711861b7200ac633130a10ec00a8033086603ac12740158c6637fc31780b5130a10ec05d80c7018a0234126820101d60ad41548433071a21ec78b8f131e3638547848f0d07f6177c1168014900b177c00a40b5816a234c4688109020a035c3198985087618bc05d80030126024411d80b9003e0154126911d2112444c7429119100a1004827883e91a7261421d88d101b210cc0108633017123464c2843b0c6602da43dc87b100b07bc0f488d08e7f261435986210126023404890bb0c5e27840f8826d0e8a1ea42258399074a1cec4d44281811e024483540e581ae03641268033086502d64c286b30c42023c049808d012215c405a90bb0c5e27840f8826d0e821cfc3a291df0f9a1ea429a844b13820e641d289a909ae419205ac5710c42023404886a10502039405a81e30d56234c40240b58cba02440499089011a3c9c31789850c6610ec88380b5020a399a05ac08d0122024c79380b50096399e742822f10f5039614086331bfe399c06b824d003e074432e862f0126023481180e51e5e3c52811c985087602e2733c6331bfe0a043178e670cba07ec04680931e2a03943178f2f9e5e08a443d4e9389320ad40764e67930a10ec05b487b914e07c443d48c7918e399c1169096918f08a41158e92850318bc4c286330d4210ec31080bb001e000c063808f012602340488491086610d40198021070e0e342a0820104a23bdc811903f208202d49268281020a411481c8e5107e608bc03d86df0f1a0f74461c5ad221522b68f082f4900b26143598621011e024c04686330c5e234445688050f521f54225853507320e94463928d118542ee31988d8a1471a943dc507983e209b2832c50102520be2831c1cf043d261631790630c622612831c6310c6618840468091117e07c44c6826d217622b2830c3510d7d41760f5862b256d))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2e2b1870aa4b31594946515780ce455a70bc0931c2d227603292588e0b019444e446984564f82233c4690d66119a069c5df0e0a034aaa0c401007e01e2a9fc7270dca01dc00382129d77057478683fb238a20b400980051d7554e60478e32a927154c3db5359809a020a5eac64f0d7d2e665cc8beb2a72130425d8bb7178254fc34e88210f7a4e642b1856917aa524c5e64b99aa722afc25d85ff0c0a2f045f38be326b218a40f794ad05ca2e62a9fc517179a54f62b49398aa7704e494c5539a4da404435d85a2aa6f04bc9c248078c92201aa9ac57f1f5d54ce1aa835301d954c69298c910a3a33aaa97c051010d54b604a809b08d951fe285947daa0e14228bad4f522e94e563428314a71315449c45391a8fa51fa323c64704a544261768188879716dc1e550fb851e0a441698252a11b08f487d496192c20184289896884d308f4134470b8aee1c2a716d391272a38b2841c23d29f6249649286189093212494c4f318c5a189c6274f299e2a425c12c9088879718bc1e5465fa206197c8414f199e324424798825d21353c6678c825704c63ca278ccf1904b24232a95c0d101ba0b7aa94c2a9049d549e26e8686aa4b0e54219551f81d6547aa91c23d0665528e06a94a2aa430b0c11b523581ce48d2a8fc0d905bd54761ca8438aa370744128551981ae03ac2648662a27306bc0c450f7847a446282fc02f20bd3af687b8ebd045a44e2a7ed4fd180a145c60b54fd8a2653f2a88c4370b6a0e1c2eb43cb803e00cc1e546fbaa221bec71b5517a506002c3f3551585b20a42a89c513147154460ab81631c99543e16c8289266a0dbaa86c615048954161c98430a8fb51f428e9504aa1718b457a5509856e0882a83c49507dd54165d68bb10a262ee2a81c4a1089954065788b1909422beaa7fd4f50d0d443630a87a09d173a2c72f910d20e508c60f48230a9fb147460054fb83d24a52a7cc1b30a1953de5a68513169153d617594f4a9df2d545bf851116dd3a2ea778e8aa9eb0bb401a54f389161322a78c061111d529615c8220a913522452b85211915522628d851314b13ea60338fa8a8f75224a3d94a519d913be31284eea9df08bc1148e6ea9db13841768686a9d7142428684df07dd521e172924c86271a14189547fa90e2f3a622d47f188a31742888c6ea8ff51fc28b851318793a2e863910d1d1553a6177838aa9cf016c0a25305823e4c12a72c4df072d538e17282e3172946c625091b0a9c32c641058d16a3630e742889166804f0064013806b00de0f4420f500d89c610ca216d1b1201a10b48da54dfa9be145c28d8a5ea9bf32442918a76a9bb3e3c17954db8b560992a6cc1f11711535e2d5861690db0e6443654d5874a5352a5dc57b278d3d0e7a190aea937526c418426fa97609baa6ac3a1190d534e1d294d28d8715fc36154d3874231f2a68c5ad0c31533e17194cf09f91f4e30b87d30a6951be350855328dd533e09491b691e723cc2e24e138d0e16e62dc8e128a030ecc28054cd825253322e4c62b03e21edc3f691df05f20bcc09486750b921402a66c3990a05532e02e9352a99318c42374b8b8c56188c5c554c78f9a203a998d331297d0d8e3488362a98b18ac3118b6ca9874f4427a54c1a9361d4298cd3190fd151260f794488b930e642e446f58dea1e7c21354bf8b561862a07c1ef281d52f619091a6a84b1a84a1254bb8e8e1fcaa5cc5110742217aa5bc6a30d422dd2a5ac1f1281952ce35186a11a094ec63dc85ab276152c610585e2a95f1f4c30b54ada04a0bca224c4250891509e2c8844896c31444a134b5d96ba2d82a55c053028952a61718d98a94f04cca0d54a58a3e324aa51c0e90991528631d85710d79527e2488434a93b137c343549b8f9a14ca9e9c57128e9366609993d31b3152662488432a81315c4a04549782663662a4ac5330f8315c436044ef899a1094288839d094213bc22487a70f81524e1ce885ea9235244316862516d9524665d862716ad203e266880ea75f1a2c9d7512ba2561d6c17986710cd642d2a47d48f0c4a189c5ad548f999a18b45be5489a91251eaa46c5130a2e146c52c548b8d221a3c5e554898a2a1464652548797be14445dc548585c61a44182547fa8fe3152a41c2c306c1520668084cd19d951fe28e8c38a8fb2f1c28b8bb0a8f72a24530851114f12176030885ca8f3124424986bca8ef16dc0f05475867e1b02a39c6a30d423432a38c6a30d423192895c82b225551be41887cd230151b61c38432a8d719a429b526980ca49a2a34d4690c4a189c5b15469971618b466d51fd899619dc8fe546783d20bca8fed1fd0a0151960ea81f8a8c707bc555546183d250029c4c6a32711517e31a85d6a8bb0e1c21b52bba5761994338938491e719ac47951d1a3a21a72a2dc12921d151660949218970718ac5c1545783e207bc5525455a8aa154c2a78ccea8ab34042ac8cc6970707c45c154538b761a1aa28cd070a9e344aa27c1f103de2ab2a26c55b0aaa3402a25c4a10b3151260f88aa2a877477c3f682f728761722456c2e3025e22b40cc54478aca135c27d9219070e511602d83cca887156c63752bba16a1edc33592baa8831a4471c543f83d22c4aa09c129282550f68c4866b249950ee1cc81290a0150e62b0855b199d50d62ad9434a86f156c2b08c48a86b158466454338aca) (ReplayFast.packedGroup 6 0x138e01884e3203a563c2a1562b8ab63152b14c6a92ba5589e2aa855b183958962ad855518bd588e1479621820e02cab0fc5b703ea42dab0ec5830d790b9e173812b05e9586e2ad88029ba31a2c3468dcf267a3742b0cc6af0b49585e08d89971b154ae695c88189b4f0fec6d3560d827228a2adac02b0132006c04a8f270001565e1f3850aa8af18a4479543f81fa03ec6ea51a9822a053a6bfcd890cc235fa78ecdab0cc2368272ac69124fa50026ecd457287e2de21f6c67505e5046e08d812907da05b26a7d59700f10fb609c8e552c1a19f428584150e7e1a2c344860d0cfa142c28485f107da17b46a781951a8d353e39f91a90b2e01ac35886890d1a265c383874f2b6a06fc0e08195012e06c46228d591a9a47741b7810d1bb2353c9838f1cac1b046c0aa96171afa265c38487cb2c1a0fc420e85250b2e36aab0bc68b009e07fc0e881fb2c1e584ab0ac68b009e07fc0e881fb0d621ab439f91a505191f1e3c687c6ac2719f428556118a16583e35886ad082a20d439f828cac1b1cfc0ca8d4a9cab1abc2d2810d0b3e107439f8085003a3954ada51a98d161a3467381ef15fd046e097811b0d121a34531c13914f1046eb0681390d1a280c0f786af0d5a046c1cc960f14ea180452b851d073e100c1ff91a914c612ec23788391a75583e346868f24fe0b9451c411b8d1a280c0f7960f14ea1a3c08d867724fd583e346860114ae14742698a70ac1b1a2c3468904ac17574454255cb8c56572a269c6af27310bc61bd84d3002d046e2d4868f0d32046c41082f10fd6171ab04c403080a37ca6ecc2a5052e3762b03c2970425581609c8c8aac0702b414856018f1a1e12703c5930b2e381aaffc45507a157f622e9018abf716a49d955f981fa5502afbc43b04c157d62be859ea84b188ca1255f3900e49b2af8c58b1f5d57be344868d0d1653bc0f890bb99e642ec68955eb8a2e57aaaf6cc9f21763232af5c51d19cd57a602892e4abcf1a2c34692e4abcb33a42908a74abc707c454755e18a26146c54255df827233daab1c0472ac51f4e31284250aa61f4aaeec2e5296308f419c52a38d2652c2118d2a30461576e17186930416519c2f187790ea1576608e8984a7eb0d048bb836104724fd2aebc55f236d57367538542ab9707c447951a9ab96145cae649bda35226f2188c6870bee480c18855d59cd20ff4858536f803e4dba188c2b70622087aaded5bd21d157462fc8a83140e17fc54495d12ba707bc47955d18bf22a0c3118a86a263100489855cf8ada0f0427d55cd89f629c28bad1750069572e28b84d514e157262c686c0ab8f1374a82554984165522723c06300ca01a4723559bab3208bcacd55c586a20dc2ae1c68d0aca1ae2ae0c6bd21721afaadfc6b30d6e0a3298cc551099a16ac1d28873084a4c62adec05b09f5472e13180f523953bee0ca8efa9deb06540c58ef4900b120c40255bb8342040437e55b9856a094a4e5c6930416272aadbc55f100556d60c581951a913bfe0c581951dfd3d967b28ece9edf06347b74f65831a3d9277dc18b1df53c7616782d104ae08a478e55b383de07a459555b193ce07c447049758c2a25d2accc03d2b31403e01e80789c87390c0b4900eab5f56bc0b4815d201556bead88e409fdb56bc0b48fecab63057c74b55af9cd6057c71e55ad87fa4252ad5c22d2a7d56a69018220ab4f00bc09f55a5805a0f32ad1c05b027d3f5624885411fa956862488fd4ab3f075c990559d8ae6044c2948188ab374b3c1644fdb83423f6aaccc22f00ed565eacb86e49cab26140d88e54ab2f1f242925595807201e2a36c48728d9564e2b485a4ab170074ac5559185d20cd2ac7c1b10301080602e8035076e0802ac6c091011e3bda0a6c1cb04ae0532ac5c031079953a6019803129d156260eb82b1043d561e0268144ab0b343c67785131a35560e2098084ab0313542844f4187f23d02abfc48508f21662abbc06500ce0c2297fc63325fd3dfe184957700ca3dfaabec5630af21512a0ac2b904493f062b28fc091e7505433388f2a82b505434c557b8272157c43e53d581f64f5403d557988e6129a100c05d040155de182830903524a0aabac491086155ce3428508aae3138428555438aaa200a9f5c5ab0fde1ff4aa185c4a5a70cec96951e7a3ce14ca66dd3eb1a3a18a466d5345a68a090a96fc06325bd55be2f88f4888c706ac231556d8902415aab5c47520ad493e086806b0366493aab4c099056203b2ab3c47b06fa0f6aab2c1ab02a5558e1bb83f52ac313ac1d4555f8212121c22880b3004210c2759c5651d6555761a883289fdb05747f6555b8c664722aacc0fb00f5555e07c883b00763fe2aaac6e500f1554e2ab93f29c3f387c45055518682552aaa7c4830392034aaa6c13923e5552e1728334aa930ba418255478ada13eaaa2c06b00460064a6bc14702d923a619488e893af01bc7ee49cd8abe13da4b4c6a505ca1e0a48fd1ff0d4a0b943c188030a9a47f2450c8a1123e275c030860b12d1272e17483410609247e03089690c0e272ca6b89cd0d1e1a6441091ff2286247aaa1d3e103c608e414454d780c218044b448f9857a078c11488f8a97f17d4a524f0d88ea3c324cbc157132d12d62b584b4a85b188ca6b53e18c4652fa946c55f285922263118888a16f18d485b41978366065a020c0f50081)) (q (ReplayFast.packedGroup 6 0x206405e868d04aa35340a3802100b6363c078914108761abc33e86610a8a369a6a6cd4d0cc235da6a6c661032a356240cc0af0d161a2412a83f10cc2195c30685d91a9a356470488191b7617c46fd83fd1c09206607883f1007a1a2c346822b0392415439192410dda1c7436f881903e64b5421d812f073e05541e481431ae13536344868b07e2183432b80af05b203f420283fb1a9a35546ae8155065a37926aec6890d16183496a8dbd0be237f26aac40508020fc4345868d04aa1b84376881908760f246fa4d4d8bb235746af8d5502aa17c46a6822b25aa488c82a4daf81e245026d3cdf3088638026c7c6611ab13576344832d1aa115162199499086e03a40c085449aaf1a249524d5386f209826a4c0570d161a346ab4261887a35fc30a81638f5a1e7c21440af81f21a2c34486330cc202bc0b183f10cae1834130827d1b4a36acaf38da684c30984169cdab080a36b2130c3f10d5e0954138965b1be611bc6e18df707f60a846f796590be24f343758db51be21ccc0e6950c82c702bc33080bd0d161a3416982d904aa09846d58df3256209c402e81631ab23c9c842914084c302bc05e868d04c2363c6a48d53032a3e046b84d498d1601740ff80250d1a09c479383d1087602f416c825502c63e048a08d43007601e437487b51aba062c6a44d5d907e129c6ae8d9388e206c40934d8f8d1a36946a581951aca363602d814684c302bc345868d04fa369402b82611aaf0e1caff4261815e09f46d2805705b2355c05e868d1b52098403c803b028e3592130c4730dd21ed47968dac815f198416c803f04c209f46d584011aae01e494286e90f5e02bc377cd7f1b5102be13e8dab017a1a343da883f1b5e12443778435015e051c4c28d650316363a377c5410dde363a6abc6891b191bbe346818b1aca10c6029814684c30b64330803f073202f4357868d0c6611bc1308d591a96100413881631e4e01e437487b5107e357437784991afe355c21885411a92062c7c08d429aff10f4abc46ef9abe11e4a4c84a7087a355a130c0bd0d161a2416c82550dde0fc420083f70c1a195c6d58e091bf617641388dc705424f341308e008ddf00fc3448d7f1b5602fc377928500f236360aa92a49aff00fc346816300f21b840ca86ed1f0202fc6bb41638d1a05540b1932d2cc909861bc84432219049e34586b105b618cc4ef92f9012a4eb205ec68b0d120b6415e9051024e02f408e966b065a0c9c0aa82fb04c236b46be8d8f248a1c248e287b50dca3c7407c868b0d1a10142cb96552bee12b2130c12701f21a343458d7f04c2007401883cf096e1a2416c966b065a0fc421d832705f605540938113255e403c36f86e924a21ed40a78d890b2e12b26bfc12705b21a24b35832705f602f41968155023a03e49578d7f1b26360c92291c50dca1984b04900e9aff0b64344966b064e0bec1968155024e044c9578403201e1b7c37492510f6a053c15e86571afe363423c8f2ca55f0b64344966b064e0bec1968155017a04740938d9b2cd2362c957900eacd702f409380710d1a05cc0a156678cc2378a05ec2d90d1202f419696671bc902f60aa9667024e01c4345905102260b646d6803d1e5e0bec0b88d8b017a052c8e286e52cd201e407e86611c0959a60938031003a1a2c34683f1079e19846fa84011c0902f617d80c9017a06a47788ded061e36f2797c6891e5d599e093807105b2046c0b696658d120cb46b656638272280a7f5c0fd1fd5598608d8d6c824f007409388352c25585e08d8d66824f049c3308d3a9a7f34f408d8d24824f0b6416d801d2cc234cc69382fb0d1641446958155022600c4344868d024e0fc41e7860d0cae067c0a58d350bb2350438383f3243e34dc2f88d2d054a072410b412785b234cc17d82db003a59840aa8113024e04746938d29034a052c38487b51a7d34ce34483271a6534fe69f8101095a165c69e4d3f80620074345868d2c2d049e080868b20a234ac16d801d00621a3469f86571a8211e409387ad094e585e21d83d11a6a111c0598d22824f350469280310cfe19f412a9273032a348c13a8d2f0542072c12286151a7246d42a081269a7f349469f883f0f5e497cb0b5661a47e5972b2fd38126fe0a3ab2ec689065a34ca793c03300423c9aaf3c0572bcd596e357868b0d1a0f2402e846b070e0f3ab2cc49b08de354c6f793cd103210fc6f856578d1a05540a1832d02c635b2b2ac0fd201e55046d2565385421902b28d2310e0a593e00983da8a7706c429d8184ac9b59340de81bb15b5593650381c113f9592e0918180a6b304349ac4add95362b72b24c629168d591e08595d780a20212ad0c10b011114e622985392b4151be312946e91fb04e447e49838272575a46bc63513050a0e14188d6ac8b146c43e5643825e4aea4c1c56d078254b248ec6a30d4a24724bfd6431306153c4bf56438aa615644da4d9985ca3662b20c3bd0e7552be2128625295e14c2b1fc29f113958f612e82591ef93d8e1a89010889b0294226481190223d8a135c47b04d53c06937956690973c0442540db81ba036c000835aac77064417b5639a4de0f72b1bc4dd0a9558d6019803105dd58ce319913cac6304ec0b84fd38ada0f047e990b6ac5f1a843128561100558b6311940ea22722248c387f30cd6444a8a8d15125f1563e2ad855f182d) (q (ReplayFast.packedGroup 6 0x46603587230e4e49cc8e2815125060c0408c92f51dae025c98f81af260e3b340768ed1055a358c7694419a0aa4c7c766427981a6043415285df090610649b48d6907c63b7476c8375090e113c028827888331e4c3ca91c5243e4a0c109c0110425034e1f8841308323b6c76c8377090635a4069879300224ce2a44c41d28f7043498f8ecd28f308a4a36c6611da54d160278ecd04523b4c085806700a23b640108e111dca0a949a293ad8cc23b7a9a2cec9033e02240aa8ee102024d141ff859708f23b7424795391d964e6c252843b1cb6571c284539b8f5e1eac92f9516a68b11cc0498101082a1c940428ed926be00847088ee5263a3b3c03382a51dc23b242cb83ff033e468298ec4150be24b2c1f7530f8036026c0688edd010a107476f84151e023b6a976c06b021603b2973c1a105321f9a96ac1811d954ac6048829f24e14abe1c592e69e03413c0808f01254b1ebc07b8ee0a503195c772527b85260a5414b829b1da23b3cacf8ee4a4ab12642498ee31dba024c0d1927124de413cab352459da608bc081829b27020b34911c2571da1485e1b38ed4a2cf11e47725141a61e036420a80330be20fba886c0fd00f5421608184aaa09f0fe47704fc984ae4952405cd7b1d9e040c405926f0fba120c0348f270bb24e049b58ed1056e4dc47deced71f3306a47644f2787f6120c1f04f1d8c2a4b6439e880d2ca53bee8318ecc93c70a844f14393a8f20e4c26e84389dd35624758c30f1da9382e0488f989c130bec700ced11bd34b147654de7845208b47668e0f1af6499476f4d7b8bbe120c0818ee101ee0fe46bd87ae9bc3040c152822d1b970fec4024817889e51b2125c29700ce205c90b81c7039a09541258ed09b8f1f743d94dc3822206847a58ed69b4f3b249a692ec9b2708bc7664d8f86be3b5a6bdd26f07c135de1fe8ee09adf1aec7724d6d80421c0a6b4c5df06ee120c1f14d638396095c95a8d5f93e2552a6aec40d1c2135660768807263a3eba6aacd551d620fec8b34d5587e60fdc76143d18d420f426a8d47b1a9b5224a4685230a3a29c26a5c5972131352628d852119cd22de77d88b69a5f14149014d239b5636942238d4a984711dc7f549ab9356097412b8eec93573ba412c8fe48e6704e462e46c9825e04e450c43d18d461a946114127a6be3ef208ac1151f92110c76f4115888e10f476e40bf81fa413c6bf40bd827226aa057c0af017a1a3416c80bf05f634cc093811484fb16148cf411585b21a2405f82fb064e35b408d8f2e817f02f416c80bf022a09f4346958707a11196b308de484fb02fc08a80bd0d1a05bc093c04d028d045605782d902e6597205fc0bf017a1ac4344867d05b218cc196811502da049cb2f82458be2142a093c68d08610456330927b017e0b643448327022a35840cf830f1ade0cb40aa806d017a19f416d86330a12142c0a884950e02049c93981b11ac606346a18275009611946b481c72689045693d868905b20cb40aa80bf064e0c3c03682550236362c6a68ded00ca067c08a883b04ea09f439f87010e1237246d683f124e61ed404881cb053e091412180450d92366c1ba8d231c0a040441f87331b26382a691c659096e4f7c70686151c0502fe05780bf1a5a36f46d9927b2c2d0f46344832d07a102fe05f961281ef11d42cb83f9095502fe05f80af0cfe1a2434682d91a5e0cb41938155063603dc6938d23011a03cc0ca8d252736354469d86571a820a946a44d5180de19f485c850881ef02fc697927b0cc203da6a3c02107dd03de6a68d4701ee046c6b040f780ce09540cf811b1a86195c39c88351af635c401b82a5088e03da6a6cd5b032a35e26a3cd59032a35da697c0af0d5e19fc16d82d90c660c5c6998d51032a35b402680851bca4a6c209840f1bc611bc6ee8597088e2ef2232c06f012a1abc025873f081e00d41c684651cad20666d6811b1ac902fe05f8275015e19fc16c83171a8e34ca05fc81904ea195c05f8661015e1a2416c832d1a5e351e6a396129a5f05546938d2f1a7602440808d4988f243fa6a3c04b2c1d206632b8275015e19f46a0804b2c2102fe14e82a51b9502be16c8689015e0cb405f8071017a1a34218816c8e670244b1f454588f23faa057c0bf017a1a3416c80af29560f46b32811b1bc902be07c80af017e09d46e081cb00c605541e8822b1b66198432b806d1bc637a423c85450dbe403caa083f107f620646ee45458542024412a87330fce09140cd81a30c2a049c6f384911bc10f460aa80f9015e02fc01e80bd05b601dc37487b507a210ec2a28ddd1a9211746f08de308e6129c1f883fb1033579c6ef45458cc2195c6f18de908024a021e8c6af0cfa40640598ddd004219846f184010a8a35fc6f040bf815e00f416c88191a9a03f46ae80790dbe494405f8d510d120c9c17d8d751a8d02fe6a680fd103202bc01e8d5d00f21b84376807105b209548a080bf087610fc6aa83d105b2357440c82551a9a03f4057803d00f21b8437680bf0dbe494405e86890d1a0c9c17d81951abe051c02d8d831aeb067c0a84d5f9aba206412a8d4d01fa450421f843b015e00f403c86e10dda02fc05e86af0cfa35c46ba83870a890f46345868d1bba37841c383d100b605d26aac68d1aa9357616c86892cad35560a181952cc9353634482d91a9a055419696669a9b) (ReplayFast.packedGroup 6 0x66e17f8edf0336076476b81af03663b2497a8ee30e4a4a0c38483e18f6a20fa0ecc2ff1dbe04040ec8ec9031e3b3c17f8edf02020e3e151919884134a0476941d98bb2097c76d81d91c1e105412f8edb05fe3b7c0c78ecf01d203541f7928900420e141c78edd08ce020c049935f02aa3b248ab8ed7035e06cc765854b1dc614bc63e41d987c2063c76782a3041e082476b934d0b0a07621f0c5d904be3b6c07483e11aeb3d2476c43e1a69a0bfc76f818f1d9e019c0cd803f2a820f8436f820b24a21f9c005814b1d910f7e1f98ec084bf3b2477082ff1dbe0404a55815f031e3b3c6ba825f07bd0eb61808f2085ff063c76786611da60a5c07f82ff1c1e107406a83ad11ab055404443ad85fe383c20e818f1d9e450477188d51dd2023c0058ecb035e3b2476b83ad06023fe28a0cec903623b2c0d98ed7031e3b3c180922d1ff348a47fc48d58902235476d4ff99dae063c76782ff1c1e499476694791e413ba60c78ecf00ce066c98a91c51d92063c76783ad25ea06bc8ab8ed6875b066c94142ff85fe3b5c0d78ec925ea0eb46a2d1c510590eb617f8ed703663b8c9a68ec9035e4bd407c83ad1a8a3b6c46a8ecb011e063c767806703363ba498a48d5890a11f477288d51db93ba60c78ecf052e51b26a2c2ff1dae06bc765808f03663b8c764934d031e3b3c0cd84811f5251b21d6c3f1082e3b6401f8ff9075923561c68e1085ff3b249a682fe8eef195477242ff831e3b3c17f822d28d90bfe0c78ecf03360bfc07d946c8b0b489403e43e1a69a063c76780670336492c0478ecb035e0f8224fd37504a50f866d38ed687bf0c0476b425f833606bc12f8ec885fb03ecacc41d9835e57dc764418f87c23b240ec8ee5031e383c17e934d2af1063e7648725031d0e067588ed6831f063c17d81d91dca3b2406a80e707023b6c24f85d90442007c0198ee901090e060739141069317c411042fd9d920f840cd80e71c1e4d3407c8ee126ca4714372807d00ee0ff401e8edb1fb23b320ecd33901aa007c17e81d9247d0bf67078ec902ba49aa12fd2f5250507660c78d4302de0c340ec8347263907660b781551d92063c17d8d750e0e1ddc2868edb031e0c3c17d83e103b2075c9c093390bb2127c77241d983623b2c76b8ed1065e0d240e0857d1595063e1f0819b01aa039c6a28d43044a087cac490630bb2007c0e381db03b245047688ecd247e021476d815507e23b24b0881b303623b5c76592f5065e4a0c55787010e12063c46a858524e61e5c5638ac904860f7c266825f07020bf2b08c0e7043e450428643e19d92585cb088e0f269a0f82b0bc0d501ce087c00f961702aa48fc9a68e0eac2f039c11285f101ce08942f78edb01ce087c00f80d507c20214ac48ed10122066c772848305420fc4b0b5611acaa17642f785f11dca3b6c24f872582be3b8224fc48301aa1c9476c82fb2cae3b7c20e849f1dae584407f946cacaf120c1bb810107e658441ee8ed70f2606bc0d991c525ea5594771565581aa039c1108225003e00cc17d923f010a055477455ff89063b92774c725263a10747708ed91db63b7c6ba91c72ad50f8607383e1044a3b2476a830f2bfd0f8676485ef1dca17c476d84831c1e0f84073821f039e3b3476a8ee90bfe0c9a774ce0f1daa08bc76983672bfd0f8676d8ee50bb2066c17d81510e121e5c1f083e300e6003c009889d054e0a847748ed6a673039c990526b9c1e066c0e78ecd007a595499c8ed7035e3b2497a80f924d54ce60eb8ed11c1e073cb2a8ecd007a03e403b86e70e9e1b1c99c56559d9a08bc99c563fa75a3b4aabcc2fb2b123b44150809101ce087c0e78ecd003e08940cd80d52af202148a083f11db6120cb0bd6510202107476f55799c1e47342419578abff383c07c8ed70336039c03195ff05f6418cac482251d9a3b442f885ef045e3b6c7728ed309064ac4942900f07f64eb2affce0f01f23b5c0738d432bfe3b341178ed30cae3b9415396111db617c411093811da234bc0488ee3090a43fab08c19b054e120cb07c70521fe02440078ed107c617649c055ff9c1e03e407381cf1fb24dac76d85d90bde3b942418f4d25de3b62afbd1551d95571eacc8eccab3f56240488ed0ab0f196476955798be23b6a6b1c2a11dca0a5476985ef1ac53ba67748ed0891b0a641538ed31dca043c24692f2a5c317649705517ab123b42a55c0f70f6a1c22a46c4750f5e49bc82b449f856e04340cf919b010a3b6400f83770442176424f8150a6d30d1c1f753398cae3b4a95fcee508f2040c2ec82931d9201940d491991d9e0ac476892e926e146660d480650602449c9389257250e004410b51278016003489350f99dca120c242847f1db63b8c76e8583239d35be6588d190a2233e26b6c29504ae0b326b1c10b1c1e043c76f80ef01ae358c7678d6f1ada08827e7d225259135be077810b1c1e043c76f8d631d9e035c7e78edb1ade08827e7c10b1c1e043c76f80ef1d7535be077810b1c1e043c76f8d631d9e00cc0ae819f01b2350c1f783f11a5e3b848078ee30b2e1b7c3ec85749adb350c23a84771db634bc7714d63812205740cf829d0456473417f847708f23b5c6b78ee28e4f0a5412b90f92b35106623b92be84f3104476f411980de12540d98fcf260d034e152810d01a609e476d8489023210642ec8d6d2331)))) (q (q (ReplayFast.packedGroup 6 0x3fc12582d1001a3d843a642ff855a0acc7698ed101fe08b470542798be2054a0a7c15307d2053c12f84e10a1106ae76482791dae1c940d5427982a6049476483011d9e17d487c41ab8356383c23880230052063c13c80ed057643e213cc415021a097c76f84771dc506ae13c934d035509e60a985f10bda3b3c772822d08f258fa0d5c0c10196054c2ec8ec90702044c94191c52a7e0bfa0cdced7260e3b420a9c03102a60fbc13c803102a60fbc1f88ec9093604040d58ee30a8a383c9a6819b01960694765840d1db2550437487b5094e10ec72d81149ff300fc08080bf094e3b7421d8e5a833700c42a28e0f269a040476481132506066c8e284790dca3b94aa08d5d1db1151601881532a1906ae080803102a60fbc1f88ec900ca0e040d584770e4a4e6c41f419b8062054c1f783f11d920e04089934d250648c48e280032aa9054e7648381022611c424a848f09123b8c76e8edf0356024c0809231029f1c9476441259d920e04089812508e2125424784891dc63b7476f81ab01264c42092c01d02a6066c76f81252636383a092c1251da603fc018815307de17641c0934d029e4714ad582fe824b066c76f80230052063c092810f1ff243e20cdc03102a60fbc2ec8ec9070204040cd8ee31dc217cc7078545029e4d342028ed30e0e47148b3921f0dca3b3c03c8007042d17ce0af825e8a8b3b841c0814f0e0e47149a6921f080a1b9491290e31d9d066e080803102a60fbc2ec84e11d920e040898d43035611dc92b808f224e3b2c76781230be5054e0a991c50dca1514707819b1d9e459c76984111dbe4d34912c0ff2a8255bc76c5167805e063c09282ab2ab1066e2a28e0f02a647143728707243e0fc41c090e303363b4c06081248a8b054c38487b507e2104c2078edf1db23b842cb92250a8a3b4c092914122cd066e208840d269a066c76f50e3845a48b4003821082a73b240cf8152829f3b24089934d029d054e764811302a5049676480650702044c018812505560ab41548ecf1dae3b440d4809121c649c40808edf08220fbc2ec8e3b2452393a092cec90702044c01880230052063c6a180ed25da03bc707815d033e052c44e91c5011e000c3728ecb00f2048c09292f6aab320bc77285f50441553e17d8222aa1b10541f752f787e247026bad2f725be176401f8d74a643124476e45f38be61a1a1c0d50d052600bc10f950d26423b941538380a6435434149802f26415436767829d1da20a4c0178252a10b0fc42c884770f6a4212611c591184552ae031859108ee04043f387ab22fe489421d919f0a52033a1f3cd431a5e3b8c77085911dca075c7688033003e0f9c1f7956f07e23b640b191cf09ba480a0b1c47909363b7408a92250c2a0de40b143e79dca3b4406c848f07ce3b7430a9489010a383aa44c591080a49b4651547b83461062417c479090611fc76f8edb1dba026c4175479833e0bec07780d11da60ae40c7807102ba044476a830f1dae12341af834b0ee617bc942936b2b8d4ce60d4928500ca04049588ed10dbe002c3f382a31d9e17bc9c05301835205749488fcf25c304040ecc1d900f14a460d480650202000c0048005007a052c766870924be4dfc3cb85d9103a3b6c2fa8ee524d711e41539270a47f019c76880910dbe3ef43f3522d845a55626e1cedb07e23b84a46883e9b1f3b6476d837708ea01a404d83f10202063c24886571dca363c035810b25da4bcc97c82ad1d9e3b4476b85df034258e49584d8f8936107a2a2c7df0f2e3b642a2956b1db515161f885970202151477184770346129421d85738ae6467a2a2ced90b2e10546c78e0f1dca00fc0b485449b1f0fc42cb81010936125c03782bd082a17b47a48e0f02223b640b495410dca1ba438c87b5244a026c6e18f4b1b1e0712912c10109363b7408a84730949450624b818f055e4bb400d88349c67057c0338093034611dc2cb8101031e0a5c37e8e3324621f7cace8eca8ae714a42b94ff9855e4a421eec03f06ee120c1fa85d907ba1e5c37486611da603ec9a680789e4303e40b480788def1bdc774c1ab1d911bde1fd8101090601a41508091262a1bf48e287971dd21bdc2ef8ecf20a60bec764964f2ac91bde04882a1090601a408086f69dd301a408086fd0f2e4b824adc2a12a1916169c08ece8a973b84086848b04be3b6c035818f24ca3b342a58ed30e724c3c76c80ed25e60ddc1fa82af1d9e3b94a3d954e8a97466c932810d0916097c76d806b031e3b641bb83f50b0a3b7404d80ed24f603fc15e8ecd1d92067c32984831dca0ae415a8ecf1da20a1c114854a8ca71c141ed458584be3b6c76c83f524f603fc049847b1d92067cb28454b84ae2a7212fc25f00421c0c297c021106a3b4c93d80ff071a3b7404983851db23b7c233811508e63b842cb83ff094a256c3d58f570fcd097ea83825f05ff17c4767427d831e0a4c14d82fe84bf125476485052a0e063c6a1827d1dbe097c08085ed23823b94152953926023b2a17fd2ed1da5097e13e8edf08f2097a13ec0d304bf384477240d39d92067ca4480d2831f097c707818f07e20bfc76f80d51dc2575c1ff8ed884bf063c17f8edf03b31014770419baa823b620c7cee1031e3b3c17f8edf033611dc77181b31dae3b240d892f504be3b6c2398edd0202165c0af86530e121ed4256843b04f9) (q (ReplayFast.packedGroup 6 0x8ac766417f9db6053c76f827d02fe3b3c13d8ec882ff3b6c0a780d31c1e3b7c13c8edd25c61e3c3cf81ad031e0bfc9798ee5012e0a8430a842b1d9638540bf892e84fb09e476e8edb01a6383c76f83fb035a063c13e8ecf055623b417f92f30c0225d4772427d829e034c70792e30f1e49cc0e6829d1c2a195c7728fbd12b60ab4963427b88ea034c707810100c63b541b38ed71f7a0c0495892871c9d09e60d6818f01364bcc7678edf1db6034c70786571dca0a942a5822b1d9a09e416c8f5b23b909e60698e0f0cae3b9476f82a50a9608ac766865d1a8609cc76886f71dc609e435c827b03f648342ea846f293109e60698e0f054a152c1158ecd04e63b4437b8ee308ea04040a785391db24d347a64273855246f20d6cedb029e350c0d686b30d6e09cc32b86611dca3b7c13e8ecf0cf614bc2b98edd072609e4343457381a6383c08092e324de4a9213ec25508e2034c70782a50a9608ac76682711da21bdc0e6827c8a97034c70781011b9514beac4920f051d09ce0a786571dca034c70786611dbe0fec080951f08e2018c2978ecf04e63b3476a83671dae379c0d09589269a3b448079285256114be0698e0f07f611c41528ed506ce3b5c0d08e151dba1244771883f25d21eca139d2d726fd06b676d8d4304e6547c32e81ac84e7197412a814f08e2034c7078d430cae19847728edf0d7209cc13d8ed11d9a072c37b827d93c63b8c30a9320835b496c76a416387f644320a7d3ad035a195c772814f1d9e177c76d85d902c64a2476e847f00de034c707818f020209f415492f905be12541388ee31d9a08ac01e8ee1080a164479e910c84fb040432b8ee5029e3b3c2ef8edb0bb2058c9448edd01a6383c7688615038e3b641c295071dc6522477041c788fe10046a9416387e2053c76786571dca0a94208840d1dbe3b640e3818f00de4be476880d31c1e00fc76f81011dc2053c767847902c6026c07682ad269a48fc03c416382c63b7a0d6c14f1d9e17640c786570cc20b5416c8ee51dbe0a942ef8edb00de06b41f8840d1dc23b640e392f901da3b4404d81638b2e058a0e3c495091e3b8c76e809304bd06b6080818f105e034c7078063038e4a2424a8edd1dc6024c90b8ed7035a1bf440696532a523b4212fc40d1db23b841f880d31c1e3ba4a5541c780de03b401683ee829f4eb42ec93811da2063c32b8ee505420aac476814f1db6034c707847102021bdc77184911dba0df40698e0f26fe3b3401e82ab0442071c0318d431d92266cad4853f1d95053e15580d31c1e3d840a74119810a4b2c6a340d381a60464772825f1db610542978e1084bf097c769927b01a63b7c0808ec91dc211d40cf815f07f209f400796508233097c769927b01a63b7c0808ec9033e019423c81191db63b840af939b01ed09f60af83f9210904660698edf08f218ec12f8ed324f6040476484151daa09f4767854b0122024c0478ed11dba3b2c94485d923323b5c08c86bc8a971054764854b1dc617cc770454b81a63b7c08084791d92019412f8ed324f6067c37e87df1daa09f47678595095210ec2a585731db9152e12f8ed301a63b7c7648e331dc109f66a185f1263a27841a3425fa61e09f412f8ee484fb034c76f818f2282438c76d8f011db9097e39c8ed902164c3c0698edf0a96021446a80211dc2165c1ff827d1db6097c98e85a322cd09f60698edf1dc20ffc23c81011d92067c1ea8f0106ee194c13e850c8a971ce476c80d31dbe105476d8dc31e023b8c6c78edc84fb3b74248827c81a751b42a586551dca107408688d5010a008498e80d28a9749ec07f86551dca1074764810d11aa152c7718485033e3b6c381801f00a21c1476c8d6906ee3b3c1f185d92a9e583a8b3cae9268a3b3a871c493055e4bb2842c19f0ca5413e23a83f3268d35ee76d8ecf052e01a408084711af649547724ff99dca124c76e84991dc6413c1be809300d2040423881d71da20a540d192389ec33d8424b83e787ce0d227b0cf61031e23b2697c18f092a34bc1558f6111d934be24a8d431da634bc764934d244a1b7c928822304420bec15b815103523b5a7e5c4031dc13d86829810f1dbe37a676a8de785f60c3c76493011dad369e11680ff250a4d3403e47259db200fc202822d017e3b7437487b50dbe4944202822d024a123c9448f491db242147718ec9269a1c94941898525e91c9606581a51ff23b2a2c2cec90352369a1adc4831dc20a6c07f83fd06b63b4404885451d9e379c40245459dc20ff49248ed71d924d340d4965086b70a6c07f835b2702379c767438187fa100c76d919d1db1034e0698ece86b70ff44028584861b3ec476542ff857217bc47641ab870a35720a9c2ab02a5030670780c10356561a060c24b031e0304157930884970494015801b005a026c76e847b1db617b42089026835701b41258ece8183383c76981ab08e2063c076824b1d9e1aeca3c80c084f30c3476a40c19dae0d7c70781ab02ba030406690631d9a17bcacd82272445092e7e586bb1dad06ae15c82bb1d9e3f2c76b4125824a55c20a9ceb1043d053e2448ede824b3b240cf8ec9024a09e47678ed506023b5c0a78e0f0356054c2ec82fb0702063c17f824b1da60d9c1ad424b870203fc0d581530bb2053c707822d1c163b44764812506023b5c17d824b0a8a023c1ae8de88a8b) (ReplayFast.packedGroup 6 0x3b476b82b5257e058c76d80931dba123c7a441c7842a3b4404c819b1dbe058c76d806f029e063c0e3821907de4c1c0768ed7056a4afa10cc14f01ba3b3c14b80ff01a6383c031817f02c63b6c2478edd01261bf43ef84951dc6066c76f8e851dc108560cd8edf02fe058c76d814f01ba3b3c14b80d31c1e08b407f80630122382c9b892710bb21f7494281ad1db20e140e3928920423b743208ee4838f034c707814f01ba3b3c1f88da6835b00fc200910c83373d5c0d68edd0126058c76d848902fe01bc0a780dd1d9e0a5c0698e0f045a03fc0c782151c16071c0cd4215829e0374767829701fe06b476e809301a6383c0bf81631db612241168d750bb20e0477041c782fe053c06e8ecf052e034c707822d01fe0aa410a41ad82c63b6c0e385d901ba053c0d68ed702fe3b3c14b80ff23323b220d6c1631db6122403780d31c1e053c06e8ecf045a063c9838ed108224a242ec88171f0a3b64920803f0dbe3f2c916417f82fe06b476f41c788224a220bfc17f1dc6053c06e8ecf052e03fc0698e0f045a161476b81631db601bc23c84731dca3b7404d8f4a835b43e40bf8ee3029e0374767829701fe034c707822d0b0a3b5c0b18edb00de092c7a5417f829e0374767829701fe034c707822d0b0a3b5c0b18edb00de063c23b848508fa3b7c7728edd057649820b1c0d31c1e35dc0b18edf029e0374767829701a6383c11680ff100a1dda0b1c3d5029e0374767829701a6383c11680ff031e37846bd83fb08ea3b940b18ed101320ad40768ec9035a210c0bf41ad8352071c76b416381ba3b3c0698e0f029e378477283d51af6058c76b81ad1d92071e15d818f034a3b2c04b908701d906b606e8ecf012211d40698e0f07f6053c14b822d01fe05fe031935682c70374767809108ea034c70783fb029e0a5c11680ff00c63e649ab40dd81a6383c0a780ff02c60a4c15c8ee505623b440bf8edf01ba3b6c1fd82191d9a11e404885451da9037606e817f1dbe058c1588ed105723b94075814f01fe034c707956f0be23b6494481c71db903760b182b91dca053c0bf8edf05623b4404882b71dae0a4c06e80ff01a6383c1f882191d9a097c1f8847901fe034c70781ad039e01b40698e0f024a00dc01f80351db20ec40ff425f829e058c14982b11da205fc76f809104be3b6c139827884bf034c70785f104be34bc771427981a605fc1ea841e82ff058c1588ed105723b940a780ff01a6383c0bf83f104323b3476a8411082e3b6c7708ed907ba0d6a10cc03d045e01ec373874f1ad905fe6a1817f1db617c41458391293a278476a417f82fe086440b8edc8433058c1588ed105723b940bf8483029e086478e8ecc84e7034c707822f1d9a08660e792ee82ff034c7078ed907ee00fc0bf816305723b9424182b11da2024415b8ed70526053c10c822f1d9a0d6c76a421981fe034c70781ad9f324b7a0bfc16305723b9424182b1029e03fc0698e0f0bb208640d68edd102e3b6401f837707ee05fc7da41ad9dca3b4415e80d31c1e18540bf8aef07ee3b649778ecd050e095c555417f81a6383c1178ecd25de3b641ee8ee082c701b40a780ff01a6383c031818f02c63b7c9308edd012606b476d817f08f60df411786551d9a3b54772936b24920a6c2ec8ed71d9206a436941ad82c63b7c036818f091203b401685f108220a2a0bfc1631dbe01b40c7817f1dc6122cab480ed1da2195413c417f81a6383c6bb847b0126058c76f814f01fe034c70786551dca0a6c774830325be176401e936b1d99058e0a780d31c1e05fc76d8475035a17642f78ee5053609cc0b1822f1d9a202c321416381fe034c7078163006e002401f803d103a3b6476687950baa073c3a7921b03f909ce0698e0f0dbe1e3479341ad82fe3b6c0a782bd01a6383c0c7936b1d9a00f411781630dce1d3c92282211ff223b20bfc5f107ce17c40c7849711d9053e0698e0f1da605fca368edf029e3b3c15585f11ec1053ea368edf1da605fc037818f04f6053c23c84731dca3b74157809b01d9053e76992811da6053c0d68ed1053a51b476f810101a6383c031827d012249c49438e4f04f605fc037818f04e63b7404d80ed055a0bfe76b82a986023b22139ced3029e06b4768829d28da3b7c08080d31c1e018c139827d84f606b476881cd1daa3b4c0bf806f029e063c0658fbd055a0d9c076865705be026c77282551dba18544f1427b835a3b4414e80d31c1e51b476f81011da605fc0a7806308e2125424784971dc63b747728ee904e71854048889e835b034c70781ad1daa08ac766946d1dbe0404769817f00de018c0c792f904e6270c24a848f092e0d9c76c8ee31dba3b9476b840101260a940d08418835b51b476f81011da605fc037814f031e09ec97c81ad08e2125424784971d9a3b8c76e8ee501264154152921f055109eea368edf02023b4c0bf806f029e063c7688091053a3e14943921f04fa09ec0768471092a3b8c154cf511d9109ee768809b115e09ec76e427d9da2024408080d31c1e018c15782ad1dca3b5c7de926a84f717b413ccee50c2a22c20d6d46d1dbe3b4c0bf806f01a6383c0c792f91386123c76c8edd017f00fc20080be82ff19840d68edb029e034c707818f1dbe04041fd847504f23b74971926f0f5e05fc768809925e63b3c32b84a71dca4d7c152854b1386))) (q (ReplayFast.packedGroup 6 0x4aca199c61927720cca1adc33b0c66570a192d5cd271d0c3602988c28607014c05942ff998e18b45bb427183de09c417c42bb809e021a137c26f0b890ae635290b4856306cc90342a983de0b9493f429d8c62460a13ec6290c46331213dc623276109ce3369188843f09cc3478cfd043e481a13cc4d521d24f0c27d813d02760faca7a8e24843f09cc58482730d1e33f413d82790c421a441398bd106b20d5c4da88a1043e18ac3148b71197e57c44ef91eb1ab109ee139868f19fa574c13cc5f919f509ce10f926c84e33c442e3421f8c8a087a12fc639050e0a4435b925d08d5092e237846b070e10e210fc68f19fa1a3c3488bd30af640441ac89bb137e57cc10cc4c70b4508560188df884275784af2421185aa0882104c2d906d507666aa84011d71075e172862303e2577411e963b20f106b6171953683371354ae7418f8abe04e488784f682ff18b405285610f39058e133931305e5054e1dc8fd0824b18dc2eb40dd8eaa5182069c155028638b2066c45528b9032608e818881830de499540379aa23eca008c451016d002e00882fb01823b3c764800b01ba00dc9078ecd1ac6545a01bc0d3001600dc06e401181a6002c06e8011006f3b4c088829b0eed00460608ecf00163b2406e80c91dae00447688d631d9a073c0a9401181923b5c0608ecf00223b240698e0f02ba0374077812503ae3ec476592cd006e00f4766827103f1032606e810f1dbe030476780111d92034c707815d0016033406480ef054e4a4477280770dbe4ce47af414b82da0c92060c0c10015004600580111d9e030614b82a50411004600580cd01ba03440698e0f031e004476b8299091a3b4c76f8de902fd004600580cd02c5002e00581d91da6034c707822d00223b3a005c00b01a6076406e811101823b740a58edb1d92383c0d68ecf03361b7c9289241098a4a242ec82131059030676480d308fe11f4060419b835a3b3c76480d31c1e05740ec80dd02223b4c005814b1db603bc03b819b000a3b648ce85d91a8a56aa0d6c1ad01ba035c77d8ec901a6383c0ae81d91da606b406e80ef01ae063cacc86e70e9e084476886c70e4e3b5a108c6e70e9e076476980dd01de0b3412a8dfe80230764769800b01a6383c0088d9283b3002c06e80d7031e20bc94041ad8016052c76d80cb1d92037407780d31c1e0bec0d68ecf03b211e42398ee51dba0e340ae8d5d1db23f3caa041d99d9203740698e0f1dbe043c4128ed2835b0bec0658ec901ba03bc0698e0f00223b340d68edf021e3b4c0ae90592b3106b60a58edb01a6383c23b84791dc63b942fa8d2e82973b2406984750906120476f80c19dca03047714011839e037406b82211fb217bcaff8eda801700440058ecf0296058e7588ec901ba03bc06b80d31c1e08949088ecd045e3b4c08785f11dbe3aec76d414b9d92034c707815d02963b240d28ecb002204947d8414b8022002c767814b1d92037407780d31c1e018c9258005007a227476682fb0429052e092808f0619002e0698e0f269a002c06e80ef02963b4c0b1835d0dc6002c06e80ef01a6383c03b8f57000606b20b1c00b00223b240b1819f035b052c7698ec901a63ea470741639d92037407780d31c1e024404780c31da23b2c36292268297002c0088ec901ba03bc0698e0f033e489c76a82fb06ce052c048808f1c01052e76480dd033e03bc0698e0f00c63e92005c0111d92037407780d31c1e018c116822b1da63b3476a810f06ce3b7c0ae819f00161f9c36f814b000a48c2005cec9033e034c707815d0122023c704800a8297037407780d303b2383a008cec901ba03bc06c80d31c1e018c76b81a900223b4c0878edf02ba058c76783011de2052c766416380223b4c0b18ed702ff034c707920f1d9a00f406e8ec902ba043c76f81a901de018cac48ed125624a14970401182c6034c7078011045e08b40d68ecd039e3b3a008c0dd01de034c70780631d923b5c0d4817f24e24a1c92f82111d9e0c040e380111c7508460b180d31c1e084401e8ecd042b073c06e80d7043d08467648ed70352034c707806301ba03bc0bf934d2495066e0698e0f007e066a0bfc1631dae3b2406e80d70122000c0068ed102fe3b340e881ad03361b7c92081c720c63b3a0e3c301042106b606e80d701a6383c116821f1d9d066e06e80ef01a6383c9a6807682ff058c7648ed701a6383c117817f1d9e0c04440417fab3e058e76b8163011e3b2c092818f0301058e17d8ec90352037407780d31c1e018c938925f1d92034c7078125031e455496a414b80161f9c938889d0dbe4a1c00280112a8201e410b8ed907f617647a48eda801703740878edf1d9203bc0698e0f0122002c768814b1386471476c86e52a81053e2ca857481bb058c76d817f01ba12547748ee281bb066c76f81631db601bc0698e0f029e0374767822d01fe063c0d68ed7260e3b440e385d91f0a490436f8ee1269a4dca0e3c19b1dbe058c76d80d31c1e053c06e8ecf045a03fc770934d080a01f47a48724835b3e640bfc19b1dbe05fc0b18edb00de053c06e8ecf052e034c707822d01fe063c10a8ed1038e3b6401f8401035a4b7c36f8093001a490476e8211091e4c1c17f41c7842a3b4404c819b1dbe05fc0b18edb00de053c06e8ecf052e034c70780ff00c6063c1c281c724e2024c76e848f260e) (q (ReplayFast.packedGroup 6 0xce414f82410d961dcc0db834a893b0cec4b08139100a2e846fc864d18a605f47678c551df2589417286a50d623d84a768f51030e3e943f0849d0ed21db43b787d50d5614dc62d8611101217e47c2449d82fa24f449f82e52a960ce419f829f0f82166408081b7032a0d2c3b9877524be4c5441d849d08e63b9c62384551fbd3e963b387cf2a963e669e985329ec3169c62d8f610b663e163478c589ec31a948c788090ed21f4419c86130a6d3d4609281e3290d3be609c8f511df13d7e0978a469df30cec4b08c571df23d6e3118c5a9df3574c56b49618c9a3b3c0948df90d6e43a4946813912c207043528ce715fe389432949618c0e070435b812921d237e4767864d12c204e40be8cdc92c304e46fc864d1d9e1adc09490e9251a258477c833f05ca1a9466e86c10ae21a7446488210ece1f3c7af83389df3552c919876892c31adc09490e91bf23b3c32681c12c0a145c66e817d12c2204caa5876910462bfc0f7869919ce1a3c2fc8ce892c3070435b81291eb643a476796050a2e37e43268cdd02fa26744b0833f2b921afc0c2819506be05b439f8ef90216201a7afc5350c2633aa7adc1c102523b3c35b8139025e43a45384df98d6e04a487481391bf1201609c86b7025243a44028df99d9e0cec35b8df91e793d5e2d692a29e7b04a409c90e917e12016767864d06762014b1286a50d2204a434a86b71e7a43a462281390d32208462d88030c46181c62b4f3d82723b3c326833b100a1adc79e4f518d6e516a79ec1291e7a43a462d4f3d825258943528691216a1a5c41087cf0ece0ba479e818b067e589419c861321d2314c7a6c6c10ae214d279ec6911e9a1a5a402c341100a3cf27a6c80510413cf641091f8900b1d9c4024f3b85d20bd4793c75b105647e2769ced32021388e0b6934092b717e44ad416582d205940af8e229e3b02541434f118c52194a780c0310042051a77dc66923253b5600c802300d63b52778c2e113d53b964f58ee529e93bae61f862318853ba610f92a08f37541c3cd4ee5870a4f0a770c17d1dc13b8e3098c5a9dc3530494c4edf8abe05f426691e72b213b76aa68b8c9db71a541934ed98c32319c3998eca972704e45c94ed780ba175499e4ed5828e05c2769c57b26913b4607893c49d9f1adc9cc4ecd82723b2e88792088f2303cc3c84a63825e298a764c2e321d23b1609492a09d73477c75c4ebba4060c6a75cc7332531029e07980a68dfb137437e4eb78c162fb2758cc49073a30f2757c1bb14e13ab6b2591e303013a161728e5183de331a727c55f02724e4a71dc55f2c5538ce81c902d1fae20947284e2d9a32070463c4d6fa176188c6b74e2599ce188c6754e1594e6188c53b4e0f8742063a705c6950c193826abd8c469c0345ac6364dff827204bc51c4df98382305a6f4c6072721379e09c8c1897f72fdc3118bfa9bc331440e08cce85470a8c14f90c09b9743a46e1d3cb1ad91b5e14a86d69b4f32ac4e18c9e9b2710743314d8f938633c26bdc40d0a1935de33f8685093d35d62c59336891b12342a44d6d827604f401a41c78546071a271c19f259103de08080f6885f10bc27142698c4e09a2481c55f120535a623d8ec49ac7130c2d143df88ea0f7a280c56d0a01357607895949aab0b6497f446382b6118a4f1c63313c512f62b584bc9aa70234ac64d45821257f26a1c6332a1d23ae1f988ea9a5f18cc87d4cc78c4650325b0c55716c1331631394b497a718ac83c49e3867654524f0c623266113be2a884ee939b0baca2949c38abe4ffa4dec40b1d7d26ee02c91fa935705ac9ac499b80ae0e1c22a83cc83b307646aa83fd07f20fd475741d983b2266c20183ff1d6d266e8af84051d5907660ec916092eb432c8a4495b870a491a494c559074a144c4de43b18a26133440d93890faa0ec429848ed8cee0cd246ac5f3052122c62c185651fba4f3449446f38b061bca457c6932a91227e3229060913b161c7d748818c660b642f995149087156c3db4235841608d2417c1770a9120b63cb904e843704f41df84fe8423481418e82110631078610d81e0903b15540be949a902f16cc85b46038d16180a405c341100b062cac847df8a323efa3e3c5a90c5246e4132479d8d1a4a7a216c0ad085907660ec916c84130cec1044795827227323c7c1f1256d1dde2e28f110da51ce611491ca810302042a347278b76094a392c62d2c35125e24b89ab1dd51c0e26b86fd8aee142237bd635068d1b8e7ee961d03564962369c2e505ed0c5618a8317056e56a2363cff102ba39ba362c4d521d213ec02d83cd070a142a33dc5a9080e15b4094873b073209c2336c72d0465194e0f783ec8c9b160c78343ed8f721aac3f7875b07d9190631581f10fd647fc1f6c3ed0b89186662e94bd149517d6ae98ac28be707ec0ff8633258117be2ac944a8b0b11d475d457385ca53722a5d5332b92201a2a2c5ef2829150e2bf85398c9a1af227bc68f24fd12360c081870362150a060c47f018111c6238848d15ed125e04e89ab1fc6098c7fd448f813a096432f448da6f611c41ce8aea88e33cec9bd4441827204bc53a442b8abe40d220cc46f0ace10e423343e78902164c1ed87c70a490cbe9a486c0829b03fc1af832f02990f762088ebe876310f4220824684d7024c13541cd839a44b412143938f6e19b42e143818242) (ReplayFast.packedGroup 6 0x145c2898b4c946b198c35e810d083a53ca4e6d63d001525868e39342927b2ae45608513156920ee0f884f6901f35a497d9566900b18ac16181eb04dd1f463e88cd50c5a2e123e8c62b0c522d8a3bacb8b170a189c68e46eb83de50648a140e5842a0392369c1e3252909962d482648d9715c48c9457586ae2f52095d193084a509a053cecf0256193405386d30d9615d4616944d0d6e1bac9bc8cec8dd734040be84e52a761d443e687651009029e053857583821b4a053c64d1d9e1ac435b86cb10764a343698255014e33f460e8b0919ba54ec3a8875d13962f44a5e81bb14f5029e35886b71076029c60b8c2902722b2c2ba8605184d15d62d482710742182c60240a782fa029c6748575025e29c4a5e8bc72aa21da457f8761139515d649e8bc7297a3aba053c17d099a04e4a9d81b50ea21d643e687110f862694299890309ea11f42218043014e15d43ec86ea8da71b2c0958ecf0c9a0cec35b86b10d6a58943ba8bf518be31bc635817d1076315409c86d318d21824a9d8139099a1d443ac87cd0e221f0c4d2890309ea108404e839908da3ac2369c5a915b607bc36987570fde182c2e383a118791dd6326833b0d9604ac35b86b10eea319c6318bf31076314c09c87d118c22b642d481ef0da61d5c3f7860b0b8e0e8461d47d18eea193419d812b0c0a319a3bac12b0fa20cec3ba8c5d0d6e203cb2086cb0939203e09587d1067631d4365877518ba203c314936118a1203e19d812b0fa21dd462e86a30d960cec0958c770b5213545fe82e51d9e1934b1286b70f6e4fdca1d47d18d621adc19d86cb0eea20ec3518ecf0c9a589456b860518ae3d6c32947c183de52b23bac33b0eea14443e08eb70f8b05f4a9d8593298e1d423e0c33b02562ff40be84e50e661bc4aa5833f0f82203c75c87d08eeb0cec326812b09ca1adc4b0877502aa52f476c8bfc8eeb27343e2875b02724a643ba49cd827248224b0cecd1e7a3b744a7d3d1241120ee4a794bd09aa1cec285958129d220ea4a7c4d521d21cec2859581042a20ee20695068fc3182c30287e09067181448247e189aa1cec28586c5076651f2125c6b70d6a092a3b9c1b103091bc63b4876d0f7e1f549048593101d1b2e19d812b0bfe1b2c5fe864d18ce05f417286a51d9e513437888310eca1f82378cc790c4617e463a46cb9d9e04ac2ff883b10661dcc767812b0c9a17fc0e088a113b634040be893d17be1b2c378493da3e647dcaa848338ee63b3c095864d0bfe5134419883b838230b2419d2990ea21f343b2880502fa07046804805aa96070419f8d01290252523b9cecf025617fc35b8129027207048748cec8de306ecae846cb8d6e1ac413c449d89aa1272309c3851aea0fba24ec4fb088b4f0c378958082570a7c36582e50256193494c87510f9a1d9422292a10cd2087c2aa817d1f320cd2222d2990eb60eee415917c853f0a7c0e083ba853f0eec36582e50d4a04ac767864d0676589414f91b727e63bac2228f5b18ad111609586cb25321d443b28ecf0c9a0cecb1282e50d4a46dc35b86b10e7643a47a293cb1e7611143098c61129e06f40be8a4f066a0cfc24e46138c52188c6274445974a18a45cf429f9d9e193419d962507761b2c17286a502561adc8db829f09aa5904ae78c370c4a310a14fd3f325321d443b287cd05ca1a948db8c5302fa0a7a1ddc7731d9e1b2c095864d25321d6c41583bb02fa32542fe93e919f90eee1dd812b0d960b943268ee8877704ac36592990ea21d941728335067e41ac3ac87110f9a1dcc3528ecf0aaa46dc0cc809d0c260eec2228f4c8c271b042b885350c26328a1ddc12b0d964a643a8876505ca0cd419f87cd1d9e1adcb2083bb196a1334a4a43bb8d6e0eec419842128d64a823b9c6cb05ca1a940958ecf0c9a1dcc64f8cfb0aaa05f494c91b70ea21d643e687650e220cd40cc833f0d8215c42998535099a11146738f4519911dce767833b0ee638043b986290d521b2c172812b1d9e193412a92990eae1d443ac875b0e5e1d94388882b27d2201467e817d162a06ec19a819903de0d7c6d78236900b04ac36592990ea21d94767864d100a05f43008c94900b0b943f0c86506691dce36582e50256193493192a10aaa087a365c12b1d9e1934b1386cb183a1a8c91586cb1d9e1dcc613862318551dce3b984d51d9e1b2cae78c0f0c4a30aa3b9cecf02561b2c3269627182e21f4a7e86010c0e30a46138acb23b24fa2365c1c10d961934767962702560cec9f98bf08de30e14a8346cb8c9a3b3cb13812b06761adc35881c117e61a8c36587730de22e323b9c64d1d9e589c09586b10d6e0cec0e08bf30d461b2c95d890d12121dcc5fc868f270a3bc40de8a3521d204ec09e898917f51dce35886b706760704486890909aa27343b98775837a28d23b9c4d521d24f0c6b6838509f51b2e486890909aa148428e90e909f628d45f683991e8a59041d78bef17ee35b431493d9299e2fe44e68b8c8b33097c331449d827a13549e18ee5070a1a0c75d8d6c8697006cad2412b82521adc8748ef91d9e193419d89612c4a37e417286a50d2a04e4629817d025631142fe8c590d1e1a6441087670f9e550c14fd54b06720cfc7718f4c82570cec4b0813918b637e44b08ecf0c9a0cec09c8c5518a612742678669100a41b40be812b026a24f449f82e52a96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35545a3439b98fa13346408bff049218349e38571190a188c40e4017992216ac212895f12c618a431d8855285a0e6c1d388010fda1fe495b85e10bc607241d884d1002e1e5c1ed848102fa1f4a1d8c55304922144a5743318662325c64494d30aba509464d43318492154c198862907623244649842510361f542fd8c8f278e15c42988669254d0ec63a393c70ae218a498c93c70ae2154c1248cb1076252ec651485d8c764e5a3a3c3a50c52154c3a382492bf632b242ac4251d7117ee124942a8663154c2fd8249191a32ac2668ca90c4a1094a3791930ae24f1c653868f0b5a0cc44f445fb980e30346018c01074a15743148c0b084a4e242fd939690a320242b882e9108e2eb2426c3a50e8f109498c94a11d7119e61d2855d284917ee31d85fa8c130cfc19a45fba4da53f228ac2492bf512d60f881390eed0dce19d83728603324ca6a8caa855315e435e42498d4a1a8460541ad93863012071c5552935038631891aa81a71a8c8c840198bf60062037c377075101b61718ec480d7078c8ae4019803222cc00c93cb2a8a23dc44b884d0abe5912013c6311581009634881ac8033009c012815500320ca449c4027804e01bc036850b0d0a038a012c01910ba4f2caa24019a796551400c84b510ee4f2c43080e12af5006625a815513ae4f2c00c854d1142009448b89ad0a4223dc3a940258a2a04cc9f989311d96271200cd3cb0031008e1148d2c80334cfc013806d0046006403580d3028223dc180835120c2009418d82a90cfe0da41244301a102009a069c02700da0c7480b896680d715c403580230032535c4eb80d3067e0c04430885510a23b7c4334301804600640a088e881a7008c00c814100da01ac19488f701a63d647c483011f55009600c80250c1207e2154c06d00d60aa433c8e29045238aa33cc22b045e3e1a304c027067600640128f730cf1171e09792a0855301b40358f791c4e08b47be41719f0e38ac1158f7c81c70d4418d40618aca462a013c17100c2038c03582a91cd6171c0138e9685530aa4071822d004e223a154c06127ba0aa214fce3f045238f20b8c025053e006444281fe80c30a7c154806102e201ac01287470c1205923a3c0270552038c036806b2b5e05a40af8fed045238fa304cfcd0c120cb2013c88b053e1984303929b0e8e15ac013488b8552222c0e188a0911f0aa4071806d111e058484d822b219d223e0368fe504563fba154c2a900c2182c42e48858c120aa2163d2410dbe48b2160c47507b50aa6030832d02e1038e07188b30c1653c214fc06110ba06ec44540e382e21a54196806191fe223c0b8894b0642018445988a511564fa434785a9103e221435282e50f06132c4b34061858212d44a581710642387c16380250032252c47f81ff00c2222c071806f00da4fa4347882b0efe0aa49e1896709ba267c34289b706361a8c2a8833f254e520c36c8621119e0af414f825305110aa6163868f05510b1e47f888f02e2252c19089dd13de0b1c41091ff2286249a2e3c06d00d608bc1148e7a8553252c1608171064201bc03585a903de243c2e385c5073218a420f84b713220aa4488490f8fe61fbc3ad882722864fa449844b58e8e12d247fc60705810b1e037869d0a1a4f0c2bd82c7134523e631292a6911f180416042c78a262282160c061111e23fc0f7896d0bf2252c0b883212652018444788ff111601b403589710d1e0b0418582c70db208bc1148e70858f05c4030894b05820c2c1909329111e25c49f488270ff61a3c47f81e902aa038c03580250d7e18ec32b932704a616b42f19087045208ac4dc8e53039a3902160c94b00da0b0419f831a858305c44a5832126520184447888b12e24fa441387fb10421d9c34788ff03de25b4345815500da01ac36c82c7058208bc47c82291c7e067c4a886870996018448782e524ee25ca4a8c2fb00c2169c2f184831b8e552c48748ff82e2252c190932900c2223c47f85f912da58a49db897291ff0184994806f12e24fa441091ff05f24f0c47f494b80c225444a589770bf74cfc2bd85fa9db31a8ca4949578732496225ac4b512ad3b5631c829092af13044ab49298c5224a24abc607004d2546992817092973b6c0b8d39d02e2252c9e58860929701ac0b9417180d6252c094817109ca23da180c06d067e0c0418c88509297469c9ce84e512963b5443b494ba67e554c2bd88a0927301ac0b98e4310b924267478f691d2d222e49c860112a23b644ab86071116252c27b82e512113b761178e7a9db3182c49c47478ad24a6a0ebc7e90fe61d943a3875b03ad19de3478691157919be1598d768c8f191c30642f58cde0bd4338867724393b3e35490229d9b1fec951471f8e3e0c2275dc3592b91152e2a595330d7d3ae6444926728593abe026808490233abc4084eb7831a062c0054eb18c2a4482757c19503163bca749c6b106e5380612b8f0e9bf302340498f029b8f023c934453d8a7a1244a824daf983a371c321c4790536190a6b6c5690a0531aea4e917498a735b427f4c478122024c88d4c1d88f212aa5fec04f03fd2fee2ff87e097f3118480c4bef80aa07fa5d2c4c70cc506760cf819d1fb5046620a931d0be200cc08c80d70441071e0d483011e46071a5c5c0991d252b6e8458f1704b242622e3c5a903de171a560c68d26a91e6e3cd91ae94f7) (ReplayFast.packedGroup 6 0x15349e0486584922d2c26b94ce902724c440945f581c617d441dc35111b917d62fa8335049225b40be855510d620c43b29591067e481ca05824917062d42409c2e9169a07c441d8865102521ae124886b164120ee5a6883b194125b607185f5002e1a34aad854d02fa0924418876512cf552c445c33f25a517d62fa83348ec30b8c27b4335866a1d845a7862719511d8600b80e3066a188419d8ac112ed0cd6603896f01c6005c12488b3193e0cd45a7855b10621d943b0888b192e135c4a58565299e2eca4a5c847063a22742c487d52b89222e0be95dd19511d8664f855b14b6252cb21433585ca005c346824906b60cec16c955b192e15340be88310eca0cd419f836e81c7038c2ceccab002e22cc2ce86210c5618a45aa8971190d16766068249194a156c355875b22862bc2198c55b254d038e00b80e3187e259cae98ad281c7005c4b980e30c420cc44be8760866318844b8874681c725cc00b833101c61a3419e896d049215fc44181f103822d32071c33112e6005c3468249067a1c0c14e8939100620849f485f5110607c45a580e316a10cc64b98017066216722fdc399025244fa2cec5fb0c66167405395c28b3b0924401882127d215fcae98aed0492038c573457f83823012198c01712e61c0c19889390b3a0e9e2bf83a68663092440188210d561d6c9f485f52606005c38185690d1a09247b8850309961a1426d953506620cfc8ca82bd0b3e16941d38581098e35149b7834b10aa222a4bec33d158125de6408625195125ce45981c1193d25c60538ac08663092490386c118120cc464c49678c56259c0538b3a92db15348f7891692cf18843148ac1186d258e19f90f492bf1fa43fa93e0912f135444b49518fa613f24a5ccab26a2327a49cc5550ac231f22fdc55b0bf524c60bb8fc09253156c5d849278ab6301248bc5610ab631fa445c88b050d24462c580ec921f2bac5618aef11ff0b9466248fd99022eaca078c8491ef296c512962d14bd23b647688f7087e10f479948f7a28a111c79b48ed9e724534221914681b70d4406d886091d3162c29c48e5a3fa0d8a467cca31ca22ba2466d4e9079922cea9e80168d8716041b782dd0d85152eaf8854a8d871f5440386c2816f041c05b401980322e2a455c01918d5229600c8c52914300644dd4279803209e21c0c019070116e600c85b8912f0064709454b8032152a447c01924c1222e00c92ae910b00646ac4877803253fa439c0191311219e00c95c0840300641004861803254ca403c019100d217600c94f490ab006498348518032277a426c0191e95207600c90b88fab00648ee40ed803203b201ac01900691f4e00c917a8f8b200c3db882123be23f22a3c5792afa40342a340178c9a005a3b0c62b2c911d1e314862319091cde31c91c88bf7574c57445e18b06211a2aec639269514c6410842da3fe55320d6c55d074a24a43338669119a21ca00bc1ad085a1a7c00b8c8d15ca2eb4b168c90802f178400b81ad085a1a7c29887368bc3178460045318bfe14c45d78ae72c5a326a298c39b0bf61d1c26682490a62328409c87c51d951d1e57494a9276a27fa39bcc971e9e0e6c76587c5193d17ee5d88d99276a28922f0c1ad085a09246038c03158617fc2668c090bc21a7c5c745e183de16a4171941723e110b62168c01191a0b9457281ef198e3242216c1ad049210b494685e10bf61cdc64b8ae703de220c3118c9a8e6f1cdc61e8d99297a291a39bc1c1037652f452c45fb835a10b494685e10bfe17ec378cc3b038232522fdc4cd0bf630fc6208b9d187a04e417285a90d2605f4378833527a623922fdc17d0bf655443b48679a3be55322fdc1c1176117866038ac303de4edc60545318b520ba4349820b11ca528480d451583823282216c1ad0d12005c318856b0d7254d419e859d074f006442984bb0c6216044ef8663085a201a0d6c3a7035a32246008c8d19262d240be81f105ca13dc4098865191d0e9e00b83a70032246caf8854b097e442c1d8c6450c19038e2aa88310eca05f49e392070ae20cfc47680e2874f005c0d68c390736070464541ad876206b46d383a7193a270c64a43a7874e14543118530874f15442f08623074d178e12995b905661afa2f0c2491c9d14c69298d6e8a2b57c42668249103a15c49e394ea896b18ac3118b5287630e6c00b43a7a3c232c20d6cc0d002e06b41cdc56b27310cc62b8881c802f0cc42988017190a31f45ff8c7b190216ac311839b17560c7c1a88209096a2d1a1cdc551099a0e6c2ff8c8287370b9431185ab0492145434983a70c761afc19f83b0802f0cc4298839b191230046468c910aa616ac2f0884720c217fc2b8863b191e52bc33480168bc32b94b168bac8a2b16b428a45318a6231f45ff8c7b1902321457186230aa209243db91df228514c6198839b1912323464885e11872109431485530bc652f452b85310af6070c64545e3980230e41248bad0f6e1d844e58ae48bc317fc647453190ba1af228ac2e90d26202439b880128110e6e198839b0a2a19e464d4515874a18a42ae884d0a2a17fc656439b992e13341cd93c70ae2464c654439b992e13342ae8ca7195216b41cd86cb0d790e6e2128625049225f2198c331073631ea1d8c5ab049220243b483a70c2a20521d3c24910121e0c40087e927c21f8c11c823d03c6)) (q (ReplayFast.packedGroup 6 0x1a844648c8b03b6139c55c436380d604bc3a98b8c83b716ac31181ef287904b634894010db208a4a424117ac5e2b52035c11700d61a4434b88270ff620848ff91f30bf204b43e084410b5a4a8c31d926c825b47fc3e088a92a9a280a092c0a70f3901ae03581252c9a17e44f741258d221a5c41091ff0a5a51841b1406b80d618bc3488697104e1fec34a832b0bf204b40a18fb3088259342d6820b2546436c31d8223044e414c0ed8287024a3514331412d8bf204b4b2689ef8d221a5c41387fb13de16b410592a311b62d42096c6910d2e20848ff86a123e604a47e988a9025a18945244b3d8c4a2a7a527d053282a198a422c2bd0cae21141b049fd844a505415b86be922308b464146d58c66035c16d8d7705111b3e4288288822f1a4434b882123fe045c367890523e51b3e3488697104247fc8f981291cc235ba08bc1170d9d1706348869710421fac444862323fe1a842e044e78ab6232208bc6910d2e20843f587e311121ffc311881f0eba1d9c8ff86a1216a500c27381168d9f1a4434b882123fe1fac36a86cf0fc51b564548a4e8d9f07bc296d1f3025e27f2295c6270c4a2cf2273c6230d36207c350869105c6139c85a412d825a29321b1d1f3025e284a08bc049236616ac350869105c647cc0f383632aee0dec08b86d10d9e4b0c36a852b0a5a50b4834955105424ad22c6c58d12211c7638e81f29b33496451548e58c4e586a2e0d3c10a9a45741cc85c111c935be9b1906518d1307618e95c493bb16cc4ee44b58c6212d20d6c51303590e9e2bc83a68207040c60e42738cca09ca66bc0c519ad053e23b814e99570404655458581f21612070c4bb01c135662be85a2885f159c2174501811e37e226cc4d90a011ce614b873890eb1a8443a4d498d1a09e26a1c06324950986239826084d701a4135426f8c5609ba696c33b1a8509ee350827a84e71a9c139448f857a123a66bc0c3224d331e07f92e6829f068c0a74cb3852a3f22656c553295d32ae23a8f4091071a944414ca994f653ba5b0c62316c129eea7b8a7b0a3a2d9a653c6330f3926462bd95728f0715845364325864a10cc07490671321139e2d5918709ce1e0a650c55b19d52f162af85551789155e5e4855717b1327e9e08bd8992f156c5944c938a3a148cae84c918ab61584666458b8d7e162c4304b3b8ac22cea516ca2d0a2614845144c8f8aaa32ca646c55f27f1322e2ad8bd899132f649ff8bc8990b33c44e18d1094d315845344c83852e4f52640c58d0d7931ee348868f17c131ae9f68d1098a7131416e8c4180fe044261ecef51ec92b3e35286a1159d268e2af89a28d871aec3614a2d945a146c5e34c3b97b6144c5e549b79a9226da61cc55b0ac22ef2605c55f145130262af855b178d301e2b0855b15e930060818dae97ff2ffc595862316592ffe313862b17c52fbea628b690c4e33c25f6c55f0ac22eea4ffc55f13fd2ece3138af8975b15846254b8f8ab6157c6734b8b8abe04e4a0d4b53864a48625a3cb8b168e18945a94b8b8c4e18b46424b838c722b025a8d39f29092d3e084828c912f1a3444b4b3b8aaa330225ed0110af612f44304b378c4e42324f4c9e905112bae35286a1166d2b9e884831a95a7041c1814a8590e6527252dc4e128fd291e1ab89998c961afa47ec23d2bba266430d41b983724f3447e44af895e16824ffc56115e527be0dd81c1150927a69fd828c93bf21744f549dd8b6a1e6a4ebc4bf096203b24e2d1db260916061ac85810d8126ee314862319ad26e68ed94ec936f2a0c2898a72935b158c35c41fd806600840fe49a38ac232da459c6a51165267e26a850e93233acc248832589ae15941924881867622024c4c17d28dd25f61ab80ec92ef0a9c14d912892e71a142874971814e0a3a4b7c56d124e13f427d83b31b85249e2b684d90fa6370c1e185028e8f249c3a38ca892db0a245f7828c926302bc91a49278e8e1894640490f908e126483048fd8aee141a47bc5551dc1233e2ac8557196d22ce3508c2e90cb0d3c07647e187d24f0a0a0c11d02811f068ff85f5a3ea39822e4c75d290915462a884cd29864a622cec33b004d15fe8ff953a8a2b188c9f5449f8472355219ac1392541005e19a85150d3e005a072c0e52931005e326849f066a145400b93b50bfe1f842a6856d0b3a23dc5ae88fd0b9222cc2bf85f510ca1f02459cc07169e325c432c0a502fa22b22e4c017066a17fc3f0856d0b922eca24fc515026e005c346863306760b6426a854b01ae127c6aa883b851a07545f74813a6ea09423e0ce8516a516764878a9c8a2b005c19a85150b3915fe5c78c0b2c5a2b0a28ac5ff2a7a1454a5e857f0bfe245c3e0881303820b94467481398822b4c61b8f5f0b5207bc31487768f8309245ff8f11158514562ff85150aff15b43f045158bfe54f43a3857f0a2a16a42e482e90f82204a2bfc57f17d9204e56981c115d1145628a8c408beb2b9c7428c9a8b932e3c5d58bb5156218a4375459d92e630fa19ac3350b3912d616e91ea866b0cd42e484b501c60cd42e480170676009c3a345c981c620ec2fa88b3066a038c00b82491262249c409855b0b922e0c432482f884220ba432cb4b0aca21922e4c249175e2c8426b85650b91204e64a88131761249e1248c03171e249c26b8565299d24c600b868d04920d6caad8baf10d7) (q (ReplayFast.packedGroup 6 0x79c178d54d22e1079e3488699104247fc3f5882309aa486489f84fd07324f041c994b282eb05d408b869105c64a8409481391cc2316a0bac11718da1a540f38c4f0d2201ac34c82e313864a844138c5b02521e648ad913f18860e6428e84a108120c9c0388174853b19cc27a41e7822e313c63981170c52158434882e325424a9c094813928e2486462d4117853a045c0f3819b05e20e6c21686910d32207c3ae85f903822ccc5bd89cb154910b6348869910421d9c35086271f86563c9e042f1822e0a7434886991042079c216819b014e18c40e0839b0d221a64415877f10421d9c1788c16851f026404a828e8a631cfc73741e7822e0e6c0f342f18a564fd20f3c117053a1a4434c882123fe134c0f3954d05e114ae0f18e5485e31a849e081c11c49079e0f38b8e853b045c14e852b0336181c1cd8695188a38ec35086910d2e20848ff8ec711610a7608b80a70a561a2c14e852b022e066c34a86910bf2171c17885310d2e181c62242f18d22316456b86990b5a0bc22e3c63b0d7e0cfc2e385c98d224f8a2e3c69118b22b5c34c820b0b92207a295c117073614ac71d86a10d221a6495388210c4647fc3c1452b822e134e2b689ee822f045c1bfc37f09a513a63198f6689a754d4a5d90110af6134c9a4899126d253e21bfc4c11ab23b4a178cecd104d045e08b86a10d2201ac0aa86991042209c40f91ff0ff60bc49fe84e92782189472a91f3008a17e4aa6837e85e31a4434c881f0eba20848ff86a100d6055426a84fd2782188c31282f1199226041718e5523e60b9c1928045197e2bd42fc81e5199616b4a0b820b099e3dfa178c1c1286e045c350869105e214ac47c8c488a571a8428e92a70c4a312c3038c3685e350dc350869105e113a63488699104247fc350852b27da4f040f391f309d2339a295c6a10a2650bc9e081e7119d045e08b852b0d421a442e393fd2af628a22e3c69b104247fc350869109aa13f485a85c18382523a27ec54d23ea13f2295c6910a561a8403581550b824ff485a86250d36207c41387fb104247fc3488e5523e601142fc957b06ff0b8c3ae86a112f62bcc65c895705ce07942d694170bca0dfc7bf45c18d2a14ac193806b0d22029c35083250b8242d431b80a70d3620848ff8e5523e6078c0949511229e183c8a986570522395c0ba45c18a9a0f4a295c1170d2214ac35093fd124e42d2295c69b10421d9c8ff86a10b8250d48f9935b1016289208bd437022e14ac350935a822f50dc2e386370d421a4434a86971042209c3fd90b50c4a457419381171c12078c19295110bf2453c626860f0c224a8a192d21924b20edc19245c78d22171a514d491254d28963118625182119beadc866f0d7d25fe862897e942f1a64509d62f104127e674e8ea30c2a39fa4abccb904162bca493d57b285d239646b961f124e573a458d54d167d1e0eaa68c568beb1a8447245c78d2e2084a1b86a1100658bc9f842f18c464a9a035c06b05e2171c51985230a3614845db8bcd17ba3d142b48f5d0fc22f04b20839917ce4f645f145c785e201ac2e385f514ee537c2898a870e5315eca0e45f58d220bc42e38699104247fc03585f50d221a6441087eb10462a1c28e8a5f1e8a1ca43038a8c8e5329b43148a6d0f063b641c9895714fd0bc603582f10e5222c44fc8a2f1452145c3038a2493f31ca4178806b116228a45168c0b284a0e941cd8a2691630bc439486a100d622c40cd8a270c4a15844fc92a691630bc4394806b145e22c44fcc68f146254f464987e1144924e61cc94249163188c3509187254e0e642aa8d988e530bc4035851b0e5206ec5d0472980d6148429182f10e5254f40cd86a1176230e45de862511611ca603585210a460bc4a9e86a117b22ec439486230a9a22c6953868f0fc22f6a436d21924b204a41cc91128e532f645d886230fc21cec4368bda85e31a8434882f10e52171c4588699104224e431392a70abe1d9c7e18a3892731a4434c882123fe553450c48b18b8e1ca4525855f05e2284c313886b8d22501a394c2f10d221a8439489390d3220840cd89f9278222c443549f98c4e189450b49398e520bc43488699104247fc49c91f5080d24e634886a116ba4f0434c882114d2461c1cc925910d758bc2aa8a648e530bc434886a100d6148c290872910d615a40cd9641168e1c0c49c92a690d71a4434c88210d42066ca47886b2c5e31fa435c86b2c811ca63488699104247fc2fa89f900d50bc62e38a490f822934348869910561dfc410876723fe39548f981e303ce241431b954d014e4fd451c41e78d221a6441091ff23e63954022881f0eba0b8cabb87ff0d42188c2d591b3230e079cadb93c10e520b9c2aa82f0949b1a449f18a4a9493171c348806b0d3220848ff8a491a9a55343508a710ab64f043038e1494931a4434c88210d4229244f7854d0ada4f0431281c114cd29268ff8a4d23e658bc28e81291ebe054c52447c18d221a643e088208b8f1a442e349f98a421a844f7854d0ada4fb49e045c785c6171a4f7c6911d9101ae03589ef146606ec5d349ef80d600945288a0d0d221a5c40f875d104247fc521834102591e7667881db16090d8e8ff81db83de5002035c06b06c61a7441091ff2c5e289c0ed8a2f2af628a42b683c10bf247f4518927705ca288a0edc1db13f10d8e0dd83628a5b) (ReplayFast.packedGroup 6 0x2f52543ca2d254d146e28d8a3c94ff07ac9d04a719a26070463a4a6d8aaa157c57e4a6b816e1cd433142b985722cca534cced074a333a533c55b16fd034e26680d284df16a41374a658ac23362180c8c1060128965128d1c94a31a943508c34949b463410186be9497354437d41af830a06bc0d886c087030e04284437f991a157c1bf8820949327347bd4a338af653aa518c667274128be2af855516c928b63478691187528a6a238b52944f32c4643842519392896618823d170916969ac85a4885b33e42168c1a872f1a141cb49f9abda57ac85d49ef89060f6a4efd623051123064ef89ef19e521ee0be8ce48ec71d8c43d88c093df0e741d08cd493bf0e7c1d08cbc9397238411e8934932306f40dd8c6e8427084c549497b9512070452949758aaa156c65f495d8c5e175a4abc3470a1524f604d809511da2572493cce7073a3322472c39f074232d22a3c547040d233e1fb90b08b7316e42fb469b944e082c53545798d3615e22d0c5a1119e100c202912e919f3a541ff8e8e8b43168474b46118c2243c2093ceff1ede002a08ac115024e3eea458ce27045238a2442c031079d21fe2738b1290ef13ec35985d69037206c507851d140d206e291851f163120460b7903c8f83407c8098e4c8f3b3a5c89d83fb22691e6621a949f1f5d1e0e31785b70bad1846408822b187913d627a86108e2b076400b46d79cea0fd4739469b8d3639e420190ea8d3710141ff8e728c23452c7d18ea08c1f183c8808e6b045a426a307d0cf1dba41f22edce6b217a0fec85945c78bb608ac20090ae8b83016c1e745af8baa076203bc29700ed1686898913a8af339ec876840121f9158e07987148aaf0d4c44245478a8e08b44fc4547a2063ac489142d18a8e39ea03bc0fb045a0b4496780768a8f43b41fb90f28a5b399473483f31cc5071607c81c489fb100c1fe8eb5045e42aa211c975084645bc74f44f589ea3a7c1fc8e9a89eb0ff47d044d3821a02221cbc683072d10b611e8b6e884721fc1f98e98846f1cb411b440990e6277a1d3c4bb074e16821bfd62f191d0aa62b08b56810316042b185790552020424984330a8e00c40c043618aaa33f2095d2dd0b7221da071c22f1a8501ae03580e31732038c0358ba703822f7208bc5172af5038e1bf812b022e038c0358c090782156c92c855517a104b646b8fd3216e04ec09e88728257045c354806b0d2a04ac09685570683574c49e412d8ab6322c2aa886d17a104ae354852c822f045c095806b025a2f1c34a8de92af50bc64e18b24825b01ac09581c113862e8208bc12b00d61a8434a812d022e188c329893c825b04ac03586a10d3a20844018623191104ae071819b01c601ac095812d17b250941cc8e2e825b14747a280168257038c350869d104247fc4648623080e04a49c640e380d630e407186a100d604ac178812d0c4a01ac953868f0bf230ea19ac2e5277d04ae03580e305e20cd40958bbd0a3a456c5d5412ba4321a84312881b254e48ac3d4866922b644fc1cc812b17a21094a10946e82571a84312881b0f5214740958bae866b1a84094922b0c4a2ef428e860717550bc603586a1119218945cf81c11779038e0358c3901c504b65dd85131779045ea0f8bc881c701ac350811711920bc435087b710461a643478695025a038a178c6a1022e1ee43f7851d193e536c5de412d8d4218045f086531579045e3118625177d01ae08b8e5500d607a434882e3254204b40f3c139160904b61718691254204a4730812c80d7045c171869100d64a84094812d0272079a096c1170d221a6441091ff2802078c17192a1025204b41788c911fa6553465042f1822e01ac09686910d32208c17192a1025220843d291ff2802078c19a83410b823f4c1784341822e01ac348869905c64a84094882123fe4f041a0946106c20e4eaa68b0486c31a4408b8699104247fc03582e3254204a49e0834128c21a8c58782e30d225164950434196fa52dc4e1921916d90cd65a28c6d1386156c62d8fd3189e3cc476c80a518ca159403091330732540c621412d8d221a6441091ff00d6045c17192a1025204b419a954d1cc233c219ac2e30d224a840948699104247fcae5954d03cf39845b6412d822e01ac1718691254204a434c882123fe04b40f3954d080e33c20f3d5cb16fa270c2038b6c825b045c035812d16ba079a096c117025a31ca0bac6991042208c3f58392825b045c03595cb168901ae0ba8255022e1a4403582e3081216fc47283352542379c348869910561dfc40f875d10421d9c8ff8e5505c64a84022834122ee0d8409686d6866b01ac08b81750812239417186910669102608b82e302ea1a4434c92a1104247fc26981390f390cd619a8c5a864b1a949e041758d2205d434c881f0eba20848ff8117064a1024aa68b05279204b2204c7c1064b05d408b86910d3220848ff832505e10e0e39f8290864b045c19284f519990c96204806b022e39540f186910d3220848ff91f3025218dc216913f07320c9402282e3103e1d740aa82e709ea274c6518cff0bf22c5c68a81e504163dfc2d783d7099e108c1c144f5838205d2216c3bd0bae1a0427f4409822e05d40f38409022e1a4434c882123fe334c0ed8af888131a4434c88210ece029c72a81e310561dfc31093f50c5230ba0f3c6910d3220848ff91f30252)))) (q (q (ReplayFast.packedGroup 6 0x307238dd43516ba22cc95386ab0cd61a3c3ad946717011b3e17380db286a1b3c1bf8acd064a2aea367c2e7286a1b3c3488bbf165656cc5cb862d11051b3e1738b5d286a4a9c58786a516691aa68c38821103e0e6448f46a79a7a375c1178dac8bdf31ac6c789c3285d179e885863b0a2909ce1398a31254d17265ae95d289870e7c00b444d9cbe0fdc850440983b62f521ebc8e5124d0f1e2618c4086ff2f4457b436dac6a3c92184c42312790c1e2f8897285cf17e401242b980a62f82012c60703c2009211acc4f038233320f6c60703d902e626a88a480db1a9403640258172029c01286370d1608d475d95f107a615bc26e93a705532af436742358172029c1e58637004a291c75d926d04a634bc4ef80950152201a0f9c6a903e502e630380b9046a1934128c56f067a0f4a11ad5351465086634c837f254d07ce8f09490837f23bc5be8e648173181c01290610cae1a5401280b9037e07cc2fc81e083e730746a841ed89aa0edca3f41e5878e0edc20441e189aa56049e1950713ba0edc43b4135826a523a05cc0b9004a195c83040b98bf202e20e5c2eb03c102e60e580b9004a0d44997849c8397009418e80b903960d441b741cb8d6e03d626a90e9042a51fa05cc1e5004a57140df8025063a0d741e5825101ea291c830928f04761cd405c82210042183c70881d915ca270c57440f582863c64364800b1f063e7c7d381cb052a03d4167874b24e61d4c95a41bf9ec60092039c35106d9009601285f9037e522c0398bed17762f3435088f880e701ac039802503cb0f2c69641b791165212039c5f9004a06fca45807313fe2ecc1544073837e0094a48807310d62c12039c607004a17e40df80732922522c34a81b7161e32a20dbc025079606dc035407380d601cc6aa823913c6395c19d85f9004a06fca45869710421ffc1e582230c5e1a2c0f281ed0d42189427381f316062bfc2d689ad0c3a109457e41f385b2088c30741ed85b2183c57941e585b2183c58240738bf200940df948b03ca158434b88212922208c03941e595e625dc5ab41bf804a17245f681bf0a2e181c12487c5175618945db41bf804a17245f691e0836f49b432580db04a6355206dc57b202257c410c80da835304e44e1922b0d422f72039c7b7274601b63508c18804b181c012404582160a42012c02500d654f434a80450bf2278c6aa82d90e7e5624745832900e601b40d4851d17562ed45db8a1327d106a65de85e7142e2f72036c69100da05b2039c04500d600944f18d5505b21cfcac4860e808b01cc2fc86770d3220840d4851d008a1a9a0d4cae32c5e2bba022c06b004a01cc2fc86770d3220848ff82e7115250048f9804505c6207c3ae82550b7e06dc969833f290a0c1c0e481f322b21c6a039d53d15722bd43488699104258bc58b402580e654f401285f9035214745a38b20835317e403980252a7a523c5904073aa7a00942fc8677180e1a6441080730a3a092454e407398921c944014025837e0094591869d104258bc59640258d221a5c41081bf00d6009431782b91662156457593c0804b06fc22680252a7a523c5a385f90d221a5c41091ff280207940f686a905c6207c3ae88290fca209c39782bd0bde22fc5af820b046a22a41739485061201cc1eb82a7035255fc91841bf889a25dca9e869d037e208431691ff189525de348930d28c111362fc86770d2e20842268a9f2c5e2aaa226c5f90cee1a5c410844d0d4f2accb178abe889b54f42fc86770d2e208435391ff23e604a43d28c07156230dc35186a50d422cf41cc8725158a128422647258d4a2b2a012d53d0e4a17e4012897716432c8458786650d1e1a4461c8c3c961f1a6441091ff28c2519c61c8671254d25de035862f004a25dc34e882105722c3c598c55b2746139c59886a32b862d62587c02512ee0ae42ac802512ee2bac46442b98bf254f45ad85e70ac20ae24bbc0250e4a54f40df45e78d1e1a445ed41bf8d3a48045874025804a2d1ca9e851d291d04d628e8b46804b1c945a3869d104247fc62688290fca207c3ae86a90bf254f4a4785ef117e2d7c591868f04160b8c71c9401004a0b9c09a94850612079419f81a907ae25dcabf81bf24610f5e105881f0eba209c3fd85e707ae3dfa2f7c69d10521f942fc86250bde15c45c38b2d0d3a207c3ae820b28ea5212626c62d28c2312ea7d8b90976749f4a304b2197661474124891727822c825d9cb2916b615843488e39278204a4351921916e12c3e0f49461187244aa392d53d0bf219dc6038725254e1a8c33886a1254204a490c8b0e967b018458747258bf219dc34c88212a7a1a9e62486a7167a2aaa353c6a70e4a2eca624d50b15492a765748a9d0e4a2b8a558c8c927822ae428e8ab0988b0cec3014c438c6e0a4261ed3c117b614745da4c3ba5723b4261bc249122e2322617c1e91ca93046aa68b20981715349cc4be784c63d1a5f1c56124852f864ef830301ae094a5eac6290c562c8a5e8c6290c562a7a57bcaa70c5a2bda5d3d3332516119a5cfc56723dd2d4632b8b5092fb0d644be4b8f830614225c6cafb014a2ab25bec8ef1cea08a47484b53941206f45894b518caa04444034b4599aa341c2128d1c92bf257c3f141a783aa069a59fc2e9296121d611e937711b621d256ac5212a252a1e54388c8957b4dd42f14a8986a6) (q (ReplayFast.packedGroup 6 0x249494c4ac785862b160f48269262653ea2edc5db157f575420283f91cc92ace72e8ab1a12a0ff484d41f583ee07d401a4aaf941e3ffc4fd4aa981f201f254fc6c10b06527a54ec5f90c0e4a224e7c43d1afe0de44e74a9b852e08a47e2473983921ce41149606952f2a6c56e81e9168529fe20d952e94b744a4872822d1d5528ce6858bd704162c42518c5052381263e345898e945b288411e8a44942f14140ea4a1393ba517a4f0c473087a45fa37dc407203111a601f80f900f1059e0b3846902c23d520b2c1650df527360af900520123bb46c2900293973a2488b83f72229262627e898907ea3a3a4ddcf2527bd01163198044934756248298286910b0074442455f8abe280a022d333008a02223a4c0d70e911f4e3e984fe931f18d48c1498996fa42524c3d0f112be0fec42549839e6a38641fb8f3290cf1964433444d889a427a4bbc2ed23c500967e9802492eb578c5104481a1aa120486e4973939627d24afceb71e0a3dd249ed509294a1afa093c12705060fd442543ab887a0eaa02fc05f0bad249e34586810b6a0c5642e831491fb18dc2db81f50bad23be10a902e84f309e49bc48e583aa1c922aec5670ab923763ea8c1c917f275c235412d825a0b9a459c4d70d1a50cca32487380ba00d202fc05f10e522a64eb94c890fb0ed41e2885c90ef12ec12545ef839e17ba435c1ef163920be09c8cf89053156c58c47e582722c1a3e2c13916dd1e06056811080e70cec039476183de07c4555474b801627341318f968e8f07c40f789f689b3085426c44379e4a10da39ac6a50d42290a397d0ab215a0fec2964725a6ea277a38dc56112e91c0e2aa8a04863341841a8920506324e54a5f850a80df580403746cb8132025414646c382e63abc0b746a99e8a15b424e466f86b2275a2f7d4a526fe198a2f3c42107323ae22c3c01b005a0f3ca96453981323c7228dc23913c113b602883ce89cf0ca421144c38b0e14e21c9c2b9114109ee13d8dfc857300cc8b442a995aa146c60b40db83f6036a0f3c62b14fd06a60d4806a83bf029c5c141a983be06a4346856d0e6e0aa40ef81a90ada079c31195cb05721a4464b87248573079c15495cb0352188c35082b906622cca1a0c82f20d10ae62d586230d521a62154d53d0353079c31186a1055206a434883312c5a0ae457f41a98552079c31186a10d2a30240d48bc70682139a0d4c62303510bc619d863905b212dc2f342a983be0e9c15442b98d22188c35093c11c7213b48c342a983ce188c35082a92b960ae434882e30662260c5b342b985e22ca2154c39b03bd079e0ef82b90c72079c2b6868d2391079e0f38393055220821c9c69d0d3254c43008a2c85530ae40f381df23fe0aa40ed839283cf2e643488e551c7207bc0f342b9ab962cb4a318e5485530cec5ee89c317062f32139c781267508662aa855b16e1077e040806d03c623cc3118e55178106e6314806d03c609ca040c06d03c6515a036c08105ce01b466986a10d86077c66489c3196e50d44c3821909aa1a343108b5d014e06e210cd2a709ce1a3c28e8cd10fc2005a0efc06d05ce077c4d187031675077e361808105ce01b42c08987148e54d4076953d196e077c261801681030ae4040821905520b9c03694350382344435095810c9a4a9c2b88efb19f50aa603682e71cc21c0c094866e84330ae4040806d05ce1894a9e81c11a2106e6af88ebb05510206040806d05ce268c34a81b9190a1a8446492a70f8a27e4334868f19de19341f48cdf0d9614320dcc06d05ce17ba040c0db00d601b417389a30e3606e4a5982191062199c3fa87c5010233c238dc06d05ce268c3128cf103be1ca43a342b98572036c173806d175a31ccac085710c4a1a843268c611df64a9a15cc0db05ce01b45d682b917ed17ee053833c8573315c09c887d2a76145c3ad8c3f105618049f48c70846b0ae487d406d8e5e1c6c03695d3180e17ea036c6230e5e01b406d82348e5f54f438d472582ea53342e4471b80da1c6c9fe87250d42188ca1288c92ba617242758af28e4b32ec4e18ccc8e37302c361806d05ce1c6cae985c902722bca38dc6231976263c523858103be54d400b80ed098715ec6b1406d8ac21c6c2b086292ba605d41d284c300da2b1c953942b0cd22c14581916513122bf2040c6690b1e020410f84252812464a38dc6290bf705d42fd85c88d87036c035417582ea199c33293b28ae70e7c2b946779cae406420f466f9676172691586650ce24a82261c5bf09850e9e2b583a68983077433744098062296a0e5c5bb03950dfe31388fc81cb12440724325820251ea130c37904c109ee1fb8df483bf145c8f040db81b6077c108c35125a5077e06d8d5513c61a54173821106fe301c0ef8239064a18ec322827b159e19dc9c18af886ff036c6aa823903be07bc1bf863b0c8a257cae9862913761d845e041df8d2a036c6aa82e704220dfc32586452b7235dc63d81df05ce22cca1a92a713d617ba1bfc9e3064b246c88581090a95084648d833b04221914361941d0c19084648d82d90c66442c5d284b30982218446e40db85ce084419280db113e2d742e48c07159e572ca158aa8864b036c10882e708120dfc603832488131024ae94325ab962a641928a968d9f0b8c1728aae881310247938bd484230b9c06d86cf06a2227c38d8b530422) (ReplayFast.packedGroup 6 0xa6c3dd8ff0838b018c66382d48197436c0678e6f06b63c7c0b4804121b2165c08390c7085e0d3c23486e50dd21c643da810321be0e3406581c506be1aec868436b88e6435a1adc0cf1cde00e486d842f069e010486c85971e421ba43da818d20620dac869835b087610fc255435b869e010486c80ef01aa06542528f8908e60d6a1b5c0cf1cde436c01c834f1e421ba43da804121b2165c21780d513c206541b540cfa1b610bc1a7804121b203bc06a81051e3e165c25490d3088e06540c68f892062033c0648273a1ae14a42398273084d12a625490d5085e03646d98385081e28c2254c1051e3e436c217804121b212e486984a9087610fc86b8387149206d2254c04121b2436c2178cab0f5a1e7c0828f1f032a3e2406a84a9031a14a4299c0c9206112e60828f1f00824364223948d195512ae7ea90d6895303540ca8d6906d511b62ea8e8a885f43741a7804121b220fc3d587d9029d0e361a7804121b203bc255437f8356434a1a7c34f0082436486d84051cde042c86383f921aa0ffc86981ab21be0a6c23c8597020a3c7c04680ef01aa3fc4032819f0952065421f836b9f120d6e06790d6869f010486c90db07fe434c1fc90d503561af21a2c40307fa434c164c1ab21a9033e0c69031023a1772020c0410caa437a020d0db019e434c08790c705360434737806302123c7c01c808d01de100c79086df0082437424281a30fcd010608681091e3e033c8698e6f0072100c7908041036b063481840418dbe043c863829b021a39bc03181091e3e0234077834501de043c08681091e3e033c869804101a236cc241847f21aa435c1c68e5b097206549448f890a0a17a498288a080831b9c3a786e10dda4a14863829b1cde018c7459073032a01041318f890886063416490d7206206d408e8efd130a121486e40cf821e431c14d810d1cde018c0848f1f0072023407780cf21aa120c86d83fd1e421b7c1a2c7e70683067c7f84313832a3e22067c40b070a467408790c70536043473781091e3e00e40468db321b605a40678ff1062611fc86b844f149240c40c585f9288a3e22189c19f070a03bc0688d430f763a2c0898a1710e5033e0868e6f21b6043c863829b00c6042478f808d01de035486e8593090a068c067818d0a522e3c81842e98d7a433435f42d58f563cb215ac77d20b909a613488930e810a76ae98aca847b291c07642098c9a4a320bdc139025e295a0bcc12f140505360ac8c3a814b3edc7bb8f831f4e05347cf40a1814a345c05081c118ed02969e480a4824b18cc09240a5814a33dc61981790ea221220bcc7652a9605dc0be8d0b09ae55f2052cc332a761d443b2954b02ee05f43858d0a814330cc052817b0c6e0cec0508be902f233dcae18d0b02fa259c3b491df23e604a43038193888a44fa0bcc0a117d202940bd86370d16472419d820905d204e4aa687570ea21d643d387650e22064c68589ad0ace345c66c817902ee160c68f86072c6e18946578421073a4f3a0c9c0a117d202940bd954d0eb21c443a887650f9a04e431b868b06760824174825513da05f4266855102f22694299954b0332068c23e83450f2105ee68d8d1f02f621ac31185ab2bbe1dda0bdcd1b014a0d6c685817d12ce02845f4876923be076c58e40a5971230cc0528d1b11fe347a052c0a519b205ec04e8631053a15b41e0846f097e27cc2a5417b853a029466c817b0336346a0bdc29d014a33646198b8901422fa40bd8d0b02fa347c11e8b3f12a62f4a0bdcb890c5615b40bd8d1e814b02943528c32814b2e2431680a51a2e156c3aa8b890142064c5f4429d9712347c31386a1014a345c05095df17d2156c883426b8f860a72052c6fd1a160e6c66c8c33171202940508be902fa4e642b48cf7120609ac387426d8c5a1eda135d1df0327518458e417b971208f417184d70b565364a1d876910020d0459f40a19866028466c817b171218b453286a50eaa05ec5c48c3305ca2cea0bdc17b03230c749c5417b98660b940508a6519b22a4c09792990ea21d643b2871102f205dc0be8d0b0e1606f468b41798c122cf2050c2d5163a1adc35a8c331a3e08445c4823d0c4e0d440c982b5158a07a4a7d8acd057e0b1488c87570ea216ac2d8817702fa05e40bd87430ffa1d9468d8d0b04da186c303842f06fe027405081910842541c236826b203a0f147b58f9a85ab30cc68f821117120d440c98b1d05aa2b342d5898f1a350b561088b8906a2347c68b8b5318660dac58e82bd158908262ad85551a2e26b468541939a3e18ec0c98b890412442c25d8b531a2d064e6198627047a064c0f48b1c8327220c88c929503264c5a15acd1f186627cc11c82b5067e0d3c1a68203102a275c3b4876b2216477c3fe863b25324f8409495df0946346a15ac63125562d0c16a82b50cc612ec68b8b5306d60c4c10486b110252d4e18e81bd15252d0e969824e967b066405292d317112ceea338b1c8f23010c3c844f382663b3c2794b35920a06a45314b318c0a005a596d0fd227608b47614b2982722f3a591c55115a12c8601d8fea94931504aba46f38ace1bca3a5c74b14912c3e00f95a695f3024473b4af7a822283a575d44f163607a45c24adda26e240a56ac1b310a92b3e3559179254d1c7e171820b0e3e5182118c20b28c20b0c1184acd8c4e420a492c627047a))) (q (ReplayFast.packedGroup 6 0x436c020804d07e2100c0ee404d8012010c03e9031019239bc0268f5d028d03260388173019501f603e90db0026435400490d30086163c14c80410b460324737817300721b943e4852509ca050a064c04d2b0501f604b80650026435400490d30086010424a81b1130a14fc06480ed21ae052429482930126050c0b9819f009a021420990d908e6040437a4039807e3c82009c043002600247ae40139fe2004c02080391e3e484c31c83d50012434c02182991b6614342bb857d014e03242cd90310686436201cc0130086002404e80e080273fc400990d708f601041818f1f0012434c22190db07ea0a64760880f0f2614a48e29343252640c2009c04106063c7c1ea8ff1002612040c695d92061004e86d800921a60fd4021858f05323b043c991c50f924d0c293903100da04747c040098026436400490d521b6466c73783fd002643648cd8e6f1a8a3c7c02d82991aba1b7c37292510f9200e42728147023a0a547f84039a1b6010c2c782990a49004e00490d521b60a6423a83f900721eac7f8819f002500e600490d501ee436a004c00906b639ba004c0430012436425d919d00b6256a004c0091e3e00e40d290db0086163c14c807d087610fc86b919f1fd611dc2bb90dc80fb0a6486d84051aba1ba43da80f10086163c252847708e6437486b89850369002686d82990082484c1818d4508aa10ec86c90d708e60d6c73780fd080a0dac3d787ad250a1e7c807807900fa41cc00492ad04ee10a40d5854686b7016c020840f0109069614c8041022604747f89031034a0d6c78f840d25061c243da836b2bae39ba1b5cd4521b2010418190db0086163c07e840504e50d6e08e81b48593436424491c084e710ec22a836b0949053e86f829b218d010e13980430082053c2288302829f053c7378043083a0b220a7cf1f029e434c1648043082243541bb83f10532357436f878d0caa27bc86f4273a1ae053c869804305920fc4208841d21b64354737803f2ace1e5c3748f20838b10ec2218e571e3d053e02184170591010e86c90db0b2e010a0a0c40d21a9010e0a790d321b6436416483f10532010c20790d51fe211d40cf80130f5603da009c78d24a20f6c0099282808743640a090dd029e434c02d90db05920fc473781c51e3e05cc02141c582020a64020809524260c0c21d845521ae024c23984a50f5e1eb4942879f1e42403c004907308524ab413b8207218e21340e290d0828315c40a790d31af60b22021c043028206d20a7d0db21b20b241f8827321ba11dc2c8814f02021f6c3d88325094909ce7f890d921b6165c08082c907e20c941ad9031023a06c44c2827303110d6e86c83250592436c2cb810107e20d3e14c93430e121ed4256434392c20f7a192c0410876111c1818f1e85ab25944bc851312d50b2686d8043234e354402086c283bb3abc737406f8c1a198423640438532077486c90db008601bc16482d502e6296216ac1dd21b2165c86d42c980860104757406f80820ffc20290d31cde016c042404383ba0b2486a8f4507e2436c86c84e5053201041818f1f0086434c20d8e6f1e1a1f242cb852480870f7c021844700dd0b267a283f121b2139414c8041082a103473790d324b200fcafc919f06061b8486b88ed0f0e0b220eec04105aa0774869832521ae0de41a18ebf29e6437486a84e50532436c1fa83e68687077419290d707e2434c1bc84e505321cec05a8f1f0086110c1d487850f161e3437495671aba43542098e6e864b436c16a8041090e13240ee92592a0a467c27d80b51e3e43541f890d30532107432a8e6f21be357424186df0f1a415a0eec41705aa01044de90d521b6016c14c94a30e92223c86b88c31e3e07740428e6e85ab01046d9843b1c5e11741dc805b09f2116c1e08f1f1582029c9a9808520e60a647378661218e3a2c1318c3a85930de41d44295a68640c20eec3fd06fa11ec4388d5c819f4eac1c940cb827e014c1a1404185923c7c08286c705923c7c0828e6f020e431c06790dd008243641a781dd2182032c13b8e8b15520f8437441dd80c6024414a83248197032c06b81dd04990b260ca8f89059203540c6853285930b2481882d50687063478f42d5819e032c1648eb32062062c7c4811f08610b2606580d52c95033e065804121b2033c8698299059239bcafc86df0dd249443da90db1fe24d0c81881230b2e27844c290d68593041478f81951f120634753903085330d6c86d40cf80824364067847908ea0b2486f40cfa1b6033c16a8e6f02d20a6216ac0cb0d0a0d3c02090d90216431c2cb850b070a103ca8385d90d76300486f4299819e39bc7f8804121b20a6438487b51e590a6606593431cce40c2067d0d1019e39bc085837121b6033c737810b218e0d7c14c81a105aa3c7c1a7804121b2165c1a1835b82be3fc21a1c08d0ac6251c49b83c710b1033e0d082d51e3e02341a7804121b203bc031803921b6033c79086df24a21f9c1a193651fe10b561a7804121b203bc08281071cde431c1af81a121b6033c00181c4819f165c0b487171e41032e02090d9085e0d6c78f80cb21a6033c6d9847908ea11cc86f90d521ae141422a89d4819f436c0678e6f02d2010486c85971fd6033c737804121b20b5486f837f21aa16147f8437f81960dfa16ac0050006436c0678e6f06b63c7c0b48107218e) (q (ReplayFast.packedGroup 6 0x44f2025c04d0096339a026caff03de08249db8cea80971814676804d178e1a440258b6700ca18840348ce70d16305c0418e551c721a640f188210ece202c62a91c90ace33740be849f20d5020e0348ce7009a2f1c676807d8a560b9a034cced0352013660b806919d6013462a8ced133a01943108e250c4a32d452385f90d7e33a419f83590d1e1b644eb942880cb33ac3508ced04124a9c3478ce90bf20192034c04d18aa33ac3508ced041201a4953868f0c8a33a2034c2e519d6012c5b38e250c4a1a2c65a85f919d21a3c93b8699099620844158abd23fe1dfc0538845252a078c968406599ce574c57f404d809608445b3404b982e09540258aff05ca519c3ab87ef0bfe1814a188ce8809733b4ae58ce70bf233a43478699104247fca7d8afe808f100c2029093233a4262021ca1d03d22822020c56b00d900ee58c8c6f1a322dfc5638c2c8073029c62140198b161af2004c04101923c7c01d90d3001210ec80c4009808600e486c810101c2435c00c847d0346024c0048f89053247947f8404381923c7c01d90d30086011c0d590df05360a8486388d32181011e01c90d921aa011c1fc90da808f038486b837d24de00e416090d8808700e400c90d90b2a040407090d70f5e46b201dc03b0072032478f801921b2165407090d70532010c298403b803200e486c85950202038486b847d00123e241f8803b21a6011c1bc843d094a1ebc3c4956121b500ee0a083f10072032478f801921b2165408080e121ae01041be804b21a60b04937803a8097038486b837d003200e486c8595020211f421e84a50f5e49bc160403b8f5e03da01cc04b01c2435c01d90d3003211f40d1809321b600e4737811f01c2435c049803b21a6006423e81a3009600e473780091f1213ac1bc829907e2104c1f390d48097198432a814e807700240818f888033038486b80091f12436c00c847b08fe435486f804b009a39bc01d8f210dbe4944065404d81c2435c00c847b21aa11cc86c8413023d012e86d800900820fc41a28e6f1c2200840b78082803301a486f90db00320d1473780f101f9006603490df012e43440d090db21ba038486b809300123e24020804b1cde00ec07c80c1054601f400c404b80d2437c04b90d121ba00247c4804101e6019402582a3009a0062079c10101fe03ca025d0dd00d2437c24c809721a2068407090d7012600247c48041253a1d3c0648f1f012a012c0c580b1206209540d880ed055e431c1af82ce81e7431c32c90d88183018c079406981fa030486990db00d204740b98e6e823b10140904069812e434415381a121b6038486b809300123e240348e6f00c600ec07c80f3a42a3c82034c0c121a6025c86882a721b6002407990d500d20474090cd4521b1047607090d70126010408085972b761ed407bc273203103ce207881081830304032c0651fe1030607090d70126436c04b90d103420a9c01c8e6f00123e24060811d01e30fc439f40c181c2435c04990db012e43440d082a7007239bc060810101e603dc86c40c181c2435c04981a1054e00e4737837900123e24275804724e21e240e283a88073018c20180f9242a00e204bd0db21ba038486b80091f1201040d980f109162154860812121a6011c2758379012e39bc031840301f200e437092850f0e0ea42218f1f012a213486f834115f1025e0048f8921ba025c86f81970239025e004812121ba06cc02080f109162154060881d012e025445b40c181c2435c860861521a600247c490c724ca41cc96c81950e7a3c7c3d180c10876395a090c0091f1203c4081cd45023903c686d80091f120a6486c859701e22c8473740f181923c7c86d90d90b2e040486e80e121ae00247c48173020643540c690d3087a03c4090418d8836047a090c43d2ac5047e064811e8207010404a884d21be06cc07090d7092a0484076885505260ab486090c702061ecc13087dd21a618fc1c2840f04b505ce00483f1102104860708041032e06cc42a8206823f1cfc78f411d832a3c7a07ec0c91e3d038607090310012062c7c440e181c20472078c7890f5e32aa070c0c91e3e108408f90d901c2436c2c8847700123e2472b843b08aa434c1ff80fd094a1ebc92f80f081fb047c08090d881c339bc07e80e0823f032478f8041090e114405980210865047686e85410ee503de9b68f1e81c3436c86b80091f1239bc01d829901c2308c86c40e1a1b600247c48e6f00760a64020848701c203dc26483f100f21b7c3c684170082436c869956d07ba435207bc0091f1200ec14c844f21a6100c03c86df24a203c62318ff081c339bc070858f21b600247c4803b0532434c20184eb1a9d038673780e120e60a640208661097619548638e8b21be03ec14d82fd0dce1d3c39082cd1e3e09549be40e1882e0024020805d0baa12cc25d80e107920d2c9b7895081c3116426485690791032e4cb8ff081930024189407d80123e24026c1b1031640c2021d5f90d9a2782009c09308e610f48d040099fe2004c86a8db3009a00c408f8121001243642448411238100260218e6f009a0474818800921a60a641ec95f88087013406480430012436408090d3064a01f408e90310b1e0d3a064c04d0242047c018801321aa36cc2448413238101f6090811f0062004c86a800921a6436c6d983f107fe0b22026c00921a6) (ReplayFast.packedGroup 6 0x3b435f82ad0cc5059e0b8816706e2056c14f417182e222c4117822d1ef10dc60b393da86d738c474f435b9d16108c11f4157939a402c0ab8fa6869f35d49b443418452398a18ac46123dd0ba632b86bf055a0ba217ecbbd0c0a2f6417e8bb1062a0d021a2ca7f117644fa1a0c39f06810d0e1d084f2868318a421d8c390b961fcc3ad82f30cea19c48774331a52a020218ac1ef15710bf60d4860b17bd0aa659581a9165d09b675a8908847b17c481441f7812a25bc72b407d85c61dc48f94037806e053c0404037806e290c2ad8175277a181451f4037948a00dc51f82fd00f90686af88ebb047901f64798623148500de522803700fa0b9c0f1882323be4fbc179407d90461a6434e868f1482066c2fe8a390a2e077a01bca45006e01f40a7808114460b8c34881a1138628e20d0cec5094501f601b8a2300fa291201bca4504da28ec37e8081034228dc173855903c600dc508862d0b9244ac0949219055100de26e868b0bc21bf442b8637014e07dc19685f9062a570c3038f011bfe00da0d0c85706620684508433184da28ec52187350dfa0204313884284db215c351814f0102153c13681a114221edc3138a4283433aecaf88a4701da029c42880ad0c0e03040d08b5084db291442b85f914821a3c34c882123fe053c040854f0d4614a451b82e703c609b450880a7042207dc301832d124e15bc77882f2864b16a40ed81ef20490c4e9d1891f0411009640b8024856b0ad4a414271827209ae0f782f904e209ac3ac41df94be005c30281de85fb07bc0ba41df94c2092400b85f9029e297452c868f13860cc452b86270c4a28540ef8a54855f18a42ac865282f3147c28c804a826304c40bc418d9c863a2c0bac1b902ea15345fd818c83730abc5048a0f141a0634436870302e906362af8175831a283c1578a0902ea06e4500417593f6063450782af14121a9417282fd02ea46dc1cc81291fa2598a17ec2af05fa2822160c62b07d90636305818d047e0b0450142c98592283c18989f7067615745c18a05140609044fd431f8c1608fa189c9fb055e2824181c1f10c56220a17ec62314190b261578a09141a188ca0285c913ee1674b3142c1855e28241d0942514190abe0a78605140e0b04157881b033608fc500915b0ab204a45078a0d0c4a1722157ca0f05821a7441091ff055e283c4fd8aaf1c6a0b1e0f181291fa60b9a157c68f141616cc15781968583283c50189c3140d0636160818d14010b063028a090bfe282c305823f087618a413286c50fda159476c8a04855f1b4c4fd42a783c60b9a151c94f23e505660ac9556854340a44d1429d94fe2e9a12dc55304b50a663168be280230424008429592fe0822149c2050b8d09ce0aa8a4a81c700f4071426189be255a12dc6250891090609c84cd02fa23dc9e98d5e847f2cc4103c24915e2081c5718aef0c4a01b42b081e3159d081e57880170bf2053c5768ae90d1e270c34c8ae51042207c2b683c123fe2b0c8fe8206846f00f41638a9a840f4a544b481e30b4e065a0e9d4e117bd06967ff808083430aec0224073863e01ca0a9c62527ad028e1ac8850813f1094312817d1abe4a640d087570ea21d643fe87cd0eca1c448c0853520d6066433984cf09a208fc12080a3013e185c2429236810306c4040860b18590206040860103610206614868f0362020430381a5184d020634c882123fe0204837804a810306c43058c2d0102054c613825b03624fa43008c2882a7181c0d84081836202043038c26810306c43058c2d025206c40a98081181d071607888f2836b015c69741b183a606c4104804b29fa47820d8c1b5038a30b456581b103c607a417381df166506c60e28c2d0362081c614868f0d2e20848ff82f9025206d40e28c2d0362081c614868f0d2e208461584a32c5e303a103c5f9036906c60d881d3985a071630281b4836330142918a3d038a06d40cd82e709aa24840d893af03a60bbc01885d5017106c60e28695185206c456541c5836a066c17381e309aa1a2c49093c313ba27ac0ea94ed05c2079417980b90eb60fac41593e9185106d64908c27036a071461681a9040e28f411b94fd0ada352424e4237838a30b434e882104c208dc6134261836a04a409c84070095096e4108237834a2242103c20703762fd2103c1c5185a30142918c270352081c1088b32840f1904410889f0d2e1a3c61441c58bfe301461381b5159630a433d81c483bb07bc1618641046d07162d4804b074204e413841b5980a309c60781b5172a2b2c0dbc39f0c5207bc7c781da836b06d46168c05184e303c1cf8629159607bc2e587f30eb60be409794bd147906d66078c270c520a720d8c1b100d630b20d8cc2d172a06c46178b32836330b45ca820b0d221b6c0db41a583de2b2a0d1c1ef141d065e85b82e6831b15b45fd418b8ad21b120b9c5f926460f2ca52414f8af6168c32a926c8283478452b4121a34a16ba07bc0f7241a0a2a08fc395236904765e58b0328c22daa081ca2f14da30bc5e24101981a32c45aa8af101fb16b456640f9937e262c4958553110503de145919d0722175a079c5b50bad03c60f1806c80871d1c02140e19bb2070454b40cb823636b2064ca471d76275a060ca470c62198c33786be812f18c4041c6630d7e12d4258886080d3082c0044065aa3e48d48a8404d8ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f45238ebb13ae18bcaf8817b0c0a02f45238ebb13ae03e409095f10c0e1a2c1cc83c5078217542e6887d29da549c0a381890306062c08892ed130d0446526874b14c63074088803a83172ce45b78ca9031d04463a58f190e660b0c0f48d4a81f3048405e8a471d76275caf8868b01f24bb442886572a521afcb0e86bd023e119c1e285d50b9a21f44559477061e13d207cc121017a291c75d89d70876068407795f10c0e1a2c07c83c5078217542e6887d007253b4a939221115629340a3818928ee08140888071053a05540c58a7b0505062e17d874b092e46a438487b503d208cc56d8f290e620eec8d64101820202820c1c8510071048605e8a471d76275c31795f1024205ee20c846701f221441ca41218d1602f45238ebb13ae10ec0d080ef2be20f141e085cd10fa53b4a939221028e0624425895f08ea129c3d7926f2ace48bc85440f98c5e291c345841908de119c35b8f25072a35dc14640bd81f24e9c04a95f1017a0d4483086550cae092c1b740bd81f2235c9d38607024205eca98892f017a1d4a0bdd3a702f625140e089b482f703e49d381210bf2235c0bd894112aa0cd4486417ba74e03e409085f911ae18bc303817b038202020bdc0950056090402589a7113625943478ac70a3a3ffc46281e302cf029c87d41218c0a235c4e48935048226c207cc837274e181c14a81210c0a17e40bd816701f2276c4e4899512f213bc44189b103c60782090c6050ec6029c84882bd01a2006c3038085012a18bc01590fb123657c4264802d0052173c2fc85d50cae409c35f833f06120c2c0908979127621044f582d482f724bc4fa82a7110503e614a891d05ce078c953868f01f1059e14a892b126a24bc48a868f11f1056e082841e82af19845a741338d1653b442e8035039e0c6a08ac1a9136d03a6281805112a103666ec81bd008502763648e36809b027430291a7064605d406c869f01d2101c09881150bfe04cc5818ab5160247cc3ab87510fde0134550862b0f1d013620391a70d3e2ad45808b030b52226444a832302ea0d7412a80a70aba18e457e86a3282e0dfc1bd84d1041a083c305823f07460b64368804d0e9e05e41658fa6826717fc08a91a7064605d406c80e9080e04c430591a7064605d434f823f0a320e8455d82a30de62c2a08ad1a7064603640748175080e04c408a8fbf0266146418f4133880e2c047ca8aa1014e18e40268179063d04568d3832314fe05d406c816501d31a240a183a909aa3d14aa383c301d217a405b40d9a34e0c8c0ba80d9022a147c18f41158bfe18148d38323022a182c07441158c1605d408a8131079211c47df4115832603a610a83a881b31814074869f022a0bf457a91a7064605d409791f30eae1fbc06c41158c16469c19181750d3e062c0a1813113fe2ad45798b01079211c43148d73220d03a68d3832302ea139409981430c0a182c11f83c908e21f7a06cc5ff0c0a182c58a8b1304ca08fa04ec5ff013902de982813e80af0f241e780571da902c61d08270813b182c8d383230d3e036409480e9013a0aec05880b7227e11040bd8157041615e408a82d0816f175402e888103f502c604e812900aa02c42ea82b9209502c68d3809d03060c8c15d80e902521a7c89f844102f6055c1058579021201549fd80b108be4d2a04ec09d05b202da0abc12f2c1902de8d383230252064c220869f02b64ccc07481672c1a1a4c171820b013a029c1b7833f060a1d7c1b18832813b469c191815b266603a4094869f013a02dc364816702ad02de89f8407047502768d383232666027409482bd020e02dc6ca8407088204a420386c902ca284c021826f1209056e09491a706461a7c0ad95a113c6064c0b282a082b7278c0748129234e0c8c34f815b03260a840b38089010e035c00f824c85431b240abc1570eae5184b06415b8252469c19181930d923c6424b815b006e53ec3ab81578fde110482e883281d31a7c4fe40d9a34e0c8c34f80d9044e088c814822520a6007c0198b0f01ae03ac04383ef0a16143426584dd0ae203a4150874b02ca00dc47b8a1a81d302c405980a725a103661bb80d90d3e469c19183a902ae142c26584dd0a1a05942b8803711ee03a20c1c5d30c6607ea0abd5a12a5e40f404482bb09a6035428584dd0306055c09381de82af055c1148f8302be3d4a06cd1a7064608541c980d8842b08540a195072b010a2e37b83ee81b3059406c41158516181415c40d9a34e0c8c34f837701b21a2489f928906d2027437b828b022a119c34d4369806e4a643ac87110dee0fbca8395351e0e08240cc817d01d329f41058a2a81b3469c1918f4901be0364074849506fa142478384d503063b5c0b883690c222fe4978913c86fb2c3c02d838086ef469c191868906fa0e448ce8385071a0ddcad1438da34e0c8ca978e291f263e44202838c8723469c191952f075238a47c98f8d07fa0e360b481de86fb469c191838d06fa0b440ef839107534f0c0a1437dab4240f445d82bb09a63e1c005837d04c63de21c6c38d0727022404380d91a8d0e361c681df0726541c1c8958102850e4e10a83919c5205a47c9438d8af20a2c10a8f8b1c52100c7c9416782ce183a1bfc6930ef2505c2f284cb24150df67c8800b1f1a23ac7c543778f364c121b8d05126590b4616886d708060ff4873429f900e) (ReplayFast.packedGroup 6 0x329c05280b5077a35bc088812b014a02da095c029035104460528029021f01349a040b58c0e44fc05a80a5107902d60528029016a4d040528f451eba043c05ac2d9014e1cec3598f45005202943f082890522089c72b818d016a0134194818c816b4d0419540a59e8a029c26a868d014a1cec89f92590d6604ec3cc81110d9602d405c88fd019e055a05ac6b3014e0f9409082b9052202d40ad867682230b6426a821b1e8a5884052873b0d6600a4053852f02224f0c1f492590f3201ac3058327014223b457d80691785044620893c2814b3d1408880a509aa086c053868d26ea18cc4ef4111875e0ef4053811109d2372a088c0a509aa086c7a280a70d66277c35990fb04a6035c5fc40a5877a135410d868d223d00a601480a500ba016489f40a589aa1a340c0911f00534f0c014840d022100a601480a502a2029c26a868d227e13ec09e86b3051e277c13093751b85044601480a5278606049b7958b06960e146e1803500a205b2014c4d51e8a18e47178f9d078600a2052c12b014a135408884fb2b7a05ea088c12b014a3d1405384d50d1a1acc0ab40a59e8a06040a880a709aa1a348748111227e27ac35983bf014a0a3c44b8172825704ac0a889eb0302135434693c3032646fc2de419382a227ac09585bb0f3504ae0a8868d04c100a6053828f02a213542858509070a541c26a868d005204aa0abc1570469062e397852d0802233a0c0c60702a227744f5417b805204fa0b9c5bd034e055e00f87248267527c21a8493026505460a881571eba001a0b8c2eb014e06842f182db12d9055e0a882ed05d6029c26a868d1c5e44fc27d80cf0d6608d20a8c15105d60bb40ab8095006a079415c83b3014e1b540594157814e054417592eb1a5d054617580a700ba06d2099c2eb05da00d41f583070b7104c6428829082230ebc89f410f80da02da07ac1df037a329205ecae103822c62014c0a5005102de4c8897a805300a401880b70b82562c176868d2ae213842b691bf01e902de3458029003a277405b40a5881a55c2014c02f005200c46e19571081a13841768885275e1022003c0071fba027400980bd03421a2c052810f0212044432a85cd20c204c2088c5d500710296009809d0bf20294053860303da15ba052c09d017a004c2ea82e7073218bc34581330cc618142e694ed03ca05cc0528c1d14fe539c5318110814b1a2c00985cd29da027405e80a4822305c40884133813a02f400995f11d761a2c3ea85cd026353b4052c1e504a1004e003809d00262a7c09086bf017a029475d85cf026601540278b508027291c2fc80670026001c04e862f06a217ec1e981310cc61aec2838141933e15ba098c3510bf60f4c05e809d000e029475d95f110a2549482f8181274a03e2090c5b529c9029604e8007014a0d442fd83d31fba03e69e1856e814b18bc2eb8683148e17e418d806784424dac3c140138026195435f4013800e3aec009818122e63f743b940138c0e0274003868b002626ec9d283d106a217e418b86550812181c30286bd065a277400393c30ae202f404e860700260684086849b0c5e1a2ca4e85d70d0e07d40f184cb02da04a417c82090eb21d6c3e180670d5604d4a344067841213c40259491048d004e342850a800f02f40d085f90c5e57c4303868b0c260fbc01980210b6a0d1c2eb81f9014e001c2608156800f02f42fc86072be20fbc01980210c5e184c2da85d703f2029c3018ebb10a209540f18605148e0884018809d153a068407785bf0cc656e4adf873f03024e942b780a52b0213949d283ef06ea008401982fb0d761f4c477812902aa001c6238ebd165a296c23980130af2455c3e04013a3a2289a003c19d01f2001c0098151238a1b940338079007e43248249125039a4412033ce8d1cda394c0e68e7c8027402472090030756401a003c19d000e0484033822d052e39147248e4b0b2e004a090cff31fee38fc7fa803f139d001e0a887010e12471493987cb0dca1494090813100f211a4003903321c2090c86141318b2e39e2090c22d0b2e048207cc19d0af21684116829701f20544383874f059e04841ff835f1d4904867438ea9039a396207cce4507fe392a052c61305f6081cac086bb11de15e42d0819d02aa0a5c166874d24be4a1c0a892fd0f8240041ff8ffc813b02f40d085f90c5e3aec52395f10c0e275c04e861307de4a2401980210b6a119c2eb80ad03f102760bd809d148e02f40d080f9020e02b475d85f90c0a275c52686a90412181c1a888470bc230741b78773023e0b240a18d5120b604c42ea80a4813b3aec05e85f90c0a068407c8107148e18bc4eb86630d52082431d80ad0c0e1cfc090817b06a2211c2f08c1d06de047c0a18d5120b6175413981410f3a176c11781e9013905ee34580bd034203e405585fb07a60c5422b817b072e21720bdca47017a17e43178ebb13ae068407c81070cc61a2caf885fb062a05ec303831b0d7653aa0bdd36b0f065292090c101014204840bd8b39048219345bb417b948e3aec4eb820903d205ec04085110272408c1cc81d882f703f468c8241037a07046868a95129631e2090cb6f183603f467c411196222c8c58340f9abe2291c75d80bd13ae181407c8607040e04441e283c10d161734a76814710fa549c0c4884b12be0fe41414111948e275c317817a81f3)) (q (ReplayFast.packedGroup 6 0x3a02ac0310006004407880648063000c01891b31002208c3f68889073238bc0208093012208247e340318022000c02a95cb11b2274c030869d00622082030c011002a0d740358513001d01560188821008100c63b38072801f00a44d440038006004400a835d00d600360a780068007000c410876702ad000e3268011002a0d7403586990d1e1b7434a80bb001e031c06180c5011e024402a8003039601840068349006240ec820832d07c63f5c0aa8704801b004434c868f0062004400a835d00d60bec00680c5011e024c04680911dee410c81680cd239e557c10b903f20824114416872a80c3004400a835d00d61a6434786dd011e024c04880e701d60d5c327821d15ce022c8214003802200541ae806b2556000c03080e706ae2b9a030d2ab04a635dc01791390635000e9558055002200541ae806b0d321a3c36e82fb00c2093c3938003239e49742fb400384aa003400180c5011e024c280902b206e09d410b904d0e4608a438e4061802200541ae806b0d321a3c36e82fb011e024c075864f011640dc66b8fde80ab004400a835d00d61a6434786dd00aa01840e892ab2a3648ecadc933504ee039c0758ae70a02022e8e792790bed018600886990d1e1b740478093011a024447480311b223bdc8218285241a10e2018c0110d321a3c36e88e9012602440c381232ae200c427091cf07d237148e04055802200541ae806b0d321a3c36e8575247606bc3578011002a0d7403586990d1e1b74045808f012602340488ef72086015422b8133086d0106008801506ba01ac34c868f0dba1bf48088581273215d42a18185008248f4030401582e600440bd8011020a005444f816282e704140b9801082f706a408289010d221a6400841738bf2058e9f486dc820b0054082816282db024c04686292345058e410876702ae1ffc3b391b300e5055e1408922825b009c0364105904204140ab82110259055e4108767050104b645c814f010217d449641058ece47fc08282811172238ca308886820b1a2c3ff8767011e024c0488c45020a1a042d38abd00e6187430f86250c761afc35e833f0a760cdc6a9904308ae244a082c767050247fc3868011011e023447194011206078c0cb891880e70a0449640658fc6499c8d94015811e024400a810503c601944a681ef1119019600889c3127e04b40394015a232242a008c011002a0194082c14f12910196008801500ca01ce0de885a80cb004400a888d002200540b188e700e622f40bd808d012251843ab8743020900460088073029e07044654011802207040a788a2802307a41618011011e023404882670e821d148ef87110382240c0ab82f911f623c4094921902e500460bd8605002207c40f488a6802305ec0c085ff00e607ec0bd8093011a024436e80111e163c549c08f09231a3c6c2ef8f130c164a22008c07303f6058c00a809301224a3c0c5801121124e040dd907b109e0194463401180e64a3c008816c8317182c0bd416d93364a240c5801682c752f40bd415785c6023404882c303d2058a039c0a9029e055c00a816d00e6012c0de886280e701cc4d98943038621a20b6c17b297a053c0ab801502da012c0e0893e82db023c046890300e61c3c33c88f480e7023c049807282af055c00a890b03821bf4040815782ae51640b6415782ae023c04686fd031a012a0abc1c10a520054047808d02ae156c140876d0e22240c0cc9459127d063656e8280830318140bdc01512b2053c0e089d882e715a4ac98d6d1ee235148cb859f0a7e1402032c10700c904165e98605129901861ac808b01da0bec04780911aa640ec0828107061e38ca00ac14f0126023c00a804d138e01844d78073934a1f5c389808d120501860398015009a271c2a7808f0126024403085350ae2164c05486c1035e080c8234061809a1f5c3b7806082db27c41404073809a2762030c28112650056047808d00e6013449982810ed61db43a187a70e22156c4818199002a26bc094806102da1a342b291c911bd05b61cc8093011a02445e989e505320f044c94073811e02344ec816d119601cc2ae88fb1302158445693b510dd05b60b6808f01224464040416d83d2228a0abc9430dfa25220a8c31d063104f69038d1482770d34432413186aa0b643198556819f18c494b40a98052029c26a868d00ba013405486b3157a0ba430280b590760a22054c0a71706029430186c480bb00a402e806b0152054202ec131014e1354346813d00ba007c05a88e480bb02a4014813b00ba025409e80a5014e135434681f712de05b489f88a5061a055c06786f70e2905b604a81f70d1a53a40adcdc302d904ee26a868d1579017609e80a50052029c26a868d12e20a340ea91a5027644fc203805d119a174419389eb2c620bba09ec63902e504ee09e84d50d1a07540ff80cf8d1a1354014813b03aa0bbc37f40a9814a00a405384d50d1a2e0c55e8173239202a44b895bf03aa05ec09e813b019e04dc0ad417ba34a05b2054c0a7170605cc05482d715a61bec89f4173814a00a426a868d0d6618dcade88cd09f502a60538b831cae025401484d50d1a27a414480a903aa25b40ad813b02d9056e346803505de2a12098c02906524e2ca9e80b68223029c31995f1026102d62b691ee814b02d408880a500520546194938a82574b0414840b5814e) (q (ReplayFast.packedGroup 6 0x17c1db80f280bf13542fc860728fd007626a868b03aa417c02f8201227d000e00183bd0bf21112001c6e3029e03c400186492a3a001c000854b01aa181c00e913f09aa053c00386490c7617e4317868b0c0a195402f85d70f060b9c2da80b902020fbc45d84e680bf0164a32401d93ae475a001c00320c20004302814f01e217e4033862f0d1657c4640854b0d7a13543ea84b50c0e047c51a866314d603dc09094650bae0b9c2db85cf01720ca407a8e8b171a260a001d061000218140a780f10bf2019c317801f003a008408286bf06aa57c42a580b90faa12d43038329146a29ac38d83ef0012173c723805f05ce3a2c0948a33163e2bec0018ad0820b418400f801d05de27aa078c353133103aeabd8b6c81cf3d1406d40e38a3a012a02ac14f0d3a1a64347866b0cd2199433380e306a2211c830889f000e17842b8863b01ce005c02a80eb0a42054434c868f0cd61a7434a821315222a2c0148cc5143d03ae09e8d0f0c4632b46628ccb16f60d8417887b881cf3aec071889f121e1a64347869d0a3a148c4e888dd2c15038e34e86990d1e001c071820901ce012c28b80170c02343c68a93bd1629039e10480070d3a1a6434786950a26147400b86012b0a2c0c9de8cf481c700a400384d501c60cf409640e38d1a0754a6591e909fd027e04f8c5d029e0704025409f84aa33e43138c1b085a027c3b4876b23be1ff40718351179e518458340e38d7e481c31d94d10141027e17295232bba0cfc87a887a8007000c04f40cd8006038a063c0030f7503160018fa88187000c87f409780064732045c1e921ed013e09c894f05ed01162df804f03f617fca248045161a013c0228aa30c564adc3f9875b252a2b22022c045009a013ca9592352a3e017404588670cba0a7c08585da81170114027804d2a3e017404583f10c260fbc0198021127a20d483e82931cd5022e022804d009e01741f885bf234e17fc32b865d0cc207eca95951f246a1afc14f810702162afc30992890176119c185808b2826052a023c0472b59011604b85a9009a013ca2480450c564adc3f9875b018652b417182f917462adc0ca88048187030c8d3832100ba0fc42ff804f2892025c022862b256e1fcc3ad82f305c202ec94a85bf03f601340a78bf3018a0b0c55881dc818b281428f8b088187013ca248097008a18ac95b87f30eb60be494a85bf03f6013484d91a706422fcc161812f14090116022804f01862a8ca2485bf03f601741f891a70642286c03a83431cd60d145b240c380ba469c1908a1b0a3e053c5b84045809e2a8ca2485bf03f6025c2d4805d0bfe27f459383630d26011410587f70bca0ff483e40bb8d120d3a04bc5ff009a013c02e85bf18c62dcc0f881fb161a077416180712136011c559408f85624f1a027c5bf011e02ec16c891b012e1924325804f06aa4b4a05dc0a9011e0e9c104805d01760e8406182711611030e02e83a1038209c456c40bb8412338c9de8afc816f013c42886330d12035c325829f0d7e0acc0538eef0519013e428863313ae03b43c08663015a097c125804f0be5023e0a7808e812757c4ae4828b29f1023e054808e8123053c047c0a70ade58ca045c27d256e022c1cf8cc28117234495b8d0880cb1464a53405d80ba019400b860b1a1a341c5888729289a4ef2039c7ef27ca2c42032c60716623272030c62705ca21d202ec69500ba015403085f919321a3c032820727d2207c3ae8211175e0b8c105888b0609019602a85f919321a3c34a8b4b0d32081c41081e923fe4a54601406180ba181c02ac14f002e01540d482112b96086455193bd16e9015667d89c319be3d1403681e30e36330468294b300a9017602e8061002e300c63e82e7029e078c64a85591106189464d406180c201943038c1e80cb03c494a875b1056019410f869880cb4a543ad882b00c20b9434c924d0d1e144c3038cdf0fc2340a030c27d0389017603280171e8a01cc60f860118421a3c030805c80e70b94045807315fa18040f784f719c102360398b648117337c039c9c302723ba2032c607029e1bc202ec699104247fc94a805d182901860f78ac880bb04e44e182f9043e49f202ac625159d0116105836303de19b2020c65f091e0974847403782562ff2018c1ef1a3900566878b1304162f62008cd791a4a05846b0400f802a017454a8a21145a00445378a950d42003c0bf40118022294c00a856d0d1a1cdc5108a9510f200dc0188a8f12ea075c3f1403189b21b8c2a595f1087212fc8eb4015952a0054510862714c6053c10486a10d561d6c57b4015802a298c0a7820914f22a54350801114a60cec31c803103c60be43ac875b0f861aac3118a8f0d16181c35c8d510ace4824540403194c6053c1048a950d4200c454786230d561d6c0d182f880630044529833b002a050c531814f07a6181c6aa89e30bf2077c6a8804508be11840dc93810af20a4c71b4015952a29bc3128a63029e082453c82f514de29e41d2839d151e181c5304011829e0d7405b400f83d2283a001c003006201544c6800f10421e94008816d1351003e020800e8023000c0188055131a18a404780910fd61d9c00883990b8619d419c892c80231f3c0088149001d00460188055131a023c04984cb09ae27042a98536801f000c0188055131a004400a835d00d6572c4e988d9035a) (ReplayFast.packedGroup 6 0x4af48c2951f2c32142c7a488a90d161a240368aeb1a46378200fc0af004a0aac33e8dbf0216007c015808523a6089416f92052b2e04ea012d37f055602bc345868d0cfa089411082fb003e00bc01985090a16541c1f88025028a059469f80431afa05646b240258d1a535a00bcb31029e03c400b80250412047407380291251039e00b8025041203c40738055104247fc48b8117094604a408182f881cf005c01280f100d60d7408a86910d3220848ff80e6823b3954163944081cf082448b91f5094500960738017001a03c400b824900d60d7408a8691254e1a645a3882123fe0094a308206804b3044a0091f31692078c0948024822f156c5a6411580022e72081c1e9040d03c60a78ca50ab6039c5aa823f03d230344418627196103ae19e802681cf004c00b40e3829e02ac67980eb0172038c07383f1179208245808689134217fc0498cef041608c45b480b7196e33c431286a10b5a0dfc41840eb8156013467940e78156039c67940e3815633cca5e804b037a29ca06dc0db01c603ac02685bf002e0e840558d1920ea2c7c018842a81d7038c055860b0c9a34341208c3481c7036c055804d19f1036e05580db19f2038ca5e80db009606f453b40e78c16005a071c0db179a02ac67c8b0501ea17fc67a40db841216fc07180db0272182c00b83a104d6039c2888b1681cf0e845c58e0f26b9038e0558e2c81b702ac71680db297a4aa206dc5bf0412182c00b83a104d62c5c56f81c3297a2832055c0db029e02ac01a40db8002053c04e40ab8156270c04040ab80aa15fc4104007829e001c01a409d809602360e080b880cf57c405140418a2e038a01ac00100d500562d485ad1a39000e32f80411c023caa000c001020a0052000c015001a000c00080352be219540904035802a181c00a80030002036c326868b2be204b48eb8103006a416c090865700ce0dbc17086bb011a039c4ae81e305c647441728b9280cf193400a868b2be204b4001803508ce416c00080db23ae040c2fc854b0242195c055836f0d76039c04e8697104247fc033808d27ce2572046c68b0d0216d48e0850e80cf1a2c342868328ca257201ac0150006000406d864d0d1657c409691d702060f44526863507320ed41e280e70bf2293c090809d0b9a175431d86971042209c8ff87bd0ff600d4170808d00ce232201ac68b0d0e51dc2708034811b519c075808d10be2c947ab811c80cf019c31387951609039e1e886952a624e4465486272781036e2b584bd0af612ba04ec6910d1e522c08b8bb48007053c00a864d000617e4006860707a21c6c543813503e5000e001801480bb475434e40158266193406d83f100ba1a8c00a8055042220848ff807f0a9e200c4e1809d17dd005600a81330262036c0d48c7b01ce06a434a8115166a1a5c41091ff2719005606d801501cf029404ec0e701b50056099864d01b60fc402e86a30412005402a8211104247fc03f880313862fba03fcdd90661005600a806d0c9a04cc078813101b608940d4813707e2017435195f10a96048416e8c5300fe18ec056813d0c1e027443f413d84121a54ac2813d0a262fbc543413d96f2344404080fd16250056326813301e204c406d8225026e06a463d81e3247607ec8288f810a96131496d910b0ade4b4caad86bb027a046c70380151acd04f67b681a482671ca406d41318c02036a02bd42300ad036e7058133027a481c09b8645151201b406d923b067618cc16c910b169e04c209ec1331c1604dc32288e9024104ce44f8e0a825b0db421c40cf819e01b2090c6bf096a218204ecbff1f722fba01cd401252a2e42009c105007217540a7809d002601aa04ec14f020a17e43028039024240a4193809d001104862ea8012813b048405e406f85b6580a01cc09d00de181c2fc86370d16029caf8809300720a3c0568eef053d00e631b80a7051e57c401c81830cae320204ec06f029e0272091c5890d81028e35f80a30cc501be0068605020a0c9c03741218142074c10581c1175101be31b814f0bf2181c091812100de591c39f80388247151411290532a3101be303814f05ce18142fc81210012074c09180090142082c0378bb9178612841b5412385ce053c30281050179048630385f911fa088c4ae85b50c0a041419381210e7e053c1738133025a002405086370246198c13f8ad32b8604f41058bb916523eb209ec23f0fca3eb2091c6070bf223f4111895d0b6a1814082832702421cfc0a782e7026604b409141338e7e198474580bc825b195c708835a824725740a781210d0218dc345866304fe2b4c35c84ff0add048631b88fd02cd02ce00f80b30255047e39f89e2820b193448d854b0152053c345955b05b20cec31b856f25b602b4095933525a50406351901481ef07c416040b995ae02e462b860501ee01ac62e40f7829e2b5c05c800718ad02e60f780b9174203dc62c80f515ad02e6080814f01721862080c055104247fc94a8bf081ef17e462b810117e217fc62e8055104247fc07b9294820317e462b81a90bfe317207bc1ef15ad03d62d4869306c61d7c3fb80f3a3da236c95140b7abe21a240538b9f016d02e60de804a80cf2a640c78aa080bf34645bf8269010100763178003003a17ecae1401d8006053c003806b03361814a34945528e6007448388e101ba22d200ec62f003a)))) (q (q (ReplayFast.packedGroup 6 0x466c6ee4025800a00fc6f1810d007a005c01284891bba499400f8dcd1b46001408c8009045207240aa868b0cfe1ac4344868d0d5a19f418b8d810a12071c7498ddb036621541448dc100d6095c5c283a116dd00fe00b802307f20ffc6ef80251bb900f601180050d5e1a243468d510b4a1192017c01f0d5a364a011c0050056043420e800501121cfc6f28023032a356a015c00b003e1ab43314023807a0012005c02b000a007c35886ad00220e0c0054011ac2a0012005c0050e7e0014011802f02d600fc020800b0022032a005c01f1aca35ac131800a8083005c002868b0d121a3433e8b8516de1f141d08d7100a24b94285402f807e008c002801f0d161ac4344868d0d5a0aec81e829114c600bc021403f8d1a02aa01ec16b1af100be002868d02d6050a011c0230057001420a9612804719546f1802b1bbe008c6f2402b9bc6005c01583f31bb900ae00286af0d161a34356805107920f3c1c3873f08d50096002868b0d1a57a2011c005035610546ee83ff002d0016002961280231a2c344868d00490016017801f0d161ac4344868d0d5a001430084110cc6004499193811a560a240124011800a007c33f86b100220dbc18d8d32802300bc208801f0d5a198c35d80e6800b00bc208802f01ce007c3568663081a0f940028df51c0a00fc01180f1017e00447014023803e375c017860107e21a2c35681fb0bde09544888dbc800b001401783e5003e1ab433180e700231aec87a91b4800b007c3568663005e1034300943f07e21a2c35886890d1a00149919381008200ac14487af250a02ac57580ae800b046c00f802f287e0fc4345868d007a1ebc942800500f201ec0aa801106e2008a020c02f003e103430086ad0cc60fc434586b10d121a349919381051202ac5758dab0dde369201ec01f005e50fc1f8868b007a07ec12a800500a6010401783f1003e37546bf8dd280a700bc1f8801f00a5001600f8005007e373c6f98db51be2360c239829702c2031a029cdcf122236d2020c9111b7235fc6dd403d803e00bca1f83f10d1200ac011807b0dbe494401e810b008235fc6dd8d8902d2138c03b82fb2616378a020c02f07e2008c03d86e70e9e1b7c92092511b0e36a46dc8161268608dc65983ad00ee365c17d8dc51bd60d74962403d803e008c6e78df31b6a36946f88d8308e60a5c04b402f808200f402c8017005e0ff4202812d097637ea020c059002e00bc201868b0d1a00f402084bb0792360c073819f013219546fb829b02c203ec24a8577086a37c423f80c5018603346da82fb047a3692020c01f0d5a010201ec059002e00bc00f86ad0cfa142c01e80418cc606acb04403d80b21a34344867d002e00bc285811b0d1627e4201803d07920f746b881091f2a32a40298114807b016400b802f0d1a19f4073850b0916046c201801f007a35c46b5845d269e3b5cab785d9010a206201ec059002e00bc1fe84030caa1a34344867d0a16046c34589f9002e05e400f8f951952014c6e8803d1b0637dc14d811508a2045c6f8402f9a4e007c698805d00b219546a0829b01ce122c017805b0aee12ec21a80ff02be34e423f80c72a72044c0c48d28805f016408d8d25003e34c402e8017005e34d432a8d410536348434586890d1a08240bc89f90082230407b8ca900a604542288d39022f051c23f8113018d045600f868b0d621ab446a4053803e1ac43568053223900be02c868b0d1a19f408d850b005e349202ec059002e007c35686631a760fe41ff8d37035634d202ccd3d01ce007c345868d023a125402c8dd71bea0f24af38385269e10ec6ad85c12846362c6bc8117022a36b202cc01f1bae047400b84011c0a007c34586b100ba10ec094928908a217642f88d5b1b7a08b439c8dad03f617cc12a805902ca30ea094c11d002e1004702805d1b161954706829b097e10ec07d868b0d12380c1bc860d08fe039c24a85d90be21e846de8615071e372456a8dec80bb005c07d840101ce047424a85710caa38346c5829b02ba017402d8577086a380c23f9539018e366c089818880bb1a2c344868d00ba230208ec0170d161a34094811c80bb082402e83d6825b005c345868d023b0f2408e41299bfa1a2c34686ad0d5e161c00b83fb1c0a1954073848b02420324797411d84f6100c1fe8dee822f17c4011411584c60532085c01f1baa34c405f8dd2820717b430640f1803e1a9a073c67d0a11008e07380231a5608b46ce4023845e008a073c01f1a6236841158db0815f007c6d080fb00f205846be4099803e34c42018dce810b359c39c800a8093005c34680412bdd00ae0158d35009234aa01ec68b0d1a102c972402b807e00f46d2401f803e0214015867f062e0d9c18d401f803e19f41224085810a00ae01589310cfe026415682ab0635026634580af2a3e46140fd952b25da586404c80e11a550266057867d003e1be400b868b03f6461416991852c321a2c070405b8d5e57d200fc01f0d161a2433e860d082a142a021caeb1ac9007e00f805b0d1202bc34581fb1aae5974196804302d2379202dc0af0d161a2416e81fb0002152c575809912e6367a00fc05b003e0216ada82dd0a95016e00f802b815e00aa017c05b25c900ae34586890d1a07ec1938da3004b02ac575401f803e02bc357868b0cfe19f418b831b03f60c74156952b246a) (q (ReplayFast.packedGroup 6 0x136c0284007800e00bc9698105003218cc16c801f0762198a00fc00706760b6431984c713d202cc99a4007803202a4082800106760b6431980070242007c2b780330cc618ec26e80310a3601ca019c00701520cec319801f0ade1954b0e40078c660cec0198019000e041416c803f0082278c00f856700221a8c0f180a9041200049d480308083117c02040338152006419d82d9020a18cc02b8033004225b44408d450c8e198a003c33b020a18cc003811e807f198c0818084803300c401f910b098a246c00c403f85b24b4c1b9955d05b20dcc19d8105000218ec31985150eae0c7401f953b2a9a02fa01fc0a5020a000401f8629032203740828001006e0c9430080a0807f0414000803f03de029409a87f30eb64a5405c4135820a000401f81ef0fc600c201fc0371e8a01b2000c001007d01be000806e802b000400a405f8002017a04fc001013d003e000800e817b000405e41338002378201dc0010075028600080a082630004575412d80025402095c001105104a600087c4824b000453441238002299a090c001060104760008a5082370004a21411980021dd208bc0011181045600087d082270004ad8410d80025152085c00128990406000943881ff00044ca40fb8002241a07bc00113b503d60008bc281e300045b140eb80023142073c00117d5038e0008ba881bb00045e740d780022c62069c0011169033e0008b6e819b00045bf40cb80022382063c00117bd03160008c128187000459c40bf80022e6a05cc001183502be000893481570004597407f80022b42036c00115f501560008aac806f00045834031800230d4000803117d600dc68c800500da31e408285f90c0e0074050801719f220bc3498511163e3b2c105801112c601f2018c00d000b000402a8001163e00c401f806d18f227d42c780db00fe30d494a87570ea21fbc3b293e50142227c9e392070c8a2fac19f959102ee05f4008856509ae130c2a48121000a526203fc0010eea167466d406d8002070402acd19006f000461a953d00021bf4008824119f100d6000800d0ee9001e39f91a5006d000600380350156000402a85690b0201fc036812503f501fea9a86fd0c62011425d885310ee0cf4056829e80ab001c057803500aa20848ff80ab015201fa057c0ab015202ba05ac97d024603b2057c03500aa208c05580af0022040400e80ab000203ac5ae40af815600042b288b3015e01b2058c56f003d011e31c8598801718140a78179009a17fc0058047016a2de46348a83046252f45ec40478016053c02582090161002e02685110172181407185ff029e02fc0bc820903f6030ca5e800b16d603d4592400b8c560b0c9c3872d0ef6002c42280468187181407185ff143229d4326905d0c5600443f68100817f376428881ef01c502467ee80a9014e13a405b8090816b181468740af867a0112027c5f9001a3f74b0e806b0c0e408201fc03f14e254f437e8011009e30c2037c39b007e29c2027c24119e500fe68e8c31007e00442aa80af13ce152c172817d016a15ec59b8b85067602a4020863319e627e42b7804f03c601ba05ac2e5007e004435088470d7a4f1c3608be50c76028419f86930b5a552c9dd8769170a202405484cd19e500fe4f3854b01aa57c426e85830bc24f1c01f40af93ce152c06a95f10c0202bc00884dd0b06178401fc03f2c6e00149b340af93ce152c30080a10b5a1ca429480b5015e15c435e86c1186218ec19f82e5066608e451280a900824b6c2b740b58a960b7406b862119b61dd419d92db015a04ac12940af8b5a1ca4689854f0a52279caf886a1015e1edc5a287bf0ff204847a28b1b0c7633cc951949717ca054454740af8a52347400a9451217e02bc0548a24815f034c679402f8c7215ac017409989f2170204bc097013202bc12b90ab07fa42ba057d11107fa272a04cc09708060fdc4e582572165025e04c809704ae3a241fa8e828133398c12b8e80812709b404980991cc6098c70d4099812e098c71083f51c39025e73283f51cd5024e049840307ee2f9c85940939e860ff485582631e7d02260b588ba810b076420f801681030b4430781bf131213f41fa834080f70e7c12d4005800a0db203cc005138901de002809280e7001405a406b800a1bda02ec0052385016e002865080b3001413c4053800a26ea028c00512ed012600295a8808b00148f74043800a26e2020c0052ab500fe0028eac807b0014188402f800a4722015c005068d0096002865a804700141c5401f800a1ae2008c14f0022007c3028023038233ea011c045003d0046008801f0c0a0114630401f8022007c62f8c670022270c05c806b18ca015441085f500522d0200fc1c11a02001c008806b00aa207c4108cff043e33ec31191870b5602041cc831280230134000801f0422004200fc011184a007c0068d06803f007c0508b770c5607c494a80730ead007e5bb814f184a51342fc83031a0d00460008011009a2f5c6838b112c5a3432008c001020a0074008804d19ca04e40828b77139217e468680a1184a16b4af881210c762492008c04d029e51340828b7717ae0bfca3980dd1621002e0f59520800b0014005802f004a001401589ab0022206435880050016007c356873f00220a44011868b0d122bac0678048804b005c0118005007e378c0128ddf07ea) (ReplayFast.packedGroup 6 0x3f7400880170d6e053c0a0884700260034001814f004e008c00ac0a10002005401a802e80471af432a801d802600340a794bd03f60a7406c85da8037000c9448fdd00064a2404d95f1001a1e6421c80c908a6008430694bd010e0212009c0050026000c0a780330d4200e405080010c46008c44e801b020200a492c803b2bf604941d282af006d006e00980010036159c52386330192007405180d5015a18eca6485e7117d00a61cc95fa8047004c014814f00720004019810b276e078c01e86550cae011c0568022807b00a40098039000618340098633096e006c0334029829e18cc01480a7016100ee06286eb00d900e630580130c66000c0a78029014e3aecb1984e902e202dc05d8fdd0add00ce009814f005a02a406d402d806234440de94bd1519009607888ff0189008e05384e90341007e2b284d701ca123200ec89d148e02d200dc0af0062007c000400b82624eda002c005021e0014305800b000601dc197801d0a16006c00286050c16000c03b801700160cbc00e802309be14fc012873f09da049a012c0050016388c00dc0050c16000c03b800b0c0a0cbc00e8091003627f48d395f10046053c0b580790049001e2658505010209b404b8006804b07ec00b84311e0236341f7850b0102024c26580068047002c00280030c16135403b832f0a160076035950680370ba4005c04d00090026005860e800f2a845558aa516c22a9a002c00313fa0014009800301420014003832700120004011820b017e3a1407340058006028401885ad000a007400081310232409400d4005800602842d6814f0412001403f806100a9001600180a1000a030c055820b0d2604a4012947500f9009606782410b060042002c003014216b4002863103d2009407d80bf158e03f413480e30c760af404140258006028434994610eae1d443fd875d01e5001600180a1000a01b406280f5004a01a4193800701e251843a8875d115e0cfc018927501f9009600189fc800b00140098607002e053c001801d00660e740128209014200c42d6802d01ae031c0d894e3019a017c34980652bb6022c16282bf0e3e18f4a9c402d800a004c00e86070066005c01884ef005a0042019c09f019d00b60278004804b00140098607002e053c00e8031005a07a40668025019d00b600280130c0e005c00e8031029e035c01b802589de013c00840058002001409881ef0047001c0a780bc800b0004314800301425064000802303b60012011c0010c52000c05085a90b8a1fbc0a780d700fe1564851401b80364a5403f401bac5a001694a80be8007053c32293c7240e000c00d85f900460d443008017004a17fc08a800103f604c4b0e800500220434a4f85ab0fc61fa43f887f30fea1ea43ad8039073e10940a9807b212e112c12c812d036e0aa2012c0230bfe001a011c0030c8a006c2fc80230c6617fc0128663278e053c30094f302120344000808f000a4edc0f18110804b053c08040238006053c01182950bfe044c00093b70009008e30080230bfe07ec00d8131211e191485380010006481c9e385d9029e0094038873f1e1e00b4852800508f204b432187e3101a1fcc39882331b6e067c7f3402d8e92493a012c5ff0262000c08a81fb0036481c3228e5f002e00040168e8b00ea17ac2f8800f007a11341c4809902dd008e0fd85ff064e481c00d8023149a072c32286630d66053c01d80030262180400b830f065a009404480e9026602741e491b0804b191400d86630d6617fc17d8601000601640124023800617fc0988601240e0c9c187830b148e07ec00d93c70c8a17640a794f3249e03bc0118e5d20e23f9484e8063054a067c70b8053212d00b6036857300fd008e001801b03f617fc3008131064e0bec903830f278e291c9278025029e53cc077830b065a000432285d9005a4dbc011815a805b005c0168e63073e03c403681dd01d500b600b802d1fd23f841cf822d00d900b60318017033e209483f90770536385c1cf83f720f601b40df853d00b9009600b83c9022e3fa48499077104a398a00dc6010c8a5874af8801b0bf217fc0008003029e043490380110d46005c15e833f011e21443ea8115026246ec1cf80328037005c001814f003600b404d80d101be13249d380110bfe17e407b803101fe00041e684a122c5000e9038003055a0094318808f278e053c2ff803f05b6029c56082090bf201bc27489d701da12442338939006100fe9038003055a0094322803f06ca547c8c2961d049500fe2ff814f0c622b0410485f900de04c49db8030800700943189207011e19140a78663096212fc2ff85f910aa000401886a10c4616ac0018ac1051a082409893a0800718c432285ff0bf200040478663006216ac3508601029e1adc00189d701ee161c9d580d3218a14e400880cb0a9e079a001c6310c8a17fc04786630962481c25f8855006217e400080250c020d4c5238327007e4c7c001828700aa3a14061403f8c6219142ff8a47240e0d4c19382b7011e198c25884bf10aa17e401280a703f6000c7458054804b18c4903808f0c8a02542fc85ff000220e401f80c10cc6275c22f8451004a0d4c15b82b3064e00c42a386cf198a029c02a403f812a481c9e382ad020e1632019d19501d500be2df86a304121edc9d987bf0742012c00094b90119007e74280d28033))) (q (ReplayFast.packedGroup 3 0x2435f9061276e0cfc091811b056a04aa004c013000e016c19e860b0026003400081310cae000c0508035256e1fcc3ad8c1d0011001e009800d0a9a001c305803100160002004c2f9025e003a003c00d000657c400383ef0056002435f830b234e1832004c0070cae000caf883ef09be004c00681fd00423d240218017148e183402494bd027e23bc0438165001205d2003c6b70052009c0118013001a006c7ee8a4d0022005c0a7802f0d7e0054a5e91a7003a07ec14e830f0cc21164003850a802b4184009800d0006053c00a402f801a00a4001801b002e195400e860c80533f740a780f8804b1f1c01240238036) (q (ReplayFast.packedGroup 2 0x418435e833d008a2d74000800b001e00b406d8761003252f400f83d107d9003e0a7800300260034004800720c20cf402280170002003ca5e8d6e801f053c009800d0012001c830833d008a002c07093b680170824514871a800302840188001023a0404012400980260034001814f0c16028401880010262) (ReplayFast.packedGroup 1 0x14001800d0012000434f860c8003001c00085fb00b500060048017000e004c0068003029e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37881 : (runProg 6 (evenMask 217) (s37881,get4 s37881 0) p37881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3805,(R Z7233 u75 75),(R u1 Z3 1)⟩,⟨(R Z915 u90 90),(R Z4757 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1831,(R Z5522 u93 93),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6654,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4131 u84 84),Z7501,(R Z188 u84 84)⟩,⟨Z1118,Z4881,Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z5657,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6821,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4347,(R Z7629 u108 108),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1358,(R Z5151 u84 84),Z1358,Z1358⟩,⟨Z2187,Z5821,Z2187,Z2187⟩,⟨Z3424,Z6925,Z3424,Z3424⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4527,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1675 1),Z5298,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2437 127),(R (R Z6194 u28 28) u75 75),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3620,Z7090,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,Z7307,(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z4782,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R Z5561 u93 93),Z1871,Z1871⟩,⟨Z2772,(R Z6727 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u14 Z264 14),(R Z4162 u84 84),(R Z7524 u28 28),(R u14 Z264 14)⟩,⟨(R u7 Z1145 7),(R Z5063 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z5688,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6844 u28 28) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4396 u93 93),(R Z7691 u28 28),(R u65 Z422 65)⟩,⟨Z1430,Z5210,Z1430,Z1430⟩,⟨Z2261,Z5875,Z2261,Z2261⟩,⟨Z3498,Z6964,Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4568,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1726,Z5433,Z1726,Z1726⟩,⟨(R (R Z2504 u80 80) u128 128),Z6358,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3668,Z7120,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3895,Z7336,(R u1 Z41 1)⟩,⟨Z1041,(R Z4821 u93 93),Z1041,Z1041⟩,⟨Z1930,Z5593,Z1930,Z1930⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6753 u75 75),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4212,(R Z7568 u28 28),(R u7 Z306 7)⟩,⟨Z1187,(R Z5100 u84 84),Z1187,Z1187⟩,⟨(R u120 Z2073 120),Z5726,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6873,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z488 u78 78),Z4432,(R (R Z7737 u28 28) u108 108),(R Z488 u78 78)⟩,⟨Z1554,Z5239,Z1554,Z1554⟩,⟨Z2336,Z6026,Z2336,Z2336⟩,⟨Z3530,Z7010,Z3530,Z3530⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z4635 u117 117),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1755,(R Z5460 u117 117),Z1755,Z1755⟩,⟨Z2570,(R Z6454 u28 28),Z2570,Z2570⟩,⟨Z3712,Z7151,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,Z4010,Z7377,Z88⟩,⟨Z1086,Z4847,Z1086,Z1086⟩,⟨Z1968,Z5626,Z1968,Z1968⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6797,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4248,Z7597,(R u71 Z327 71)⟩,⟨Z1235,(R Z5125 u84 84),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5763,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3352,(R Z6897 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z555,Z4474,(R Z7799 u108 108),Z555⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5264 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6102 u75 75),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3575,(R Z7052 u75 75),Z3575,Z3575⟩⟩,⟨⟨Z859,(R Z4679 u117 117),Z859,Z859⟩,⟨(R Z1790 u43 43),Z5494,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2634 u52 52),(R Z6546 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3759,(R Z7202 u75 75),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R Z7243 u75 75),(R u1 Z7 1)⟩,⟨Z924,(R Z4762 u84 84),Z924,Z924⟩,⟨(R Z1844 u52 52),(R Z5527 u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2706 116),Z6686,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4136 u84 84) u93 93),Z7506,(R Z192 u84 84)⟩,⟨Z1124,Z4887,Z1124,Z1124⟩,⟨(R u71 Z2010 71),Z5664,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6825 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4370 u93 93),(R Z7639 u108 108),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),(R Z5165 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z5828 u117 117),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨Z3430,Z6946,Z3430,Z3430⟩⟩,⟨⟨(R Z651 u93 93),Z4535,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),Z5305,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2443 127),(R Z6214 u75 75),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3635,(R Z7097 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,Z7313,(R u65 Z28 65)⟩,⟨Z971,Z4803,Z971,Z971⟩,⟨Z1894,(R Z5567 u93 93),Z1894,Z1894⟩,⟨(R u62 Z2789 62),Z6735,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z285,(R Z4168 u84 84),Z7533,Z285⟩,⟨(R u71 Z1158 71),(R Z5068 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2054 u56 56),(R Z5694 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 Z3191 62),Z6851,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z440,(R Z4403 u93 93),(R Z7701 u108 108),Z440⟩,⟨(R (R Z1444 u84 84) u90 90),Z5215,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2295,Z5966,Z2295,Z2295⟩,⟨Z3505,(R Z6978 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),(R Z4575 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,Z5441,Z1734,Z1734⟩,⟨(R u57 Z2509 57),Z6378,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3677,Z7127,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3955,Z7345,(R u1 Z45 1)⟩,⟨Z1049,Z4827,Z1049,Z1049⟩,⟨Z1945,Z5601,Z1945,Z1945⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6758 u75 75),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4224,Z7580,(R u7 Z314 7)⟩,⟨Z1203,(R (R Z5107 u84 84) u93 93),Z1203,Z1203⟩,⟨Z2078,Z5732,Z2078,Z2078⟩,⟨Z3319,(R Z6884 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4443,(R Z7749 u28 28),(R (R Z492 u78 78) u90 90)⟩,⟨Z1574,Z5248,Z1574,Z1574⟩,⟨(R Z2346 u125 125),Z6038,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3545,Z7022,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),Z4644,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z5467,Z1759,Z1759⟩,⟨(R Z2585 u58 58),(R Z6478 u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3729,Z7158,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4019,(R Z7384 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),Z4853,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1973,Z5632,Z1973,Z1973⟩,⟨(R u57 Z2940 57),Z6801,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4322,Z7606,(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z5131 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2149,Z5769,Z2149,Z2149⟩,⟨Z3359,(R Z6903 u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z564 16),Z4486,(R Z7812 u108 108),(R u16 Z564 16)⟩,⟨Z1643,Z5271,Z1643,Z1643⟩,⟨(R u126 Z2386 126),Z6122,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3593,Z7057,Z3593,Z3593⟩⟩,⟨⟨(R u26 Z875 26),(R Z4695 u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u107 Z1799 107),Z5501,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2642 116),(R Z6566 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3775,(R Z7207 u75 75),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R Z7259 u75 75),(R u1 Z15 1)⟩,⟨Z938,(R Z4770 u93 93),Z938,Z938⟩,⟨(R u116 Z1850 116),(R Z5536 u93 93),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2725,(R Z6714 u75 75),Z2725,Z2725⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4146 u84 84),Z7513,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R Z4894 u117 117),Z1128,Z1128⟩,⟨(R u71 Z2018 71),(R Z5668 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6832,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4378 u93 93),Z7660,(R Z386 u80 80)⟩,⟨Z1378,(R Z5170 u84 84),Z1378,Z1378⟩,⟨Z2253,(R Z5839 u117 117),Z2253,Z2253⟩,⟨Z3456,Z6950,Z3456,Z3456⟩⟩,⟨⟨(R u14 Z657 14),Z4546,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1701 65),(R Z5420 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z6246,Z2459,Z2459⟩,⟨Z3645,Z7102,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R Z7322 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4808,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1919,(R Z5575 u93 93),Z1919,Z1919⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6741,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4176 u84 84) u117 117),Z7547,(R Z294 u78 78)⟩,⟨(R u71 Z1167 71),(R Z5090 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2059 120),(R Z5703 u117 117),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 Z3206 126),(R Z6859 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4414 u93 93),(R Z7708 u108 108),(R u14 Z453 14)⟩,⟨Z1464,(R Z5224 u93 93),Z1464,Z1464⟩,⟨Z2316,Z5986,Z2316,Z2316⟩,⟨Z3515,(R Z6988 u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z746 71),Z4584,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,Z5447,Z1741,Z1741⟩,⟨(R u57 Z2525 57),Z6406,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3692,(R Z7132 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R Z7355 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4834 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1954,Z5606,Z1954,Z1954⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6767,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4231,(R Z7588 u28 28),(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),(R (R Z5113 u84 84) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2102 57),Z5738,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3325,Z6889,Z3325,Z3325⟩⟩,⟨⟨(R Z518 u43 43),Z4450,(R (R Z7759 u28 28) u108 108),(R Z518 u43 43)⟩,⟨(R u127 Z1586 127),Z5253,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u62 Z2354 62),(R Z6062 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3563,(R Z7037 u75 75),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),Z4656,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5481,Z1763,Z1763⟩,⟨Z2596,Z6506,Z2596,Z2596⟩,⟨Z3737,(R Z7163 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,Z4026,Z7490,Z141⟩,⟨Z1103,Z4861,Z1103,Z1103⟩,⟨Z1977,Z5638,Z1977,Z1977⟩,⟨(R u57 Z2944 57),Z6809,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4331,Z7613,(R u7 Z335 7)⟩,⟨(R u26 Z1296 26),(R Z5136 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2159 u58 58),(R Z5775 u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3378,(R Z6911 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4494,(R Z7837 u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5285,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2401,Z6138,Z2401,Z2401⟩,⟨Z3608,Z7061,Z3608,Z3608⟩⟩,⟨⟨(R u26 Z882 26),Z4703,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1818,(R Z5511 u93 93),Z1818,Z1818⟩,⟨(R u116 Z2649 116),Z6606,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3782,(R (R Z7217 u28 28) u75 75),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R Z7278 u75 75),(R u65 Z19 65)⟩,⟨Z956,Z4774,Z956,Z956⟩,⟨Z1857,(R (R Z5547 u93 93) u117 117),Z1857,Z1857⟩,⟨Z2741,(R Z6721 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4151 u84 84),Z7517,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5059 u84 84) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z5682,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6840 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4383 u93 93),Z7673,(R u1 Z398 1)⟩,⟨(R (R Z1392 u75 75) u123 123),(R Z5176 u84 84),(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,⟨Z2257,(R Z5848 u117 117),Z2257,Z2257⟩,⟨Z3472,(R Z6955 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4560,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1712,(R (R Z5427 u93 93) u117 117),Z1712,Z1712⟩,⟨(R Z2475 u64 64),Z6271,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3656,Z7110,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,Z7332,(R u1 Z36 1)⟩,⟨Z1023,(R Z4816 u93 93),Z1023,Z1023⟩,⟨(R Z1923 u117 117),Z5588,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2818 126),Z6745,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4199 u93 93),Z7554,(R Z298 u78 78)⟩,⟨(R u71 Z1174 71),(R Z5095 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,Z5712,Z2069,Z2069⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z6865 u108 108),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4422,(R Z7719 u108 108),(R u26 (R u14 Z459 14) 26)⟩,⟨(R Z1472 u30 30),(R Z5233 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2323,Z6006,Z2323,Z2323⟩,⟨Z3522,(R Z6996 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z4628,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨Z1749,Z5452,Z1749,Z1749⟩,⟨(R u121 Z2547 121),Z6426,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3706,Z7145,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3997,(R Z7361 u28 28),(R u65 Z69 65)⟩,⟨Z1079,Z4842,Z1079,Z1079⟩,⟨Z1961,Z5612,Z1961,Z1961⟩,⟨(R u120 Z2914 120),Z6774,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4239 u117 117),(R Z7592 u28 28),(R u71 Z322 71)⟩,⟨(R u120 Z1223 120),(R Z5119 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2117 121),Z5745,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,Z6893,Z3333,Z3333⟩⟩,⟨⟨Z548,Z4463,Z7782,Z548⟩,⟨(R u127 Z1598 127),Z5260,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u62 Z2362 62),Z6082,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3569,(R (R Z7043 u28 28) u75 75),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z851 65),Z4667,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,Z5488,Z1771,Z1771⟩,⟨Z2613,Z6530,Z2613,Z2613⟩,⟨Z3750,(R (R Z7178 u28 28) u75 75),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z163,Z4044,Z7494,Z163⟩,⟨Z1110,Z4866,Z1110,Z1110⟩,⟨(R u7 Z1987 7),(R Z5648 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6813,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4342,Z7620,(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5144 u84 84) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2171,(R Z5784 u117 117),Z2171,Z2171⟩,⟨Z3386,Z6921,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z602 14),Z4508,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u1 Z1666 1),Z5292,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2430 127),(R Z6154 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3613,Z7082,Z3613,Z3613⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4753 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,(R Z5516 u93 93),Z1823,Z1823⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6630,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3787,(R (R Z7223 u75 75) u108 108),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R Z7240 u75 75),(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4758 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R Z5524 u93 93),Z1833,Z1833⟩,⟨(R u116 Z2700 116),(R Z6658 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z189,(R Z4132 u84 84),(R Z7502 u28 28),Z189⟩,⟨Z1119,Z4883,Z1119,Z1119⟩,⟨(R u7 Z1996 7),Z5658,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z6822,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4351,(R Z7633 u28 28),(R u7 Z344 7)⟩,⟨Z1360,(R Z5152 u84 84),Z1360,Z1360⟩,⟨(R Z2188 u108 108),Z5823,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3425,Z6926,Z3425,Z3425⟩⟩,⟨⟨(R Z647 u78 78),Z4528,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1680,(R Z5299 u117 117),Z1680,Z1680⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6202 u75 75),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3623,(R Z7091 u108 108),Z3623,Z3623⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,Z7308,(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R Z4799 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,(R (R Z5562 u93 93) u117 117),Z1876,Z1876⟩,⟨(R u62 Z2777 62),(R Z6731 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4163 u84 84),(R Z7525 u28 28),(R u14 Z265 14)⟩,⟨(R u7 Z1146 7),(R Z5065 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,(R Z5689 u117 117),Z2048,Z2048⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6847 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4399 u93 93),(R Z7696 u28 28),(R u65 Z430 65)⟩,⟨Z1439,Z5211,Z1439,Z1439⟩,⟨Z2262,Z5954,Z2262,Z2262⟩,⟨Z3500,Z6965,Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4570,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1728,Z5435,Z1728,Z1728⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),(R Z6362 u28 28),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3670,Z7121,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3903 u84 84),Z7337,(R u1 Z42 1)⟩,⟨Z1044,(R (R Z4822 u93 93) u117 117),Z1044,Z1044⟩,⟨Z1931,(R Z5594 u117 117),Z1931,Z1931⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z6754 u28 28) u75 75),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4215,Z7570,(R u7 Z308 7)⟩,⟨Z1193,(R (R Z5103 u84 84) u93 93),Z1193,Z1193⟩,⟨Z2074,Z5727,Z2074,Z2074⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z6874 u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4439,(R Z7741 u28 28),(R (R Z489 u78 78) u90 90)⟩,⟨Z1558,Z5241,Z1558,Z1558⟩,⟨(R Z2342 u125 125),Z6030,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3531,(R Z7012 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u16 Z777 16),(R Z4636 u117 117),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨(R (R Z2581 u52 52) u58 58),Z6462,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3713,Z7153,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4011,Z7378,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z4849,Z1088,Z1088⟩,⟨Z1969,Z5627,Z1969,Z1969⟩,⟨(R (R u120 Z2928 120) u128 128),Z6798,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4315 u93 93),Z7599,(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5127 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2126 121),(R Z5764 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z6898,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z557 16),Z4475,Z7803,(R u16 Z557 16)⟩,⟨Z1633,Z5266,Z1633,Z1633⟩,⟨(R u126 Z2377 126),Z6106,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3579,Z7054,Z3579,Z3579⟩⟩,⟨⟨Z864,(R Z4680 u117 117),Z864,Z864⟩,⟨(R Z1791 u43 43),(R Z5495 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2635 u52 52),(R Z6550 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3760,(R Z7203 u75 75),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R (R Z7244 u75 75) u108 108),(R u1 Z12 1)⟩,⟨Z926,(R Z4763 u84 84),Z926,Z926⟩,⟨Z1845,(R (R Z5528 u93 93) u117 117),Z1845,Z1845⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6690 u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z194,(R Z4138 u84 84),Z7507,Z194⟩,⟨Z1125,Z4889,Z1125,Z1125⟩,⟨(R u71 Z2012 71),Z5665,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4371 u93 93),(R Z7646 u28 28),(R u71 Z366 71)⟩,⟨Z1368,(R Z5166 u84 84),Z1368,Z1368⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z5830,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨Z3451,Z6947,Z3451,Z3451⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4536,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u65 Z1695 65),(R Z5308 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R (R Z6218 u75 75) u108 108),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3641,Z7099,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,Z7314,(R u65 Z29 65)⟩,⟨Z973,Z4805,Z973,Z973⟩,⟨Z1897,(R (R Z5568 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u62 Z2790 62),Z6737,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z286,(R Z4170 u84 84),Z7539,Z286⟩,⟨(R u71 Z1161 71),(R (R Z5069 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u56 56),Z5696,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6852 u108 108),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4404 u93 93),Z7705,(R u26 (R u14 Z446 14) 26)⟩,⟨(R Z1445 u84 84),Z5216,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2300,Z5974,Z2300,Z2300⟩,⟨Z3506,(R Z6982 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),(R Z4576 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨(R u57 Z2512 57),Z6382,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3689,(R Z7128 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3967,Z7346,(R u65 Z62 65)⟩,⟨(R Z1070 u93 93),Z4828,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1949,Z5602,Z1949,Z1949⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6759 u75 75),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,Z7581,(R u7 Z315 7)⟩,⟨(R Z1204 u56 56),(R (R Z5108 u84 84) u93 93),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2083,Z5733,Z2083,Z2083⟩,⟨Z3321,Z6885,Z3321,Z3321⟩⟩,⟨⟨Z514,Z4446,(R (R Z7750 u28 28) u108 108),Z514⟩,⟨(R Z1578 u63 63),Z5250,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2347 u125 125),Z6046,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3546,(R Z7023 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),Z4650,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z5468,Z1760,Z1760⟩,⟨(R (R Z2586 u52 52) u58 58),Z6490,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3732,(R Z7159 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4020,Z7385,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1100 u30 30),Z4854,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1974,Z5633,Z1974,Z1974⟩,⟨(R u57 Z2941 57),(R Z6802 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4324,Z7607,(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R Z5132 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,(R Z5770 u117 117),Z2151,Z2151⟩,⟨Z3372,(R Z6905 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z586,Z4488,(R Z7814 u108 108),Z586⟩,⟨(R Z1654 u128 128),Z5272,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2388 126),Z6126,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3594,(R Z7058 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z877,(R Z4696 u117 117),Z877,Z877⟩,⟨(R u107 Z1805 107),(R Z5504 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2643 116),Z6578,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3776,(R Z7209 u75 75),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R (R Z7268 u75 75) u108 108),(R u1 Z16 1)⟩,⟨Z940,Z4771,Z940,Z940⟩,⟨Z1851,(R Z5540 u93 93),Z1851,Z1851⟩,⟨Z2729,Z6715,Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4148 u84 84),Z7514,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z4896,Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5670,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z6833,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,(R Z4379 u93 93),Z7661,Z387⟩,⟨(R Z1389 u123 123),(R Z5172 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2254,Z5841,Z2254,Z2254⟩,⟨Z3458,Z6952,Z3458,Z3458⟩⟩,⟨⟨(R u14 Z661 14),Z4547,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u65 Z1703 65),(R Z5421 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u16 Z2461 16),Z6262,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3647,(R Z7103 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,Z7324,(R u65 Z33 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4809 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1920 u117 117),(R Z5579 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6742,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4182 u84 84),(R Z7548 u108 108),(R Z295 u78 78)⟩,⟨(R u71 Z1169 71),(R Z5091 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2064 120),Z5709,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3207 126),Z6862,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4415 u93 93),Z7712,(R u26 Z456 26)⟩,⟨(R Z1469 u30 30),(R Z5228 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,(R Z5990 u28 28),Z2318,Z2318⟩,⟨Z3517,(R Z6993 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),Z4623,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z5448,Z1743,Z1743⟩,⟨(R u121 Z2535 121),(R Z6410 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3694,(R (R Z7133 u28 28) u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,(R Z7356 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4836,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1955,Z5609,Z1955,Z1955⟩,⟨(R u120 Z2908 120),Z6768,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4235,(R Z7589 u28 28),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),(R Z5115 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2105 u43 43),(R Z5739 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3326,Z6890,Z3326,Z3326⟩⟩,⟨⟨(R Z519 u43 43),Z4451,(R (R Z7765 u28 28) u108 108),(R Z519 u43 43)⟩,⟨(R u127 Z1588 127),(R Z5254 u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 Z2356 62),Z6070,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3564,(R Z7039 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R Z4659 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,Z5483,Z1764,Z1764⟩,⟨(R u116 Z2599 116),Z6510,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3738,(R Z7167 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z160,Z4030,(R Z7491 u28 28),Z160⟩,⟨Z1104,Z4862,Z1104,Z1104⟩,⟨(R u7 Z1981 7),(R Z5639 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6810,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4332,(R Z7614 u108 108),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5138 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),Z5777,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3382,Z6918,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z4498 u117 117),(R Z7843 u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5287,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2423 u43 43),Z6139,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3609,Z7062,Z3609,Z3609⟩⟩,⟨⟨Z887,Z4704,Z887,Z887⟩,⟨Z1819,(R Z5513 u93 93),Z1819,Z1819⟩,⟨Z2655,Z6610,Z2655,Z2655⟩,⟨Z3783,(R Z7219 u75 75),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R (R Z7279 u75 75) u108 108),(R u65 Z20 65)⟩,⟨Z958,Z4776,Z958,Z958⟩,⟨(R u116 Z1860 116),(R Z5549 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2743,Z6723,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4152 u84 84),(R Z7518 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5060 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z5683 u117 117),Z2030,Z2030⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6841 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4384 u93 93),(R Z7674 u108 108),(R u1 Z402 1)⟩,⟨(R (R Z1393 u75 75) u123 123),(R Z5181 u84 84),(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,⟨Z2258,Z5855,Z2258,Z2258⟩,⟨Z3488,Z6958,Z3488,Z3488⟩⟩,⟨⟨Z705,Z4562,Z705,Z705⟩,⟨Z1718,(R Z5429 u93 93),Z1718,Z1718⟩,⟨Z2482,(R Z6278 u108 108),Z2482,Z2482⟩,⟨Z3658,Z7111,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R Z7333 u28 28),(R u1 Z37 1)⟩,⟨Z1028,(R Z4818 u93 93),Z1028,Z1028⟩,⟨Z1924,Z5590,Z1924,Z1924⟩,⟨Z2825,(R Z6748 u75 75),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),(R Z4200 u93 93),Z7556,(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R Z5096 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2070 120),(R Z5713 u117 117),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u127 Z3257 127),Z6869,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z470,Z4424,(R Z7723 u108 108),Z470⟩,⟨(R u126 Z1541 126),Z5235,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2325,Z6010,Z2325,Z2325⟩,⟨Z3524,Z7002,Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4630,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1750,Z5454,Z1750,Z1750⟩,⟨(R u121 Z2548 121),Z6430,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z7146,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3999,Z7364,(R u65 Z70 65)⟩,⟨Z1080,Z4843,Z1080,Z1080⟩,⟨Z1962,(R Z5613 u117 117),Z1962,Z1962⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6794,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4240 u117 117),(R (R Z7593 u28 28) u108 108),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),(R Z5120 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2119 121),(R Z5748 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3339,Z6894,Z3339,Z3339⟩⟩,⟨⟨Z550,Z4469,(R Z7783 u108 108),Z550⟩,⟨(R Z1600 u93 93),Z5261,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6086 u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3570,(R Z7046 u75 75),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z853 65),Z4668,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),Z5489,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2625,(R Z6534 u28 28),Z2625,Z2625⟩,⟨Z3754,(R Z7179 u75 75),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z164,(R Z4123 u84 84),Z7495,Z164⟩,⟨Z1113,Z4876,Z1113,Z1113⟩,⟨(R u7 Z1990 7),Z5653,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R Z6814 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4343,Z7622,(R u7 Z340 7)⟩,⟨Z1341,(R Z5146 u84 84),Z1341,Z1341⟩,⟨(R Z2183 u108 108),Z5817,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3388,(R Z6922 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u14 Z605 14),Z4515,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u1 Z1668 1),Z5293,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6166,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3615,Z7083,Z3615,Z3615⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4754 u84 84) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,(R (R Z5517 u93 93) u117 117),Z1825,Z1825⟩,⟨(R u116 Z2694 116),Z6634,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3789,(R Z7227 u75 75),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3808,(R Z7241 u75 75),(R u1 Z5 1)⟩,⟨Z917,(R Z4760 u84 84),Z917,Z917⟩,⟨Z1836,(R Z5525 u93 93),Z1836,Z1836⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6674 u108 108),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4134 u84 84) u93 93),Z7503,(R Z190 u84 84)⟩,⟨Z1121,Z4884,Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z5659 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6823,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4356 u117 117),Z7635,(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R (R Z5153 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2226 107),(R Z5824 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3427,Z6927,Z3427,Z3427⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4531,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1689 65),Z5301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2440 107),(R Z6206 u75 75),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3632,Z7095,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7309,(R u65 Z26 65)⟩,⟨(R Z968 u84 84),Z4801,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,(R Z5564 u93 93),Z1879,Z1879⟩,⟨(R u62 Z2780 62),Z6732,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4166 u84 84),(R Z7526 u28 28),(R u14 Z267 14)⟩,⟨(R u7 Z1148 7),(R Z5066 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,Z5691,Z2052,Z2052⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6848,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4400 u93 93),Z7697,(R u65 Z431 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5212,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2264 u43 43),Z5958,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3501,(R Z6972 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z4571,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z5437,Z1729,Z1729⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z6370,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,⟨Z3672,Z7122,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3914,Z7338,(R u1 Z43 1)⟩,⟨Z1046,(R Z4824 u93 93),Z1046,Z1046⟩,⟨Z1934,Z5596,Z1934,Z1934⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6756 u75 75),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4216,Z7572,(R u7 Z309 7)⟩,⟨Z1194,(R (R Z5104 u84 84) u93 93),Z1194,Z1194⟩,⟨(R u120 Z2075 120),(R Z5728 u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3317,(R Z6878 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z490 u90 90),Z4440,(R Z7742 u28 28),(R Z490 u90 90)⟩,⟨Z1564,(R Z5243 u117 117),Z1564,Z1564⟩,⟨(R Z2344 u125 125),Z6031,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3533,Z7016,Z3533,Z3533⟩⟩,⟨⟨(R u16 Z783 16),Z4642,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1757,Z5465,Z1757,Z1757⟩,⟨(R (R Z2582 u52 52) u58 58),Z6470,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3715,(R Z7154 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4012,(R Z7379 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,Z4851,Z1095,Z1095⟩,⟨Z1971,(R Z5628 u117 117),Z1971,Z1971⟩,⟨(R u57 Z2938 57),Z6799,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4316 u93 93),(R Z7601 u108 108),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5128 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,⟨Z3355,Z6900,Z3355,Z3355⟩⟩,⟨⟨(R u16 Z559 16),Z4476,(R Z7804 u108 108),(R u16 Z559 16)⟩,⟨Z1634,Z5269,Z1634,Z1634⟩,⟨(R u126 Z2380 126),Z6114,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3589,Z7055,Z3589,Z3589⟩⟩,⟨⟨(R u26 Z866 26),Z4687,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u107 Z1793 107),Z5497,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2637 u52 52),(R (R Z6554 u28 28) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3762,(R Z7204 u75 75),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R (R Z7251 u28 28) u75 75),(R u1 Z13 1)⟩,⟨Z932,(R (R Z4764 u84 84) u117 117),Z932,Z932⟩,⟨(R u116 Z1847 116),(R Z5530 u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6698 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4139 u84 84),(R Z7508 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R Z4890 u117 117),Z1126,Z1126⟩,⟨(R u71 Z2013 71),Z5666,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6830,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4372 u93 93),(R (R Z7648 u28 28) u108 108),(R u71 Z367 71)⟩,⟨Z1369,(R Z5167 u84 84),Z1369,Z1369⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R Z5833 u117 117),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨Z3452,Z6948,Z3452,Z3452⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4539 u117 117),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u65 Z1698 65),(R Z5418 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6230 u75 75),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3642,Z7100,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7320,(R u65 Z30 65)⟩,⟨Z976,Z4806,Z976,Z976⟩,⟨Z1898,(R Z5570 u93 93),Z1898,Z1898⟩,⟨(R u62 Z2792 62),(R Z6738 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z289,(R Z4171 u84 84),Z7541,Z289⟩,⟨(R u71 Z1163 71),(R Z5071 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2056 u56 56),(R Z5698 u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z3204 126),Z6856,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4407 u93 93) u117 117),Z7706,(R u14 Z447 14)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5218 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2302,Z5978,Z2302,Z2302⟩,⟨Z3509,Z6985,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z725 7),Z4582,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1738,Z5444,Z1738,Z1738⟩,⟨(R u57 Z2518 57),(R Z6386 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3690,(R Z7129 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3978 u84 84),Z7347,(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),Z4831,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1950,Z5603,Z1950,Z1950⟩,⟨(R u127 Z2868 127),(R (R Z6760 u75 75) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4228,Z7582,(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),(R (R Z5109 u84 84) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2089 57),(R Z5734 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z6887,Z3322,Z3322⟩⟩,⟨⟨(R Z515 u43 43),Z4447,(R Z7754 u28 28),(R Z515 u43 43)⟩,⟨Z1584,Z5251,Z1584,Z1584⟩,⟨Z2348,Z6050,Z2348,Z2348⟩,⟨Z3547,Z7026,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),Z4654,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z5469 u117 117),Z1761,Z1761⟩,⟨(R u116 Z2589 116),(R Z6494 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3733,Z7160,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4022,Z7387,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),(R Z4855 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1975,(R Z5634 u117 117),Z1975,Z1975⟩,⟨(R u57 Z2942 57),Z6807,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4328,(R Z7608 u108 108),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),(R Z5133 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2154,Z5772,Z2154,Z2154⟩,⟨Z3373,(R Z6906 u75 75),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z4490,(R Z7823 u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5273 u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u126 Z2391 126),(R Z6130 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3595,Z7059,Z3595,Z3595⟩⟩,⟨⟨(R u26 Z878 26),Z4701,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u107 Z1808 107),(R Z5509 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2645 116),(R Z6586 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3778,(R (R Z7211 u75 75) u108 108),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R Z7272 u75 75),(R u1 Z17 1)⟩,⟨Z942,Z4772,Z942,Z942⟩,⟨(R u116 Z1854 116),(R Z5543 u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2735,Z6717,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4149 u84 84),Z7515,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4899 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z5680,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z6834,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),(R Z4380 u93 93),(R Z7663 u108 108),(R u1 Z389 1)⟩,⟨(R (R Z1390 u75 75) u123 123),(R Z5173 u84 84),(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,⟨Z2255,(R Z5843 u117 117),Z2255,Z2255⟩,⟨Z3469,Z6953,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4548,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u65 Z1704 65),(R Z5424 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u16 Z2463 16),Z6266,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3649,Z7106,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7325,(R u65 Z34 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4813 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1921 u117 117),(R (R Z5582 u93 93) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2815 126),Z6743,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,(R Z4184 u84 84),Z7552,Z296⟩,⟨(R u71 Z1171 71),(R Z5092 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,Z5710,Z2067,Z2067⟩,⟨(R u126 Z3208 126),Z6863,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4416 u93 93),(R Z7714 u108 108),(R u26 (R u14 Z457 14) 26)⟩,⟨(R Z1470 u30 30),(R Z5229 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,Z5998,Z2319,Z2319⟩,⟨Z3519,(R Z6994 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4624,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1744,Z5449,Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z6418,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,Z7139,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3994 u93 93),(R Z7357 u28 28),(R u65 Z67 65)⟩,⟨Z1076,Z4838,Z1076,Z1076⟩,⟨Z1957,Z5610,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6772,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4236,(R Z7590 u28 28),(R u71 Z320 71)⟩,⟨(R u120 Z1217 120),(R Z5116 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5741,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3327,(R Z6891 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z546,Z4452,Z7776,Z546⟩,⟨(R u127 Z1589 127),Z5256,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6074,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3566,(R Z7040 u75 75),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),(R Z4660 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z5484 u117 117),Z1765,Z1765⟩,⟨(R u116 Z2602 116),Z6514,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3739,(R Z7174 u75 75),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z161,Z4031,Z7492,Z161⟩,⟨Z1105,Z4863,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z5641,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6811,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4339,Z7618,(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5141 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2161 u58 58),(R Z5779 u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3384,Z6919,Z3384,Z3384⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4500 u117 117),(R Z7845 u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1659,(R Z5288 u117 117),Z1659,Z1659⟩,⟨(R (R Z2426 u43 43) u63 63),Z6146,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3610,Z7063,Z3610,Z3610⟩⟩,⟨⟨Z897,(R Z4716 u117 117),Z897,Z897⟩,⟨Z1820,(R Z5514 u93 93),Z1820,Z1820⟩,⟨Z2658,(R Z6614 u108 108),Z2658,Z2658⟩,⟨Z3784,(R Z7221 u75 75),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7282 u75 75),(R u65 Z21 65)⟩,⟨Z961,Z4778,Z961,Z961⟩,⟨(R u116 Z1863 116),(R Z5559 u93 93),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2744,Z6724,Z2744,Z2744⟩⟩,⟨⟨Z247,(R Z4158 u84 84),Z7521,Z247⟩,⟨(R u7 Z1141 7),(R Z5061 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2032,Z5685,Z2032,Z2032⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6842 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4392 u93 93),Z7675,(R u65 Z418 65)⟩,⟨Z1426,(R Z5185 u84 84),Z1426,Z1426⟩,⟨Z2259,(R Z5858 u117 117),Z2259,Z2259⟩,⟨Z3489,Z6959,Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4564,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1723,Z5431,Z1723,Z1723⟩,⟨(R (R Z2501 u108 108) u128 128),Z6350,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3661,Z7112,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7334,(R u1 Z38 1)⟩,⟨Z1032,(R Z4819 u93 93),Z1032,Z1032⟩,⟨Z1925,Z5591,Z1925,Z1925⟩,⟨Z2837,(R Z6750 u75 75),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z304 7),Z4203,(R Z7557 u108 108),(R u7 Z304 7)⟩,⟨Z1182,(R Z5097 u84 84),Z1182,Z1182⟩,⟨Z2071,Z5715,Z2071,Z2071⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z6870 u108 108),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z481,Z4429,(R Z7727 u108 108),Z481⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5236,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2332,(R Z6014 u108 108),Z2332,Z2332⟩,⟨Z3525,Z7003,Z3525,Z3525⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4631,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1752,Z5457,Z1752,Z1752⟩,⟨(R Z2556 u117 117),(R Z6434 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3708,Z7147,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,Z7370,(R u65 Z71 65)⟩,⟨Z1082,Z4844,Z1082,Z1082⟩,⟨Z1963,Z5615,Z1963,Z1963⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6795,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4246,(R Z7594 u28 28),(R u71 Z325 71)⟩,⟨(R u120 Z1228 120),(R Z5121 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5761,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3341,Z6895,Z3341,Z3341⟩⟩,⟨⟨(R u16 Z551 16),Z4472,(R Z7787 u108 108),(R u16 Z551 16)⟩,⟨Z1606,Z5262,Z1606,Z1606⟩,⟨(R u62 Z2365 62),Z6090,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3572,(R Z7047 u75 75),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),Z4674,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5490 u117 117),Z1788,Z1788⟩,⟨Z2630,(R Z6538 u28 28),Z2630,Z2630⟩,⟨Z3756,(R Z7181 u75 75),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z166,(R Z4124 u84 84),(R Z7497 u108 108),Z166⟩,⟨Z1114,Z4878,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5655,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6818,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4344,(R Z7623 u108 108),(R u7 Z341 7)⟩,⟨Z1353,(R Z5149 u84 84),Z1353,Z1353⟩,⟨(R Z2185 u108 108),Z5818,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3390,Z6923,Z3390,Z3390⟩⟩,⟨⟨(R u14 Z609 14),Z4516,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1672 1),(R Z5294 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2434 107),(R Z6178 u75 75),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3616,Z7084,Z3616,Z3616⟩⟩,⟨⟨(R Z913 u84 84),(R Z4755 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R Z5519 u93 93),Z1827,Z1827⟩,⟨(R u116 Z2695 116),(R Z6638 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3801,(R Z7230 u75 75),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3809,(R Z7242 u75 75),(R u1 Z6 1)⟩,⟨Z922,(R Z4761 u84 84),Z922,Z922⟩,⟨(R Z1839 u52 52),(R Z5526 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6678,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4135 u84 84) u93 93),Z7504,(R Z191 u84 84)⟩,⟨Z1123,(R Z4885 u117 117),Z1123,Z1123⟩,⟨(R u71 Z2007 71),Z5661,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6824,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4364,Z7637,(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R Z5155 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5826,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3428,(R Z6928 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4532,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5303 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2441 127),(R Z6210 u75 75),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3633,Z7096,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7310 u28 28),(R u65 Z27 65)⟩,⟨Z969,Z4802,Z969,Z969⟩,⟨Z1893,(R Z5566 u93 93),Z1893,Z1893⟩,⟨(R u62 Z2781 62),Z6734,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z270,(R Z4167 u84 84),(R Z7530 u28 28),Z270⟩,⟨(R u7 Z1149 7),(R Z5067 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u56 56),Z5693,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3181 62),Z6850,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4402 u93 93),Z7699,(R Z436 u75 75)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5214,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2267 u43 43),(R Z5962 u75 75),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3503,Z6976,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),Z4572,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1731,(R Z5439 u117 117),Z1731,Z1731⟩,⟨Z2507,Z6374,Z2507,Z2507⟩,⟨Z3675,(R Z7124 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3918 u93 93),(R Z7339 u108 108),(R u1 Z44 1)⟩,⟨Z1047,Z4826,Z1047,Z1047⟩,⟨Z1937,Z5598,Z1937,Z1937⟩,⟨(R u120 Z2858 120),(R Z6757 u75 75),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4223,(R Z7578 u28 28),(R u7 Z310 7)⟩,⟨Z1199,(R (R Z5105 u84 84) u93 93),Z1199,Z1199⟩,⟨(R u120 Z2076 120),Z5730,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3318,(R Z6880 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4441,(R Z7743 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨Z1565,Z5247,Z1565,Z1565⟩,⟨(R Z2345 u125 125),(R Z6034 u75 75),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3534,(R Z7018 u108 108),Z3534,Z3534⟩⟩,⟨⟨Z811,Z4643,Z811,Z811⟩,⟨Z1758,Z5466,Z1758,Z1758⟩,⟨(R (R Z2584 u52 52) u58 58),Z6474,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3725,Z7155,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4018,Z7383,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1097 u30 30),Z4852,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1972,Z5630,Z1972,Z1972⟩,⟨(R u57 Z2939 57),Z6800,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4319,Z7605,(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5130 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2141,Z5768,Z2141,Z2141⟩,⟨Z3357,(R Z6901 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z561,Z4482,(R Z7808 u108 108),Z561⟩,⟨Z1637,Z5270,Z1637,Z1637⟩,⟨(R u126 Z2382 126),Z6118,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3591,Z7056,Z3591,Z3591⟩⟩,⟨⟨(R u26 Z873 26),Z4688,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u107 Z1796 107),(R Z5499 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2638 u52 52),(R Z6558 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3763,(R (R Z7205 u28 28) u75 75),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R (R (R Z7253 u28 28) u75 75) u108 108),(R u1 Z14 1)⟩,⟨Z935,(R Z4766 u84 84),Z935,Z935⟩,⟨Z1848,(R Z5535 u93 93),Z1848,Z1848⟩,⟨Z2722,Z6713,Z2722,Z2722⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4142 u84 84),(R Z7512 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,Z4892,Z1127,Z1127⟩,⟨(R u71 Z2016 71),Z5667,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6831,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4374 u93 93),Z7654,(R u71 Z370 71)⟩,⟨Z1372,(R (R Z5168 u84 84) u117 117),Z1372,Z1372⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z5838,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨Z3454,(R Z6949 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z4540 u117 117),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R u65 Z1700 65),(R Z5419 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6238,Z2454,Z2454⟩,⟨Z3644,Z7101,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7321,(R u65 Z31 65)⟩,⟨Z982,Z4807,Z982,Z982⟩,⟨Z1902,(R (R Z5573 u93 93) u117 117),Z1902,Z1902⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6740,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z292,(R Z4172 u84 84),(R Z7542 u108 108),Z292⟩,⟨(R u71 Z1165 71),(R (R Z5088 u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z5700,Z2058,Z2058⟩,⟨(R u126 Z3205 126),Z6858,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z4408 u93 93) u117 117),Z7707,(R u26 (R u14 Z452 14) 26)⟩,⟨Z1461,Z5220,Z1461,Z1461⟩,⟨Z2310,Z5982,Z2310,Z2310⟩,⟨Z3512,Z6986,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z745 71),Z4583,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,Z5446,Z1740,Z1740⟩,⟨(R u57 Z2521 57),Z6390,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3691,(R Z7131 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3979 u84 84),(R Z7354 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4832,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1951,(R Z5604 u117 117),Z1951,Z1951⟩,⟨(R u127 Z2869 127),Z6766,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4230,(R Z7584 u108 108),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2100 57),Z5736,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3323,Z6888,Z3323,Z3323⟩⟩,⟨⟨(R Z517 u43 43),Z4448,(R (R Z7755 u28 28) u108 108),(R Z517 u43 43)⟩,⟨Z1585,Z5252,Z1585,Z1585⟩,⟨(R u62 Z2351 62),Z6058,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3550,(R Z7031 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),Z4655,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5471,Z1762,Z1762⟩,⟨(R u116 Z2590 116),Z6502,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3735,Z7162,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4023,Z7489,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),Z4857,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1976,Z5636,Z1976,Z1976⟩,⟨(R u57 Z2943 57),(R Z6808 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z334,Z4330,Z7612,Z334⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5134 u84 84) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2157 u58 58),Z5774,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3375,(R Z6910 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),Z4492,(R Z7827 u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5275,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2396 u78 78),Z6134,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3596,Z7060,Z3596,Z3596⟩⟩,⟨⟨(R u26 Z879 26),Z4702,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1814,(R Z5510 u93 93),Z1814,Z1814⟩,⟨(R u116 Z2646 116),Z6602,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3780,(R Z7216 u75 75),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R (R Z7274 u75 75) u108 108),(R u1 Z18 1)⟩,⟨Z943,Z4773,Z943,Z943⟩,⟨(R u116 Z1856 116),(R Z5544 u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2740,Z6719,Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4150 u84 84),Z7516,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5058 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5681,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6835 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4382 u93 93),(R Z7669 u108 108),(R u1 Z396 1)⟩,⟨(R (R Z1391 u75 75) u123 123),(R (R Z5174 u84 84) u117 117),(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨Z2256,Z5845,Z2256,Z2256⟩,⟨Z3471,Z6954,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4558,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1706,(R Z5425 u93 93),Z1706,Z1706⟩,⟨(R u16 Z2472 16),Z6270,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3651,Z7107,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z7326,Z35⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4815 u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1922 u117 117),Z5587,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2816 126),(R Z6744 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z297 u78 78),Z4196,(R Z7553 u108 108),(R Z297 u78 78)⟩,⟨(R u71 Z1172 71),(R Z5094 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2068 120),Z5711,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3209 126),Z6864,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u14 Z458 14),Z4421,Z7718,(R u14 Z458 14)⟩,⟨(R Z1471 u30 30),(R (R Z5231 u93 93) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,Z6002,Z2320,Z2320⟩,⟨Z3521,(R Z6995 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4626,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1746,(R Z5450 u117 117),Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6422,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3703,(R Z7141 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3996 u93 93),(R (R Z7358 u28 28) u108 108),(R u65 Z68 65)⟩,⟨Z1077,Z4839,Z1077,Z1077⟩,⟨Z1959,Z5611,Z1959,Z1959⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6773,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4238 u117 117),(R Z7591 u28 28),(R u71 Z321 71)⟩,⟨Z1222,(R Z5117 u84 84),Z1222,Z1222⟩,⟨(R u121 Z2115 121),(R Z5743 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,Z6892,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z547 16),Z4462,(R Z7778 u108 108),(R u16 Z547 16)⟩,⟨(R u127 Z1597 127),Z5258,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u62 Z2360 62),Z6078,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3568,(R Z7041 u75 75),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),Z4666,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,Z5486,Z1768,Z1768⟩,⟨Z2611,(R Z6518 u108 108),Z2611,Z2611⟩,⟨Z3741,(R Z7176 u75 75),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z162,Z4042,Z7493,Z162⟩,⟨Z1108,(R Z4864 u117 117),Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z5645,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6812,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4340,(R Z7619 u108 108),(R u7 Z338 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5142 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2162 u58 58),Z5781,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3385,Z6920,Z3385,Z3385⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨(R u1 Z1663 1),Z5290,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2428 107),Z6150,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3611,(R Z7064 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z909,(R Z4751 u84 84),Z909,Z909⟩,⟨Z1822,(R Z5515 u93 93),Z1822,Z1822⟩,⟨(R Z2665 u123 123),Z6626,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3786,(R Z7222 u75 75),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R (R Z7283 u75 75) u108 108),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),Z4779,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1866 u108 108),(R Z5560 u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2745,Z6725,Z2745,Z2745⟩⟩,⟨⟨(R u14 Z262 14),(R Z4160 u84 84),(R Z7523 u28 28),(R u14 Z262 14)⟩,⟨(R u7 Z1143 7),(R Z5062 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,Z5687,Z2035,Z2035⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z6843 u28 28),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4394 u93 93),Z7677,(R u65 Z421 65)⟩,⟨Z1427,(R (R Z5188 u84 84) u117 117),Z1427,Z1427⟩,⟨Z2260,(R Z5864 u117 117),Z2260,Z2260⟩,⟨Z3491,(R Z6961 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4566,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1724,Z5432,Z1724,Z1724⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6354,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3663,(R Z7114 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7335,(R u1 Z39 1)⟩,⟨Z1038,(R Z4820 u93 93),Z1038,Z1038⟩,⟨Z1928,Z5592,Z1928,Z1928⟩,⟨(R Z2848 u56 56),(R Z6751 u75 75),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4211,(R Z7561 u108 108),(R u7 Z305 7)⟩,⟨Z1183,(R (R Z5098 u84 84) u117 117),Z1183,Z1183⟩,⟨(R u120 Z2072 120),Z5725,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6871,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4431,(R Z7735 u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨Z1553,Z5237,Z1553,Z1553⟩,⟨Z2334,Z6018,Z2334,Z2334⟩,⟨Z3527,Z7009,Z3527,Z3527⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4632,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1753,Z5458,Z1753,Z1753⟩,⟨Z2560,(R Z6435 u108 108),Z2560,Z2560⟩,⟨Z3710,(R Z7148 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z87,Z4006,Z7371,Z87⟩,⟨Z1083,(R Z4845 u117 117),Z1083,Z1083⟩,⟨Z1965,Z5625,Z1965,Z1965⟩,⟨(R u120 Z2920 120),(R Z6796 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4247,(R Z7596 u28 28),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R (R Z5123 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5762,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3351,Z6896,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z553 16),Z4473,Z7798,(R u16 Z553 16)⟩,⟨(R u16 Z1614 16),Z5263,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6098,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3574,(R (R Z7049 u75 75) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z856 65),Z4675,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u43 43),Z5492,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2632,(R Z6542 u28 28),Z2632,Z2632⟩,⟨Z3757,(R Z7182 u75 75),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z185,(R Z4130 u84 84),Z7500,Z185⟩,⟨Z1116,(R Z4879 u117 117),Z1116,Z1116⟩,⟨(R u7 Z1993 7),Z5656,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),(R Z6819 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4346,(R Z7627 u108 108),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1355,(R Z5150 u84 84),Z1355,Z1355⟩,⟨(R Z2186 u108 108),(R Z5819 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3422,Z6924,Z3422,Z3422⟩⟩,⟨⟨Z615,Z4524,Z615,Z615⟩,⟨(R u1 Z1674 1),Z5296,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2435 127),(R Z6190 u75 75),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3619,Z7089,Z3619,Z3619⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4756 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1829,(R Z5521 u93 93),Z1829,Z1829⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6650,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3803,(R Z7232 u75 75),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37881 ok37881)
