import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s31409 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 1035927976698888232) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 828752500516749320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 999913473465630800) (lf 16040878283) (lf 16040878283))) (node (node (lf 614411) (lf 125353654517818) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 981879282807078956) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 6272586616372495335436) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 10134659219) (lf 900819985864507416) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 116553870213178) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 6272631657866327261206) (lf 66526426865737) (lf 66526426865737)) (lf 3490073)) (node (node (lf 6241361947) (lf 774704902110019612) (lf 6241361947) (lf 6241361947)) (node (lf 97926090784102505085681668) (lf 8486457146985404858440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1004422578034032798) (lf 7969786164642314584102) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490125))) (node (node (node (lf 1597579) (lf 136348770959384) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 126450682822696) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 7010555456314998652936) (lf 44535388872717) (lf 44535388872717)) (lf 1958095)) (node (node (lf 112711552966797) (lf 981896874993221639) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 8486484153190006341676) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 7453250294686092181516) (lf 14698569875) (lf 14698569875)) (lf 958573)) (node (node (lf 117108525670547) (lf 109955995140120) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638710399003) (lf 1035940071326974010) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 7969849206241004863510) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 253975) (lf 85766202408988) (lf 253975) (lf 253975)) (node (lf 125908377247941) (lf 9150548943038434689100) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876195) (lf 972868785957175334) (lf 1876195) (lf 1876195)) (lf 3391835))) (node (node (node (lf 9463472261) (lf 9328656424) (lf 9463472261) (lf 9463472261)) (node (lf 10920940892388331929636) (lf 1026937269984591912) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 990904631520952460) (lf 7969876220142187741192) (lf 990904631520952460) (lf 990904631520952460)) (lf 958547)) (node (node (lf 1433745) (lf 85766202163224) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 963870381587300406) (lf 97318457409680) (lf 97318457409680)) (node (lf 972894631594852500) (lf 909804097522712588) (lf 972894631594852500) (lf 972894631594852500)) (lf 3318163)) (node (node (lf 100066162565266) (lf 963882476215304216) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362592303) (lf 981894675969933376) (lf 4362592303) (lf 4362592303)) (node (lf 999920078253867210) (lf 909828290133966874) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309873)) (node (node (lf 4362330141) (lf 1116978477548437532) (lf 4362330141) (lf 4362330141)) (node (lf 15503909071) (lf 8486484176279750525014) (lf 15503909071) (lf 15503909071)) (node (lf 107598678076773038304034852) (lf 8191327243009885143088) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424615))) (node (node (node (lf 79790579942186610048679940) (lf 100059853537291) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538393350157) (lf 8043600165833586163756) (lf 33538393350157) (lf 33538393350157)) (node (lf 1827023) (lf 7010429357724455305228) (lf 1827023) (lf 1827023)) (lf 958565)) (node (node (lf 5435957257) (lf 117653515862040) (lf 5435957257) (lf 5435957257)) (node (lf 101167016476820) (lf 9150503894947532996662) (lf 101167016476820) (lf 101167016476820)) (node (lf 16577716439) (lf 7010510426915794632724) (lf 16577716439) (lf 16577716439)) (lf 3162383)) (node (node (lf 1269787) (lf 1117018059967332376) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1026938369496236096) (lf 1614019) (lf 1614019)) (node (lf 14832853205) (lf 7969786163542802956324) (lf 14832853205) (lf 14832853205)) (lf 3440961)) (node (node (lf 15235063971) (lf 8412697168098940895260) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 7453151213295266594824) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726941351) (lf 7969876249829001691198) (lf 135805726941351) (lf 135805726941351)) (lf 3473785)))) (node (node (node (node (lf 155659) (lf 85771235328024) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 116553870164008) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 8191093033839028895752) (lf 13893214411) (lf 13893214411)) (lf 15973761226)) (node (node (lf 1663115) (lf 112159514787904) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 7527172396562072010796) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 7453178237092054122508) (lf 5704933395) (lf 5704933395)) (lf 2039929)) (node (node (lf 10403111059) (lf 1026920777309929496) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 126450682822714) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 738672809240461334) (lf 5973286937) (lf 5973286937)) (lf 3244315)) (node (node (lf 85837127663780156267462668) (lf 8412490002516081475612) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112713432342723) (lf 8486466154184659615816) (lf 112713432342723) (lf 112713432342723)) (node (lf 1004422578034032798) (lf 882806693175001126) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293521))) (node (node (node (lf 873787397950750852) (lf 85771235573788) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 126456052433063) (lf 963880277192015912) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724082885) (lf 8781442887394336833544) (lf 114912724082885) (lf 114912724082885)) (lf 16040911055)) (node (node (lf 139275) (lf 981901273039798283) (lf 139275) (lf 139275)) (node (lf 8781505959783715651750) (lf 100059853570102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632900) (lf 7010555458514021908492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1711431637323710524)) (node (node (lf 14295474325) (lf 119852807749656) (lf 14295474325) (lf 14295474325)) (node (lf 11584834534455803985946) (lf 1026937269984591930) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287955625000986) (lf 7969876227838769135638) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522857)) (node (node (lf 4228112411) (lf 963856087936090140) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 9150611993433217990732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 792726999885283370) (lf 15504007363) (lf 15504007363)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 136348770959400) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1035945568885194792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 8191327221019652587528) (lf 6376005711) (lf 6376005711)) (lf 811091)) (node (node (lf 1695883) (lf 963856087935844376) (lf 1695883) (lf 1695883)) (node (lf 3959840787) (lf 1116992771199598646) (lf 3959840787) (lf 3959840787)) (node (lf 52232775720983) (lf 7010438369321756573716) (lf 52232775720983) (lf 52232775720983)) (lf 3383707)) (node (node (lf 963870386419851410) (lf 963886874261880856) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 96111964126363120197550110) (lf 954875276826345536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999919527894007962) (lf 6494001601647080685604) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522871)) (node (node (lf 532509) (lf 8486403079600620503068) (lf 532509) (lf 532509)) (node (lf 126458200178888) (lf 9150621013826612281444) (lf 126458200178888) (lf 126458200178888)) (node (lf 125909249589412) (lf 909831590682116158) (lf 125909249589412) (lf 125909249589412)) (lf 3342697))) (node (node (node (lf 79791760605869320014209030) (lf 981884780365135883) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90673421238057828838834188) (lf 900814488306401324) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465225) (lf 7969660049559096819724) (lf 5436465225) (lf 5436465225)) (lf 8121147495)) (node (node (lf 9731940489) (lf 136347495235608) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 8486457137089800208438) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 855785094202769428) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 85232590957989897410068490) (lf 85765799608348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1663171) (lf 1035947767908483136) (lf 1663171) (lf 1663171)) (node (lf 14832803997) (lf 101166076461092) (lf 14832803997) (lf 14832803997)) (lf 3195205)) (node (node (lf 12013887651) (lf 94561892663336) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 6051207670890045292552) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 936853183077679166) (lf 66527500755045) (lf 66527500755045)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 4295163915) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 126450682773544) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698537163) (lf 828753600028393480) (lf 14698537163) (lf 14698537163)) (lf 7315693645)) (node (node (lf 81000833945388945089052676) (lf 117653516058635) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 9150485875051465343020) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 7010501415318493364236) (lf 14430150867) (lf 14430150867)) (lf 1693419988130267224)) (node (node (lf 14161240211) (lf 109955995090968) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 981894675969933370) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043093) (lf 6494019608349008805910) (lf 136903762043093) (lf 136903762043093)) (lf 3391773)) (node (node (lf 121506572181645) (lf 819740898383806492) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311491) (lf 9150611991234194735176) (lf 125907840311491) (lf 125907840311491)) (node (lf 778329) (lf 999900283486847014) (lf 778329) (lf 778329)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 918820090991050763) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 954875276826345512) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 972878683709308936) (lf 112713566560397) (lf 112713566560397)) (lf 16040730801)) (node (node (lf 385035) (lf 1035947770391609434) (lf 385035) (lf 385035)) (node (lf 35737416605737) (lf 963870381587251254) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530437) (lf 855785093665898508) (lf 119311307530437) (lf 119311307530437)) (lf 210014640652382)) (node (node (lf 47832447000599) (lf 918844280247222296) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 1117010363385823290) (lf 4094124061) (lf 4094124061)) (node (lf 122610379350219) (lf 828753601236353050) (lf 122610379350219) (lf 122610379350219)) (lf 3309867)) (node (node (lf 6375858207) (lf 1116978477548388380) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167501956) (lf 9150548947436481200212) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876069) (lf 972870984980430890) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 918828887084204043) (lf 13221666949) (lf 13221666949)) (node (lf 11611234467) (lf 1035953265466703912) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 1071931485487693832) (lf 7449862223) (lf 7449862223)) (lf 2023651)) (node (node (lf 927837191354318986) (lf 1116978477548142616) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12282388643) (lf 8043681236124437119030) (lf 12282388643) (lf 12282388643)) (node (lf 14564384979) (lf 6272586620770541846548) (lf 14564384979) (lf 14564384979)) (lf 3260681)) (node (node (lf 1677910025) (lf 981902372551442456) (lf 1677910025) (lf 1677910025)) (node (lf 12819218590) (lf 1035940071326974016) (lf 12819218590) (lf 12819218590)) (node (lf 6241869901) (lf 7969741127546529169444) (lf 6241869901) (lf 6241869901)) (lf 3506491)) (node (node (lf 1335331) (lf 8486421093999130017820) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 5682227753418909384712) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 104465953521726) (lf 61029942616103) (lf 61029942616103)) (lf 3482023))) (node (node (node (lf 109960827576452) (lf 112155286781963) (lf 109960827576452) (lf 109960827576452)) (node (lf 95119232770189) (lf 981879282807029804) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 5682272791614206427148) (lf 114912858317001) (lf 114912858317001)) (lf 974935)) (node (node (lf 14026940553) (lf 900814488306286616) (lf 14026940553) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 9150548930943806783542) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603545) (lf 7969849205141493235732) (lf 48934106603545) (lf 48934106603545)) (lf 3227925)) (node (node (lf 711654513434574986) (lf 954848888546983964) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 1117019159478976576) (lf 15235375299) (lf 15235375299)) (node (lf 778331) (lf 8191327236412815376420) (lf 778331) (lf 778331)) (lf 3408201)) (node (node (lf 55528088969251) (lf 1026915279751708712) (lf 55528088969251) (lf 55528088969251)) (node (lf 14564270217) (lf 7010438362724686807048) (lf 14564270217) (lf 14564270217)) (node (lf 66527500754985) (lf 7969930296323065118788) (lf 66527500754985) (lf 66527500754985)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 125351036649483) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 116553870213160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 8191102041038283653128) (lf 44535388921925) (lf 44535388921925)) (lf 7449927759)) (node (node (lf 112711552868493) (lf 126450682822667) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 9150503889449974857772) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 828753600296828940) (lf 14698602707) (lf 14698602707)) (lf 140754200477880)) (node (node (lf 10182728842672787832836) (lf 119852807700504) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 954875276826345530) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374647496) (lf 972878684648833046) (lf 119311374647496) (lf 119311374647496)) (lf 3195173)) (node (node (lf 990878240020267148) (lf 8043600157037493141532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713432342661) (lf 8412670172889455689804) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585318752055656528) (lf 7969849215037097885734) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 94567328481320) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 1035940071326973992) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 7969849198544423469064) (lf 121509793800333) (lf 121509793800333)) (lf 15973613744)) (node (node (lf 647215) (lf 85764591550488) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1116992771199549494) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 7453367388276404027404) (lf 119311307415701) (lf 119311307415701)) (lf 3195139)) (node (node (lf 84023517546408279848181766) (lf 1026930672914726936) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564735) (lf 1117018059967332410) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 7674611231267590848538) (lf 122610245066955) (lf 122610245066955)) (lf 3178801)) (node (node (lf 12819095703) (lf 963856087936139292) (lf 12819095703) (lf 12819095703)) (node (lf 15503843529) (lf 8486529211176512684116) (lf 15503843529) (lf 15503843529)) (node (lf 107598678076773038304280644) (lf 101166881767472) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457381))) (node (node (node (lf 188423) (lf 1026915279751708683) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 819749694476828716) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 6124985642184786214924) (lf 16040730831) (lf 16040730831)) (lf 1859763)) (node (node (lf 3288473613) (lf 4295295000) (lf 3288473613) (lf 3288473613)) (node (lf 12013838485) (lf 7896125297933001785398) (lf 12013838485) (lf 12013838485)) (node (lf 16577667287) (lf 6272631656766815633428) (lf 16577667287) (lf 16577667287)) (lf 3195149)) (node (node (lf 5972893717) (lf 1026940568519524376) (lf 5972893717) (lf 5972893717)) (node (lf 4362592305) (lf 1026937269984591936) (lf 4362592305) (lf 4362592305)) (node (lf 761885) (lf 7969759141945038684196) (lf 761885) (lf 761885)) (lf 3309887)) (node (node (lf 3422904355) (lf 8412670146501176623132) (lf 3422904355) (lf 3422904355)) (node (lf 57729259970569) (lf 7453115184498247565320) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911075) (lf 114361558171728) (lf 16040911075) (lf 16040911075)) (lf 3375481))) (node (node (node (lf 1138699) (lf 117653516009483) (lf 1138699) (lf 1138699)) (node (lf 96768634470540) (lf 900814488306450476) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912724066449) (lf 7231799293808627335180) (lf 114912724066449) (lf 114912724066449)) (lf 7986667575)) (node (node (lf 1543675923) (lf 1026915279751708696) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 8486529194683838267446) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882073) (lf 7674755343157132083220) (lf 66526426882073) (lf 66526426882073)) (lf 3211543)) (node (node (lf 981871590588432522) (lf 1035913683047612444) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505183301) (lf 8486421118188385828936) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376087639) (lf 1071946878650482724) (lf 6376087639) (lf 6376087639)) (lf 3195211)) (node (node (lf 10773348921001831055364) (lf 918834384642424872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119311039013001) (lf 7010456377123196321800) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731139051561) (lf 8781623064364780814404) (lf 57731139051561) (lf 57731139051561)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 1116992771199516712) (lf 15369347237) (lf 15369347237)) (node (lf 12175202411205714526218) (lf 7010501413119470108680) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878251) (lf 999917871512141912) (lf 16040878251) (lf 16040878251))) (node (node (lf 1155211) (lf 136348770959418) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 1026915279751872556) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 828747003226963980) (lf 5839167571) (lf 5839167571)) (lf 16577781943)) (node (node (lf 10403094675) (lf 954863182198259736) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 117653516058682) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 6493992586751244533782) (lf 48933972287513) (lf 48933972287513)) (lf 3522841)) (node (node (lf 15944730714125) (lf 7379472334386467536924) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 9150539933640156676168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610177982622) (lf 8191147093527231856678) (lf 122610177982622) (lf 122610177982622)) (lf 3178833))) (node (node (node (lf 1335443) (lf 85771235426332) (lf 1335443) (lf 1335443)) (node (lf 100067236438178) (lf 136347495432232) (lf 100067236438178) (lf 100067236438178)) (node (lf 51132458639373) (lf 7969786148149640167432) (lf 51132458639373) (lf 51132458639373)) (lf 1958063)) (node (node (lf 6346382602072256233604) (lf 981896874993221643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 9150566939844758159404) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 7969759128750899150860) (lf 1744981) (lf 1744981)) (lf 893021)) (node (node (lf 14295408787) (lf 112155286831128) (lf 14295408787) (lf 14295408787)) (node (lf 34638576050203) (lf 1117004865827602490) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 8191210135125922136086) (lf 52232909905947) (lf 52232909905947)) (lf 3309863)) (node (node (lf 516127) (lf 900805692213379100) (lf 516127) (lf 516127)) (node (lf 117111747289221) (lf 8412697194487219961932) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 999890383721447462) (lf 15369789635) (lf 15369789635)) (lf 3440987))) (node (node (node (lf 10000343173) (lf 116553870016523) (lf 10000343173) (lf 10000343173)) (node (lf 10920940888539839889416) (lf 1035944469373550632) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 990906280989720716) (lf 882780300735184904) (lf 990906280989720716) (lf 990906280989720716)) (lf 974947)) (node (node (lf 1695889) (lf 900805692213133336) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 981884780365217846) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 8781559983183671934988) (lf 990909030104334484) (lf 990909030104334484)) (lf 3449251)) (node (node (lf 117658348609682) (lf 1026932871938015256) (lf 117658348609682) (lf 117658348609682)) (node (lf 4362592287) (lf 1026930672914726976) (lf 4362592287) (lf 4362592287)) (node (lf 999920078253867162) (lf 101165405372442) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359031)) (node (node (lf 532511) (lf 7822320292945868685340) (lf 532511) (lf 532511)) (node (lf 117661570236610) (lf 9150566962934502342742) (lf 117661570236610) (lf 117661570236610)) (node (lf 125909316706469) (lf 972874283515314224) (lf 125909316706469) (lf 125909316706469)) (lf 3457383))) (node (node (node (lf 79791760533807327459983364) (lf 100064886784054) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90671650296583557193433100) (lf 8412535047308448284716) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1958095) (lf 7231790286609372577804) (lf 1958095) (lf 1958095)) (lf 958549)) (node (node (lf 401425) (lf 119852807553048) (lf 401425) (lf 401425)) (node (lf 11946721428) (lf 7896161326730020814902) (lf 11946721428) (lf 11946721428)) (node (lf 14967038103) (lf 747678908983590932) (lf 14967038103) (lf 14967038103)) (lf 3211535)) (node (node (lf 50031738724379) (lf 1117019159478976536) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 1035945568885194816) (lf 13624713411) (lf 13624713411)) (node (lf 14832853197) (lf 792723701350400036) (lf 14832853197) (lf 14832853197)) (lf 3522881)) (node (node (lf 11476983971) (lf 8486484144393913319452) (lf 11476983971) (lf 11476983971)) (node (lf 12101532535098593321028) (lf 7969660047360073564168) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16040911015) (lf 882809987549134910) (lf 16040911015) (lf 16040911015)) (lf 3506553)))) (node (node (node (node (lf 286731) (lf 9328459800) (lf 286731) (lf 286731)) (node (lf 30239321546787) (lf 117653516009512) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410282221763) (lf 738665112659066888) (lf 120410282221763) (lf 120410282221763)) (lf 15973761194)) (node (node (lf 1155085) (lf 116553870213127) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 7822320301741961707564) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 7674539165976971395084) (lf 6107619411) (lf 6107619411)) (lf 13872496543863466164312)) (node (node (lf 12013723795) (lf 1035927976698888216) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 136347495432250) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 828753600967917590) (lf 8120901657) (lf 8120901657)) (lf 3277083)) (node (node (lf 86322065875085) (lf 8486276978811053899804) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853827) (lf 9150548940839411433544) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376104025) (lf 909828290939273254) (lf 6376104025) (lf 6376104025)) (lf 3342673))) (node (node (node (lf 1089541) (lf 85766202163211) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 1026930672914726952) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121510062301387) (lf 855785093397463048) (lf 121510062301387) (lf 121510062301387)) (lf 16040911023)) (node (node (lf 385041) (lf 1026937269984591883) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 900819985864540214) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 7453277316283856453644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105565)) (node (node (lf 14295408773) (lf 125351036977176) (lf 14295408773) (lf 14295408773)) (node (lf 11584834533905444192282) (lf 1035944469373550650) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12765570287955624935450) (lf 972859989864153110) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162411)) (node (node (lf 6375596059) (lf 981870486714007580) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 9150621000632472748108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 101166479114282) (lf 15504007331) (lf 15504007331)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 819749693805658123) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 1117010363385823272) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 972852293282758664) (lf 7449747535) (lf 7449747535)) (lf 811059)) (node (node (lf 1433759) (lf 981870486713761816) (lf 1433759) (lf 1433759)) (node (lf 1499315) (lf 7527172402059630149686) (lf 1499315) (lf 1499315)) (node (lf 12618104422856315822162) (lf 7969669061156398088212) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3178761)) (node (node (lf 1677910037) (lf 1026937269984591896) (lf 1677910037) (lf 1677910037)) (node (lf 105015575691422) (lf 963882476215304256) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810525) (lf 828753601907441700) (lf 1810525) (lf 1810525)) (lf 3359035)) (node (node (lf 532505) (lf 9150485866255372320796) (lf 532505) (lf 532505)) (node (lf 126458200178882) (lf 101166210785318) (lf 126458200178882) (lf 126458200178882)) (node (lf 125909249589412) (lf 936853188446388286) (lf 125909249589412) (lf 125909249589412)) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 1026920779927552054) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421238059478307602444) (lf 918828887084318764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436448841) (lf 8191020978444014092300) (lf 5436448841) (lf 5436448841)) (lf 8121147479)) (node (node (lf 11879456909) (lf 819749693805658136) (lf 11879456909) (lf 11879456909)) (node (lf 11437260579116744491030) (lf 9150539923744552026166) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973401685) (lf 101165002719252) (lf 5973401685) (lf 5973401685)) (lf 3326223)) (node (node (lf 120407194837147) (lf 85766202261532) (lf 120407194837147) (lf 120407194837147)) (node (lf 1728707) (lf 1117012562409111616) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 7969849213937586257956) (lf 14832738461) (lf 14832738461)) (lf 3227973)) (node (node (lf 15235113123) (lf 94562295316520) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 6124994647185017716744) (lf 13490495625) (lf 13490495625)) (node (lf 57731273498697) (lf 8191327250706466537534) (lf 57731273498697) (lf 57731273498697)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955994812423) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 136347495383080) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698504387) (lf 7010510420318724866056) (lf 14698504387) (lf 14698504387)) (lf 7315693613)) (node (node (lf 81000834017446539126980612) (lf 117657073008704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 7822338316140471222316) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 7453223273088327909388) (lf 14698586323) (lf 14698586323)) (lf 136905775325369)) (node (node (lf 7748434236364146507923) (lf 112155286781976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1026930672914726970) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043081) (lf 7010555464011580047382) (lf 136903762043081) (lf 136903762043081)) (lf 3178785)) (node (node (lf 86321998758028) (lf 7379517370382741323804) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377182403) (lf 9150620998433449492552) (lf 125908377182403) (lf 125908377182403)) (node (lf 778321) (lf 101166210678822) (lf 778321) (lf 778321)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 981870490002604060) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 963882476215304232) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301381) (lf 999900281473581064) (lf 121510062301381) (lf 121510062301381)) (lf 17248690353)) (node (node (lf 647179) (lf 1117012563684425818) (lf 647179) (lf 647179)) (node (lf 35737416572945) (lf 981884780365168694) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307530389) (lf 909828289194442764) (lf 119311307530389) (lf 119311307530389)) (lf 210014640652350)) (node (node (lf 84022336846697872777953286) (lf 954873077803057176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575917) (lf 1026940568519524410) (lf 4362575917) (lf 4362575917)) (node (lf 122610379350171) (lf 828755800259641370) (lf 122610379350171) (lf 122610379350171)) (lf 3326251)) (node (node (lf 10671579287) (lf 900805692213428252) (lf 10671579287) (lf 10671579287)) (node (lf 14430052547) (lf 8412697198885266473044) (lf 14430052547) (lf 14430052547)) (node (lf 59930430971973) (lf 855785096081817648) (lf 59930430971973) (lf 59930430971973)) (lf 3375461))) (node (node (node (lf 13221798021) (lf 954857684640038923) (lf 13221798021) (lf 13221798021)) (node (lf 11745452195) (lf 1117018059967332392) (lf 11745452195) (lf 11745452195)) (node (lf 14027448523) (lf 5534689831825006821388) (lf 14027448523) (lf 14027448523)) (lf 2023635)) (node (node (lf 1187857) (lf 94560953106456) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 8486403093894271664182) (lf 12282388627) (lf 12282388627)) (node (lf 14967054551) (lf 7010456383720266088468) (lf 14967054551) (lf 14967054551)) (lf 3293449)) (node (node (lf 5972893719) (lf 1026938369496236056) (lf 5972893719) (lf 5972893719)) (node (lf 105015575691422) (lf 1117004865827602496) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241869853) (lf 8191102056431446442020) (lf 6241869853) (lf 6241869853)) (lf 3522875)) (node (node (lf 2617548835) (lf 9150503880653881835548) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 6051162634893771505672) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012188368994) (lf 936856486981271620) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3391859))) (node (node (node (lf 13422895236) (lf 112159514787898) (lf 13422895236) (lf 13422895236)) (node (lf 97318390243469) (lf 1026915279751823404) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 6051207673089068548108) (lf 14027448525) (lf 14027448525)) (lf 974903)) (node (node (lf 14027202705) (lf 918828887084204056) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503480342) (lf 8412697182392592056374) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973401673) (lf 8191210134026410508308) (lf 5973401673) (lf 5973401673)) (lf 3277077)) (node (node (lf 8043492070650799079562) (lf 963856087935942684) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 7822338331533634011208) (lf 1613893) (lf 1613893)) (node (lf 778327) (lf 972867686445547556) (lf 778327) (lf 778327)) (lf 3457353)) (node (node (lf 55528357437477) (lf 1116987273641295912) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311039013061) (lf 7969669054559328321544) (lf 119311039013061) (lf 119311039013061)) (node (lf 57731273269289) (lf 936856481612562500) (lf 57731273269289) (lf 57731273269289)) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 125353654517784) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 117653516058664) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 747672311913824264) (lf 44535388921869) (lf 44535388921869)) (lf 7449927727)) (node (node (lf 95118293049477) (lf 136347495432203) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 8043735273822407524396) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 7453232280287582666764) (lf 14430134467) (lf 14430134467)) (lf 1153058410315055288)) (node (node (lf 83418980732527781374738436) (lf 125351036928024) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622839) (lf 963882476215304250) (lf 16711622839) (lf 16711622839)) (node (lf 136354006221012) (lf 101165136936982) (lf 136354006221012) (lf 136354006221012)) (lf 3162407)) (node (node (lf 120956816359564) (lf 8412535038512355262492) (lf 120956816359564) (lf 120956816359564)) (node (lf 125908377215173) (lf 8486457149184428113996) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 855775195645329446) (lf 1859683) (lf 1859683)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 100059182333963) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 1117004865827602472) (lf 57727649128485) (lf 57727649128485)) (node (lf 990906280989769924) (lf 8191210127429340741640) (lf 990906280989769924) (lf 990906280989769924)) (lf 140753461969072)) (node (node (lf 81605370723245044590002182) (lf 774704900767711256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 900819985864589366) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510330671253) (lf 7674755338759085572108) (lf 121510330671253) (lf 121510330671253)) (lf 3219847)) (node (node (lf 84023517546408279781031942) (lf 1035937872303685656) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 918844280247222336) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066907) (lf 8191120065332397817882) (lf 122610245066907) (lf 122610245066907)) (lf 3211569)) (node (node (lf 14966579351) (lf 981870486714056732) (lf 14966579351) (lf 14966579351)) (node (lf 15503909065) (lf 9150611997831264501844) (lf 15503909065) (lf 15503909065)) (node (lf 107598678076773038304280612) (lf 7674701315354766327856) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506533))) (node (node (node (lf 319495) (lf 1026915282369413164) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 7379517379178834346028) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 6272559594774731063308) (lf 1695947) (lf 1695947)) (lf 1728691)) (node (node (lf 5435957261) (lf 109955994943512) (lf 5435957261) (lf 5435957261)) (node (lf 12416491669) (lf 8043699250522946633782) (lf 12416491669) (lf 12416491669)) (node (lf 14564384919) (lf 6493992585651732906004) (lf 14564384919) (lf 14564384919)) (lf 3244301)) (node (node (lf 48929945329673) (lf 1035947767908483096) (lf 48929945329673) (lf 48929945329673)) (node (lf 1441187619047702576) (lf 1035944469373550656) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 765702103586127908) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 11208532131) (lf 9150539909450900865052) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 5534689829625983565832) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526567) (lf 999917876880851032) (lf 131407143526567) (lf 131407143526567)) (lf 3408249))) (node (node (node (lf 106507) (lf 117657073008698) (lf 106507) (lf 106507)) (node (lf 95119165653132) (lf 918828887084367916) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027432081) (lf 7453160222693544607756) (lf 14027432081) (lf 14027432081)) (lf 16712130791)) (node (node (lf 1812111379) (lf 1116987273641295896) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 9150611981338590085174) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385289) (lf 972858890352525332) (lf 5973385289) (lf 5973385289)) (lf 3227927)) (node (node (lf 1286173) (lf 1116978477548240924) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 9150503904843137646664) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245099727) (lf 828755801064947750) (lf 122610245099727) (lf 122610245099727)) (lf 3342667)) (node (node (lf 10773348923201055662084) (lf 954863182198259752) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 972891882211803272) (lf 6125057697579801018376) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66527500509225) (lf 8191327257303536304202) (lf 66527500509225) (lf 66527500509225)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 85763786211335) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 4295442472) (lf 15369281669) (lf 15369281669)) (node (lf 12175256455500754599946) (lf 7674584199774221926408) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040681643) (lf 1071975465952804952) (lf 16040681643) (lf 16040681643))) (node (node (lf 1269899) (lf 112155286831111) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 1035922479140831276) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 7010456379322219577356) (lf 6107603027) (lf 6107603027)) (lf 16577650871)) (node (node (lf 12013707411) (lf 963870381587218456) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 119852807749690) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865689) (lf 7010501420816051503126) (lf 66526426865689) (lf 66526426865689)) (lf 3162395)) (node (node (lf 1946329101) (lf 7527046286976412385308) (lf 1946329101) (lf 1946329101)) (node (lf 97926681115941660810297348) (lf 8043744296414825070664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122610177917086) (lf 792724800862027814) (lf 122610177917086) (lf 122610177917086)) (lf 3211601))) (node (node (node (lf 1597587) (lf 819740903416971292) (lf 1597587) (lf 1597587)) (node (lf 126455515504802) (lf 918844280247222312) (lf 126455515504802) (lf 126455515504802)) (node (lf 100344827939109294114947140) (lf 8191147077034557440008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040911055)) (node (node (lf 7526974222789667537028) (lf 1026932874555457612) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 8486529189186280128556) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 8191120057635816423436) (lf 46734814781461) (lf 46734814781461)) (lf 892989)) (node (node (lf 10537312389) (lf 116553870213144) (lf 10537312389) (lf 10537312389)) (node (lf 11584834534455804051498) (lf 963886874261880890) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232909840411) (lf 855766399552307222) (lf 52232909840411) (lf 52232909840411)) (lf 3326247)) (node (node (lf 778271) (lf 918820090991296540) (lf 778271) (lf 778271)) (node (lf 125908377182341) (lf 8486484170782192386124) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 7010555475006696325162) (lf 15369789603) (lf 15369789603)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 125353654517800) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331913224) (lf 1117009263874179112) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1695823) (lf 7969930263337716285448) (lf 1695823) (lf 1695823)) (lf 974931)) (node (node (lf 1302667) (lf 918820090991050776) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 1026920777310011446) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573102740) (lf 972854492306014220) (lf 990910679573102740) (lf 990910679573102740)) (lf 3514795)) (node (node (lf 117659959222418) (lf 1035940071326973976) (lf 117659959222418) (lf 117659959222418)) (node (lf 4228341815) (lf 1035937872303685696) (lf 4228341815) (lf 4228341815)) (node (lf 999920078253801626) (lf 7453340374375221149722) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408183)) (node (node (lf 4362313753) (lf 8043681221830785957916) (lf 4362313753) (lf 4362313753)) (node (lf 126457663258818) (lf 9150611998930776129622) (lf 126457663258818) (lf 126457663258818)) (node (lf 15369781444) (lf 1071953475720249392) (lf 15369781444) (lf 15369781444)) (lf 3539303))) (node (node (node (lf 79791760605864921497911300) (lf 918834384642424839) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90673421238059478307651620) (lf 9150404810258172526636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845519) (lf 7453151215494289850380) (lf 16040845519) (lf 16040845519)) (lf 2023543)) (node (node (lf 663569) (lf 125351036780568) (lf 663569) (lf 663569)) (node (lf 12349374612) (lf 8043735279319965663286) (lf 12349374612) (lf 12349374612)) (node (lf 16577650839) (lf 6494019607249497178132) (lf 16577650839) (lf 16577650839)) (lf 3244303)) (node (node (lf 85231410240267290920763402) (lf 774704900767809564) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1117010363385823296) (lf 14161584323) (lf 14161584323)) (node (lf 14832853149) (lf 8781442902787499622436) (lf 14832853149) (lf 14832853149)) (lf 3547567)) (node (node (lf 12013854883) (lf 8486529180390187106332) (lf 12013854883) (lf 12013854883)) (node (lf 99135754527527676485861384) (lf 8191020976244990836744) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 7969930293024530235454) (lf 16577781927) (lf 16577781927)) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 3892510731) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 119852807700520) (lf 56627600613411) (lf 56627600613411)) (node (lf 13758980291) (lf 8781388844198808289288) (lf 13758980291) (lf 13758980291)) (lf 15973564586)) (node (node (lf 42334217805837) (lf 116553870213131) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 7896107278036934131756) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 7969687071156861091852) (lf 5839151171) (lf 5839151171)) (lf 1693419988264583272)) (node (node (lf 14161207443) (lf 1116992771199516696) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 954873077803057210) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 7010510428015306260502) (lf 66526426767385) (lf 66526426767385)) (lf 3293467)) (node (node (lf 121506572230805) (lf 9150359765465805717532) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907571876035) (lf 8486484168583169130568) (lf 125907571876035) (lf 125907571876035)) (node (lf 778333) (lf 936849888703545382) (lf 778333) (lf 778333)) (lf 3375445))) (node (node (node (lf 872488965) (lf 85771235622940) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 1035937872303685672) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 882806691161735176) (lf 114912724082829) (lf 114912724082829)) (lf 17248936145)) (node (node (lf 647185) (lf 1117009265149542484) (lf 647185) (lf 647185)) (node (lf 35737416622125) (lf 918834384642457654) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726246480931749908) (lf 7969786150348663422988) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2097372)) (node (node (lf 954848892909928580) (lf 126450682822680) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575931) (lf 1117009263874179130) (lf 4362575931) (lf 4362575931)) (node (lf 12765561280206010400794) (lf 6272631660065350516762) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195179)) (node (node (lf 4228112407) (lf 1026906483658801180) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 8043744303011894837332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859779) (lf 7969849217236121141290) (lf 1859779) (lf 1859779)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 94561892663307) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 1026940568519524392) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989323) (lf 8781623031379431981064) (lf 6375989323) (lf 6375989323)) (lf 679987)) (node (node (lf 1695903) (lf 1026906483658555416) (lf 1695903) (lf 1695903)) (node (lf 1466531) (lf 7822320307239519846454) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 675621314945531924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211529)) (node (node (lf 13745439023113) (lf 1035944469373550616) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819284142) (lf 981896874993221696) (lf 12819284142) (lf 12819284142)) (node (lf 761947) (lf 7010510435711887654948) (lf 761947) (lf 761947)) (lf 3391803)) (node (node (lf 532497) (lf 7822338307344378200092) (lf 532497) (lf 532497)) (node (lf 1646665) (lf 104465953628222) (lf 1646665) (lf 1646665)) (node (lf 15369535652) (lf 972881985465417790) (lf 15369535652) (lf 15369535652)) (lf 3309935))) (node (node (node (lf 9664798852) (lf 1116992772475125814) (lf 9664798852) (lf 9664798852)) (node (lf 97318390292645) (lf 954857684640153644) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448785) (lf 666609717644263436) (lf 5436448785) (lf 5436448785)) (lf 8121147447)) (node (node (lf 14026940557) (lf 94561892663320) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 8043744286519220420662) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603593) (lf 7231979442191768993812) (lf 48934106603593) (lf 48934106603593)) (lf 3178773)) (node (node (lf 120407060603027) (lf 900805692213231644) (lf 120407060603027) (lf 120407060603027)) (node (lf 1859779) (lf 1035953265466703936) (lf 1859779) (lf 1859779)) (node (lf 1826911) (lf 855774096133701668) (lf 1826911) (lf 1826911)) (lf 3260741)) (node (node (lf 8338730055520019054755) (lf 954857684640038952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 6493929528659879837704) (lf 14564335817) (lf 14564335817)) (node (lf 57731273498665) (lf 972881980096708670) (lf 57731273498665) (lf 57731273498665)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 109955994812427) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 109955995140136) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 7674593206973476683784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7315497005)) (node (node (lf 95118293082253) (lf 119852807749643) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 7896125292435443646508) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 7969732107153134878732) (lf 14295916739) (lf 14295916739)) (lf 141303956054201)) (node (node (lf 1220629) (lf 116553870163992) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1035937872303685690) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762026697) (lf 7969786155846221561878) (lf 136903762026697) (lf 136903762026697)) (lf 3244321)) (node (node (lf 120956816408724) (lf 7527091322972686172188) (lf 120956816408724) (lf 120956816408724)) (node (lf 117111747322053) (lf 7896161338824648720460) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 1071957877524906022) (lf 761945) (lf 761945)) (lf 3539285))) (node (node (node (lf 1409392645) (lf 1026906486276390940) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 981896874993221672) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724033677) (lf 101164197412872) (lf 114912724033677) (lf 114912724033677)) (lf 17181819088)) (node (node (lf 385055) (lf 1035953267949748324) (lf 385055) (lf 385055)) (node (lf 91880723694654925561987088) (lf 1026920777309962294) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237829) (lf 7453340366678639755276) (lf 121510599237829) (lf 121510599237829)) (lf 210014640521278)) (node (node (lf 84023517438318590189256710) (lf 963880277192015896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575901) (lf 1035947767908483130) (lf 4362575901) (lf 4362575901)) (node (lf 121510733439179) (lf 7010528444612839030810) (lf 121510733439179) (lf 121510733439179)) (lf 3391789)) (node (node (lf 12819095707) (lf 918820090991345692) (lf 12819095707) (lf 12819095707)) (node (lf 15503794371) (lf 8486484175180238897236) (lf 15503794371) (lf 15503794371)) (node (lf 57731139018789) (lf 936849889374634032) (lf 57731139018789) (lf 57731139018789)) (lf 3391845))) (node (node (node (lf 7231862348606289805445) (lf 981879282806915079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 783720904639398026) (lf 1117019159478976552) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712335) (lf 5682263784414951669772) (lf 1712335) (lf 1712335)) (lf 2023603)) (node (node (lf 1140957193) (lf 100059182333976) (lf 1140957193) (lf 1140957193)) (node (lf 12416606373) (lf 9150485880549023481910) (lf 12416606373) (lf 12416606373)) (node (lf 135804653084887) (lf 7231817312605183361044) (lf 135804653084887) (lf 135804653084887)) (lf 3326217)) (node (node (lf 48929945346057) (lf 1035945568885194776) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015575691422) (lf 963886874261880896) (lf 105015575691422) (lf 105015575691422)) (node (lf 761941) (lf 747687705076613156) (lf 761941) (lf 761941)) (lf 3244351)) (node (node (lf 2885984291) (lf 7896161312436369653788) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 6272523563778688778248) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 972885284000301124) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424627))) (node (node (node (lf 13422952585) (lf 116553870163979) (lf 13422952585) (lf 13422952585)) (node (lf 792728653582860428) (lf 1035922479140782124) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448521) (lf 6272568601973985820684) (lf 14027448521) (lf 14027448521)) (lf 7986798679)) (node (node (lf 936845489248239752) (lf 954857684640038936) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091763) (lf 8486484158687564480566) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901719) (lf 855765300040679444) (lf 8120901719) (lf 8120901719)) (lf 3326229)) (node (node (lf 981871590655615114) (lf 981870486713860124) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55530505150531) (lf 7896125307828606435400) (lf 55530505150531) (lf 55530505150531)) (node (lf 778319) (lf 8781623046772594769956) (lf 778319) (lf 778319)) (lf 3490121)) (node (node (lf 55528088969221) (lf 100059450884136) (lf 55528088969221) (lf 55528088969221)) (node (lf 114912455598217) (lf 675614717875765256) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738633) (lf 8191327254005001420868) (lf 66527500738633) (lf 66527500738633)) (lf 3506557)))) (node (node (node (node (lf 1204363) (lf 126450682494987) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 119852807749672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710789) (lf 6494019600652427411464) (lf 59928551710789) (lf 59928551710789)) (lf 1648378493358686254)) (node (node (lf 112710479093893) (lf 136348770959424) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 828755799320117260) (lf 14430134419) (lf 14430134419)) (lf 136905708208312)) (node (node (lf 10182981046451145187332) (lf 126450682773528) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16644513974) (lf 981896874993221690) (lf 16644513974) (lf 16644513974)) (node (lf 136354006221000) (lf 7231979443291280621590) (lf 136354006221000) (lf 136354006221000)) (lf 3211559)) (node (node (lf 1302559) (lf 8486322014807327686684) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 9150539935839179931724) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 936839988938145830) (lf 6913040483) (lf 6913040483)) (lf 3490135))) (node (node (node (lf 4630683653) (lf 3892641803) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 963886874261880872) (lf 57727112224777) (lf 57727112224777)) (node (lf 936861435992506508) (lf 855758702970912776) (lf 936861435992506508) (lf 936861435992506508)) (lf 17181573296)) (node (node (lf 1187979) (lf 819740897712504856) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 918834384642506806) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573217476) (lf 7969903243938975268876) (lf 990910679573217476) (lf 990910679573217476)) (lf 3252619)) (node (node (lf 118209782145171) (lf 1117002666804314136) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592315) (lf 954873077803057216) (lf 4362592315) (lf 4362592315)) (node (lf 122610245001371) (lf 765696606027989018) (lf 122610245001371) (lf 122610245001371)) (lf 3244337)) (node (node (lf 14966841503) (lf 1026906483658850332) (lf 14966841503) (lf 14966841503)) (node (lf 15503843523) (lf 9150621005030519259220) (lf 15503843523) (lf 15503843523)) (node (lf 107598678058756990325784612) (lf 7969849220534656024624) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3539301))) (node (node (node (lf 1122313) (lf 100059450884107) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 7527091331768779194412) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 6493920523659648335884) (lf 14966972619) (lf 14966972619)) (lf 135255098540210)) (node (node (lf 139273) (lf 112155286634520) (lf 139273) (lf 139273)) (node (lf 12349489316) (lf 8412634131997808754742) (lf 12349489316) (lf 12349489316)) (node (lf 14967038163) (lf 7010501419716539875348) (lf 14967038163) (lf 14967038163)) (lf 3260685)) (node (node (lf 5972893705) (lf 1117012562409111576) (lf 5972893705) (lf 5972893705)) (node (lf 1597507) (lf 1117009263874179136) (lf 1597507) (lf 1597507)) (node (lf 6241820701) (lf 828759099465662500) (lf 6241820701) (lf 6241820701)) (lf 3375425)) (node (node (lf 11476967587) (lf 8043744272225569259548) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 5682263782215928414216) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007335) (lf 118759604682840) (lf 15504007335) (lf 15504007335)) (lf 3424633))) (node (node (node (lf 221195) (lf 119852807700491) (lf 221195) (lf 221195)) (node (lf 96768634421388) (lf 954857684640202796) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027399313) (lf 7674521151578461880332) (lf 14027399313) (lf 14027399313)) (lf 16712130775)) (node (node (lf 1812127763) (lf 100059450884120) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 109955995140154) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901717) (lf 999880488116797460) (lf 8120901717) (lf 8120901717)) (lf 3277079)) (node (node (lf 1946378261) (lf 6715389547731715719196) (lf 1946378261) (lf 1946378261)) (node (lf 55531042086981) (lf 7896161336625625464904) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099679) (lf 828759099599880230) (lf 122610245099679) (lf 122610245099679)) (lf 3391821)) (node (node (lf 11611185315) (lf 963870381587218472) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 6272631650169745866760) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 8191327260602071187536) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 85763786211339) (lf 155655) (lf 155655)) (node (lf 1026915284114751620) (lf 112155286781992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 7969732104954111623176) (lf 120410416455883) (lf 120410416455883)) (lf 15235375275)) (node (node (lf 1400971) (lf 112155286831115) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 1116987273641459756) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 7231817308207136849932) (lf 5704933443) (lf 5704933443)) (lf 1117028512710705334)) (node (node (lf 14161191059) (lf 981884780365135896) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 125351036977210) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 7969732112650693017622) (lf 8120901705) (lf 8120901705)) (lf 3195163)) (node (node (lf 6241361933) (lf 8043555121041219354652) (lf 6241361933) (lf 6241361933)) (node (lf 97926681115943860034904068) (lf 8412679177889687191624) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 122609909481630) (lf 855785095410728998) (lf 122609909481630) (lf 122609909481630)) (lf 3244369))) (node (node (node (lf 1597603) (lf 85765799510027) (lf 1597603) (lf 1597603)) (node (lf 126456052375714) (lf 954873077803057192) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939107644646129676) (lf 792708308187611144) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040911023)) (node (node (lf 7527046280383705464964) (lf 1117004867103031372) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 765688909446594572) (lf 48933972254741) (lf 48933972254741)) (lf 761917)) (node (node (lf 117108525670533) (lf 117653516058648) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834534455804051482) (lf 981901273039798330) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765570287955625001034) (lf 7674728322658879438870) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3457321)) (node (node (lf 2080595991) (lf 954848888547131420) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 8486529206778466173004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892579) (lf 7969786166841337839658) (lf 1892579) (lf 1892579)) (lf 3539291))) (node (node (node (lf 13221568645) (lf 126453166161960) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 981902372551442472) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 936823496263729160) (lf 5436465227) (lf 5436465227)) (lf 974899)) (node (node (lf 1433739) (lf 954848888546885656) (lf 1433739) (lf 1433739)) (node (lf 3959840803) (lf 1035927976698970166) (lf 3959840803) (lf 3959840803)) (node (lf 1761367) (lf 5682272796012252938260) (lf 1761367) (lf 1761367)) (lf 3547567)) (node (node (lf 117659959279767) (lf 1117004865827602456) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228341791) (lf 1117002666804314176) (lf 4228341791) (lf 4228341791)) (node (lf 990912328639266970) (lf 972862188887408666) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424567)) (node (node (lf 237593) (lf 8412616103305648078876) (lf 237593) (lf 237593)) (node (lf 126458200129730) (lf 8486529214475047567450) (lf 126458200129730) (lf 126458200129730)) (node (lf 15369781412) (lf 882809992917844030) (lf 15369781412) (lf 15369781412)) (lf 3309929))) (node (node (node (lf 79791760605869319544422404) (lf 918834384642424843) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90673421238059478307651596) (lf 94562295431212) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 7674512144379207122956) (lf 1712209) (lf 1712209)) (lf 991351)) (node (node (lf 5436219409) (lf 126450682626072) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 8412670160794827784246) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 7010555462912068419604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687)) (node (node (lf 85232590831888008332066826) (lf 819740897712603164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 1026940568519524416) (lf 15235326147) (lf 15235326147)) (node (lf 14832804045) (lf 855785095276511268) (lf 14832804045) (lf 14832804045)) (lf 3178821)) (node (node (lf 15235080355) (lf 9150620974244193681436) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 666607518621007880) (lf 14027399365) (lf 14027399365)) (node (lf 1108016365720846502) (lf 8191291221909447508030) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 9328607256) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 125351036928040) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698520779) (lf 6494001586253917896712) (lf 14698520779) (lf 14698520779)) (lf 15168258218)) (node (node (lf 80999653353768227677749252) (lf 116557561364544) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 8412616112101741101100) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 8191048000041778364428) (lf 5839151123) (lf 5839151123)) (lf 1693419988264583256)) (node (node (lf 12013756563) (lf 4295442456) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 963880277192015930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 747680008495218710) (lf 119311441764553) (lf 119311441764553)) (lf 3326235)) (node (node (lf 121506572230797) (lf 819740897981153308) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 8486529204579442917448) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376071249) (lf 972878685722574886) (lf 6376071249) (lf 6376071249)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 900805696709787676) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 1117002666804314152) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849541) (lf 936849886690279432) (lf 121509793849541) (lf 121509793849541)) (lf 17248936113)) (node (node (lf 253963) (lf 1026940568519524363) (lf 253963) (lf 253963)) (node (lf 35737416622121) (lf 954863182198292534) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400518164) (lf 792710507210866700) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7449862207)) (node (node (lf 1237015) (lf 136347495432216) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 1026938369496236090) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287405265141786) (lf 6272640667264605274138) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244331)) (node (node (lf 6375596055) (lf 1035913683047759900) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 8412679184486756958292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859747) (lf 8191210146121038413866) (lf 1859747) (lf 1859747)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 94562295316491) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 1035947767908483112) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 999873891047030792) (lf 7449731147) (lf 7449731147)) (lf 13651122103079349665842)) (node (node (lf 1695919) (lf 1035913683047514136) (lf 1695919) (lf 1695919)) (node (lf 1466515) (lf 7896107283534492270646) (lf 1466515) (lf 1466515)) (node (lf 12618104422856315822102) (lf 6125012668180596998164) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3227913)) (node (node (lf 48929945346069) (lf 1117009263874179096) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819284126) (lf 1026932871938015296) (lf 12819284126) (lf 12819284126)) (node (lf 6241869909) (lf 7674593222366639472676) (lf 6241869909) (lf 6241869909)) (lf 3440955)) (node (node (lf 10625612833327407104016) (lf 8412634117704157593628) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 48933703852101) (lf 5460866824533992112136) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 999903583229689918) (lf 1892455) (lf 1892455)) (lf 3342703))) (node (node (node (lf 109960827576452) (lf 4295442443) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292621) (lf 963864884029112364) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 8781316788803793485836) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 974951)) (node (node (lf 11879456905) (lf 94562295316504) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 8412679167994082541622) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 7674701299961603538964) (lf 66526426882133) (lf 66526426882133)) (lf 3195157)) (node (node (lf 120407194820755) (lf 918820090991149084) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 1117018059967332416) (lf 14161633475) (lf 14161633475)) (node (lf 6376087639) (lf 936838889426518052) (lf 6376087639) (lf 6376087639)) (lf 3342661)) (node (node (lf 1351717) (lf 981879282806915112) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 828744803935240200) (lf 14027399305) (lf 14027399305)) (node (lf 66527500755017) (lf 999903577860980798) (lf 66527500755017) (lf 66527500755017)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 109960491499544) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 112155286831144) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 7969741112153366380552) (lf 1679437) (lf 1679437)) (lf 1957999)) (node (node (lf 112710479126669) (lf 125351036977163) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 8486421102795223040044) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 738667311682322444) (lf 14295916691) (lf 14295916691)) (lf 140754200477912)) (node (node (lf 46731190542357) (lf 117653516009496) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1117002666804314170) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117012018962530504) (lf 855785094336987158) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3277089)) (node (node (lf 120956816408716) (lf 7822239228152575868956) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907840344261) (lf 8043735291414593568844) (lf 125907840344261) (lf 125907840344261)) (node (lf 729169) (lf 7231979452087373643814) (lf 729169) (lf 729169)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 1116978478823964700) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 1026932871938015272) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301325) (lf 7231979435594699227144) (lf 121510062301325) (lf 121510062301325)) (lf 17181819056)) (node (node (lf 647199) (lf 1117018061242564708) (lf 647199) (lf 647199)) (node (lf 11215841098488869093392) (lf 1035927976698921014) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237781) (lf 855760901994168332) (lf 121510599237781) (lf 121510599237781)) (lf 2105593)) (node (node (lf 84023517546404981246148614) (lf 981894675969933336) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094009373) (lf 1035953265466703930) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 7231889373497756303386) (lf 121510733373595) (lf 121510733373595)) (lf 3457325)) (node (node (lf 14966579355) (lf 954848888547180572) (lf 14966579355) (lf 14966579355)) (node (lf 14430101705) (lf 9150566961834990714964) (lf 14430101705) (lf 14430101705)) (node (lf 59930162274341) (lf 999900284157935664) (lf 59930162274341) (lf 59930162274341)) (lf 3424613))) (node (node (node (lf 73735) (lf 981879282806915083) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 819749694074175532) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 6051198665889813790732) (lf 14966989007) (lf 14966989007)) (lf 1859795)) (node (node (lf 139277) (lf 3892641816) (lf 139277) (lf 139277)) (node (lf 12416606357) (lf 7822338321638029361206) (lf 12416606357) (lf 12416606357)) (node (lf 122610110881943) (lf 7969687075554907602964) (lf 122610110881943) (lf 122610110881943)) (lf 3178765)) (node (node (lf 1677893641) (lf 1117010363385823256) (lf 1677893641) (lf 1677893641)) (node (lf 4362592317) (lf 981901273039798336) (lf 4362592317) (lf 4362592317)) (node (lf 761933) (lf 7010528450110397169700) (lf 761933) (lf 761933)) (lf 3277119)) (node (node (lf 2886000675) (lf 8043735265026314502172) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 6493884492663606050824) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400238713586335782) (lf 107764488405060) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3252619))) (node (node (node (lf 109960827576452) (lf 116557561364538) (lf 109960827576452) (lf 109960827576452)) (node (lf 96768634470564) (lf 1116987273641410604) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027432137) (lf 6493929530858903093260) (lf 14027432137) (lf 14027432137)) (lf 7986798647)) (node (node (lf 1204243) (lf 981879282806915096) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 9150566945342316298294) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401625) (lf 7969876226739257507860) (lf 5973401625) (lf 5973401625)) (lf 3162391)) (node (node (lf 981870491076804746) (lf 1026906483658653724) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734412161093) (lf 8412634141893413404744) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 999889284209819684) (lf 778271) (lf 778271)) (lf 3162443)) (node (node (lf 10773096719422698307588) (lf 100059853537320) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119310502109321) (lf 6272586614173472079880) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500738601) (lf 972885278631592004) (lf 66527500738601) (lf 66527500738601)) (lf 3539325)))) (node (node (node (node (lf 1335435) (lf 136347495104523) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 125351036977192) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 828759097586614280) (lf 42336231399437) (lf 42336231399437)) (lf 1958119)) (node (node (lf 112711552835717) (lf 954873077803057159) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 8412697176895033917484) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 7010528436916257636364) (lf 14698569923) (lf 14698569923)) (lf 140754200232120)) (node (node (lf 10537312403) (lf 136347495383064) (lf 10537312403) (lf 10537312403)) (node (lf 34638710399019) (lf 1026932871938015290) (lf 34638710399019) (lf 34638710399019)) (node (lf 136354006204616) (lf 7674701301061115166742) (lf 136354006204616) (lf 136354006204616)) (lf 3227943)) (node (node (lf 253979) (lf 9150404801462079504412) (lf 253979) (lf 253979)) (node (lf 125907571875973) (lf 8043744298613848326220) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 8191327237512327004198) (lf 15504023779) (lf 15504023779)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 9328607272) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 981901273039798312) (lf 57727649128457) (lf 57727649128457)) (node (lf 990906280989769868) (lf 7674728314962298044424) (lf 990906280989769868) (lf 990906280989769868)) (lf 974965)) (node (node (lf 1302673) (lf 85765799510040) (lf 1302673) (lf 1302673)) (node (lf 11879686289) (lf 954863182198341686) (lf 11879686289) (lf 11879686289)) (node (lf 990910679573217428) (lf 8191264172823892541452) (lf 990910679573217428) (lf 990910679573217428)) (lf 3293443)) (node (node (lf 118209782210711) (lf 954875276826345496) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 963880277192015936) (lf 4362592311) (lf 4362592311)) (node (lf 120410684874907) (lf 855785094605422618) (lf 120410684874907) (lf 120410684874907)) (lf 3260721)) (node (node (lf 999903581552459926) (lf 1035913683047809052) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503909059) (lf 8412697199984778100822) (lf 15503909059) (lf 15503909059)) (node (lf 107598678076771388835266596) (lf 855780693203468336) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 100064886734902) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055082509) (lf 7822239236948668891180) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 828743704692031500) (lf 16040714443) (lf 16040714443)) (lf 991349)) (node (node (lf 3288473609) (lf 116553870016536) (lf 3288473609) (lf 3288473609)) (node (lf 12349489300) (lf 8486421108292781178934) (lf 12349489300) (lf 12349489300)) (node (lf 14430134423) (lf 828753600833699860) (lf 14430134423) (lf 14430134423)) (lf 3293453)) (node (node (lf 10330573011789929414664) (lf 1035953265466703896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5033730115) (lf 981902372551442496) (lf 5033730115) (lf 5033730115)) (node (lf 6241755165) (lf 7010555471708161441828) (lf 6241755165) (lf 6241755165)) (lf 3408193)) (node (node (lf 12013838499) (lf 8412679153700431380508) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 7010429355525432049672) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 122058139566174) (lf 16577847527) (lf 16577847527)) (lf 3449251))) (node (node (node (lf 352267) (lf 125351036928011) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 963864884029161516) (lf 1433647) (lf 1433647)) (node (lf 941365585509941392) (lf 6125012663782550487052) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712130743)) (node (node (lf 3422740499) (lf 100059853537304) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 112155286831162) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 6272586621870053474326) (lf 5973385241) (lf 5973385241)) (lf 3293463)) (node (node (lf 1946378253) (lf 774704901707366428) (lf 1946378253) (lf 1946378253)) (node (lf 55530505150469) (lf 8412670170690432434248) (lf 55530505150469) (lf 55530505150469)) (node (lf 122610177982670) (lf 7010555472807673069606) (lf 122610177982670) (lf 122610177982670)) (lf 3457357)) (node (node (lf 15369281699) (lf 981884780365135912) (lf 15369281699) (lf 15369281699)) (node (lf 50033081294923) (lf 6493992579054663139336) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757367775272) (lf 972891875701358672) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p31409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c37287d70df63d9c099478386b2073a370c0bb0f061b827abc2331ead3e1e32f834e9dd33ba405d4f8585123ae23bcc7e90ef13e0e043829501a13e0626d81429eff015c05d86e10fce1b2c03280051d7d0afe15f80d09dd702ec77581349efb0a5c0684f7b8ffa1ac27bcc4610b093dde2638f049eeb0ba47664f738112114c07980d09ee316c41034f6f9ede02ea3c1c7e70f0611ba7b7c6e50d9e0192375c6eb01753db625c851e9ed7015c0a881349ed302fc06582c09ecf0b9c1114f658dc202ea75fcebf04311f4e09484c28c9f1fbc3e9864e93eb0cf44fa4ab1867e2ac27b1c057045e00c40304f6186460d227afc6cf0e793d761b083c29eb7054406e823305063b327acc05700660f640314f5786b20aea766c0571de61ea43918217001a00147664ef380ae1b4c37f8ef29dd33ba410d47578f961d5a7aac34510dd3b4600980bb1da21ae2398c7a90e613d4e0dd84d702851dae3eb876a8dc71b8c05d4ed3864602ec76981649ea30a6c31a4f4f81d60b027a6c909068a246a786cf0d039d3b7e0ed8ede9e97015c06a808f00c63d2636786da84930c8c1244f478a9a122c2b785289e8b06d435e4f4380fe09227a0cf2704821c9c3f04f278cbe3c9a79fc29705813cf6196833d06b53cee3fe874d8fde1d3279cc5710d691b7e39887a90dbd3cde075827305813bf604180eb04e63bf279ac7dd0ec13cce0f782e28d7f1ea435f4f31852e088a797c68d0d521f6c3f787ec8e4f1f443934f2d817e3bc2795c5710a511a3e32f84850a0a153c34746c58d8a1e4a794c2971d593c9e333868c9e4b1ff43d0c7ef0f413c8e776872e8fbb1f7c3ee46e98dd202ea790c79d0f6220023c7c7ef0f1d3a3e0778ef08e970d6c747874a9e3f19c42b986b49e3b17a47174f1b858a0d1419346ef8dde1fa43664f1988b2034278bc2a71e2b06d41a84eb3817e03147594ec183723b02789c05b0dce1c8405d861904393c46125872d81763b44396472b8fce1caa787c7d70e3d3c3638a86cf8fae1b3a785c04307e201ca784c0e900d93c1e0a881ce9e0b016405d8eeb02753c0e3fd874a8e771cb439d82b68db31fa436c4f019d6e0ada719c6b50ff31aa471987f89dff38843d94efd8096028a77dc7e90e593ba6774871e9def016c77b4ef98dca02ea2c4c45d0b113bde0eb82189deb03f47734ef380c2000c099473b8fd21cea778c04300d93bbe044845301a13b9e77380ba9ddb1f5c37d4eeb8df63ba63eb86e49dcf1b9c72d81329dcb037c3a0c0bb0dd20ae4360c6c10e811bde3f386f68d77016435d4ee380b200c406e81511dc3018475ac0bb1d6a1b2a76fc2a305f6088a385c7cb0e153b761f383aa9d930a7c1a8471b9d921c6a76dc1a702653b6615183149daf1f9c38d47078fd21c1a752c0bf1d493b5605d8ed38e0e3b463f486e28d7b0a641a84175810a05d235dc0fd01761b8c37286bb0d7a1c1c37d81670ade04d2767c10102811bf637e87cb0e413b3609980611d971bdc764c7e70d953b1e3f486ee9d8b01140364ec38d821c8a760c2fd02813afe39180bb0d821ba275ec2fd06993aee1fb807282f302140bc4eb983ae085a0bcc10902f13ade05d87391d6b1f9c3704eb38092028a758c0bf01820d52757c2a31d5b076c1114eab86361a62754c2a31d4f076c1124ea581820d42751c6670d66388c3454e3f808e38fa713c08502f10d3e3338e26869b0d3c065834c9d4303341a84e9f872a1d262b384bc8d8f1b1c3a44e9d83ca079c32e468f89561e4c34786c58d8a1f8a364c7d90d921fe474dc6670d6939d673a874a8d871f74361876106b53a6616582de9d0306f474083509d2b19fc74a4e978cfe1adc74ac31b0d353a4e35b86969d23077c0144e8f8d921d72746c6c90ff23a22745c1dd0096081a744c6730d693a1e24885691d0b04a425f4e838eba1d0e3fd87429d03033c2c34e7f8b321e3c3f787aa9cfb197c3474e7b8ac61ab23eac7d50c9d1e463ef87909cf3043c32e47018d8a1c0273bc78d0f3f1fec3cf4e758ff61f62739c6c30e8e0bba738c4cb0f1a1e5e3fd87968cf319e427b8131099939be14f82549cdb158c207843a8f5b16643ee87df0f5939ae339833f05d939a633184ed090612a2733c017004a0ea2732c4e309ba044a731c0ef00d9390e1b48e429cc302fc06185849cbf393c34e458188c206ec27185809cbb0f1434083c29cb71f2c37e4e59819200a272bc6610b82395635487b70fbe1fc20efc1df03c21972729c68108b60f12728c45b0785393e33e857e9c9b1a5c33d867d0795392e23280d09c93194432b84e69c8f19ec34e4e4581de01c2721c08908b6105271ec08906c638f22c1c45507ce0d841e2457f8b0603342bf4e4188aa0fbc1e24e3f81e20fd40374e3d8852114c20a4e3b88aa0fbc1e14e398d520d6c3f687ef0ebd38de10281ff005138d62b586ac9c671fec3f54e3183c60952717c65f0d1a16ec716c7db0f6b1fbc3da47378d521cdc3e887f29c57196c09282de9c27178c7094e298a9a14a2713c68d1c4b1acc711c7d91c431fec3fc4e1f8cbe19ac27c868e9c3b04440b94e1b8cbe19b43474e19892a125c0144e17858a0cec70ac32d0649384e0f1829d045538462a6856f1c1f122c2934e0d89e611ac1f14e0b89ea141c59f4e0996ca13cc5a34e0784220902345c65f0d15) (ReplayFast.packedGroup 6 0x16742dd509d890613ac25550998906426284dc7af100142662758f1f0956425e3c887fea12b055c61c50938cfe424635b8698a11f12642a1508d820605c2845c3730951422625e86570b89421e24984bca0db0cb4836508586d20f121d8d079095d0e9e1d3801b0761420e35b86aca10303b4053507f86c60ea283ec6970ca2171a83dc6590b9541e63c987f2a0ef158424984bea0eb1e3c3da85b90c9212a2839c55b06fa109a838c5790a5d41be24984c2a0db0cf4194506b8142066a834c2030b8d419e3428312a0cb0e6c831c49109810d9632b85c70b8a014c1b283a8a0c3124425f505f8742172a82ec5a10c11416e2b1840f0a8122661cd85c4903b20740e588988a5715c429550598f26415e3f18e7ca0ab199c73e50538b4a168c014505188ce1662827c4fd0956413608a819aa097124c2a042bf857a0afa81fc54f207d412609482e2a08f145474950459e8e410e3d190418fba39f281fc4850a5940f6040844f0eed40ee2b18546a0730d841f483c2a06f01340525035830a023a1a4c28506b20d22819c03301be08fc1ec8064a063169c304502f81b2107c01c8092a05b0104052502b8af612642a05029836604240b85027821e05c2812c1b30281408e1ac81a31e1940860d682e90265407e10382cd05bd3f361b084e31f9940760b881750222150280dc25903aa1cea80cc3f900e90be626d83ed028a0be47e35017837a161a7d2c5af1f494056290857ea02700940828107079640462ec85df0cb9403e2b486ac85f30be4181900d86da0dac32e4ed380fe0a2c769472d80fe0a2c191872c8e371c6c10c500b88aa0f12804c3ed07913c8e791824ca00f1214293500583a63d8c38d8216a0070b2c16e500187e201c27ffc46107953ff614c82c09ff700b41e984211ff3018c7fbcf4901213fd60dd81409fe718bc3564e839d060d6a7f8c01700d93fbe2d085c49f670a240eb807f00b63be47878fb29fdb18cc3564feb851a3be27f4c5670d593f9e14c81bd1f113f960de8e4a9fc7169c3074fe18a1e124474f4fdf8c3a1d6c3924fab83723eaa7eec143004a0f0a7edc36707593f662ad86a89faf0a0c2e8861c9c970a9c7254fd588c2138c1e44fd38b42183a7e8c6f10db53f3e37e821a9f9b11841e14fb99f720462729c6cf0de23bb472980629f9710840484fc98ace12fa7e3c45507853f1616a865c9f87115423f4fc181da064421b80a49f7f0d841d44fbd804e0eaa7ddc1df040d3ee637b86ec9f6f129c08d4fb586c20f2a7d9cedb042d3ec626385cf07953dae36780649ecb11541e54f5b854e3d2e23180d09e2711dc31e4ee983ae1cee140873b04953b8e72a85be9db70b9c1a54ebf81da10d40534e53823613b409a436786ce0d9432e4e0b80c23b2c76d4e09889611ba3fdc2a706a51fde35b869e8feb1fcc3d78598862f0c5c0a147ef82a23b6a18bc68506210c3e1878655062d1aee0d586ba8fdb016c75f47e980b63ba23f3c2911e251f7e0d08ee28faf394c273424980fe0922202c08108091f5603d8f4a8fa3382c70447cf83423daa3e6c1a11eb5019602b806480c3015c030406780ae019a031c05700c501a602b80688b7b19842de45bf8cc216fa0b2c07d02c9085e02d8216812701ec049424b80fe092a0b3c07d02cd05a603e8168811f01ec04744038102100a10ec05b0439086602d82188437016c10d413b80b204ea09ac059026904de02c81368273016409c413380b204ca200c0810801024603d8090895f198c25744ad8cc612b2255c6630955093603f824c8d1b197c34646918cbe1a42254c6630951170633085c08b7319842dc45bb8cc216ea3e5c7df0fa91f063ef87c08f371f7c3cd47478fbe1d1a3dbc7df0f6d1ec63f787ec8efb1fbc3be47358fde1cd2388c7ef0e211bc63eb86f08eef1f9c7b247658fce1dda3b1c7650ec51d4e3b287528e531d9439447038eca1c0a3d7c7b10f5d1e963d887a48f3b1ec43ce47938f621e4a3c0c7b10f011dd63d887748f871f443e1477f8fa21dfa3b9c7d10ee51ee63e887b88f7f1fec3df475b8eb61f3a3e4c75b0f911e2e3ad878a8edf1d6c3b747a98f521f323e3c7a90f8d1c5e3e5871680271fa400947698fd21da238cc7e90e311aa63fb86a88fe71fd435447ed8fda1aa23f5c7eb0d511fc63f986a88d731fc435440138d72004a786c0dd00ae3c327d7c32303520a2c1a44f8580b63e1276dc0fd00b23b6a7d3c19f1f4d39be0438e6e882b022420a40a78106029a12ac08704a938c60438e30814b020c05240a38106028a70ec0851c3905ce042817282e302140b84177810a05da7d6c67b1d2539461b48e509c8b01147224fab854e3c627d4c715039d3c3678680609f4f01f407d817d02c93e962d680289f470d6414282ba9f43144c33e86969f3f05fc0be8c649f3b0a14071835905693e6e11682b69ec309640fb4eb984be07da3acc7a90eb11c7e147805b03523d8475c871f0fae1d523bdc75b0ef53e6623b843a8e0b1f9c382472380f6036412f8037011d1afe00986bf0e453e5e01283ae9f2b02140db8f889f27040c0144f9183b6081a396c72d04991b9e022807080df006403740bb8dce02ea784c0411e113e3e0228e6293eb27d44fb4f8d81e63e2e22a80d09f1303cc22b80d08df7263c19f89a080ef011c03b46f38f961bca372c0570176)) (q (ReplayFast.packedGroup 6 0x16842e3520182a2468a811c157005e408a8ffc465037a16128a7c1d7229d4286850832d066226da8fec32d066226e28fdc8c71186140446851f98d0a1a0c1e351f786fa0dec5124f49805a3d2229dc1110a75392e0748e4aa3eb1bf409c51f387f2451a816c0e9205947c60ee8206a3df124c2a151ed836e42328f5c65d06ce47a62d58028a147199c85151e786c23f1a8f2c35f083210027a4c0d51e9201821c1c1110a7e389a01fc03f07a216d41c1519388ba464a8f1c1091d8147862d6840d0c11477e02680a2a3bb01d403980c323b7006c1e151d98c2216e289fc6690b3a44fc34651d78c2238ba8eac56b033546fe0c291bea3a70b2c17151d18ace130a8e7c481095147362a784850951472e3588e231cf946b60e991ac8d871b0c34851c98a7a05ca8e3c1a101c63baa8e2c4c70f9d32360c2817d1919470e329865b063147062148e3d20ee0ea28dfc25f011d46f62b1843ea0af19ac265879d20ad46ee0c280d701213f4601a80d71fa146e632b84c2a36f0ba43e6409384be024a8dac6c50d2146ce3358e7ca363075c3f64ef785123bda802c22f200946be3648f26a35b08b48b551ab8a9e441a851c68b21461f628d4c6c50d15469e2cf85c6984f309c60d51a58b3a16e28d1c28f1ee9468631686aca33f159c830519d8342314a7e8c1851fa1466e37b8132a333185c8cbc6670d6146562078608a32714f42c251918142110a8c7c33d1d3546362b487d2a1b3069c86c518b8ac21ab28c4cbd1179e05fc5ee4bd1830a05f45e84fd181223f4408d51878066018c8c2c3830ed21b32693c6131a4d460e2a68e32a303120c254517f845a08bc6114f5f9ebe0ada8bec76907012fbe618815317dd45ee10e86fd027545e60a58be4a12319ec8485177867e3a248bac35b22e71d8c4014c27845a309a8b8c26d0581353e2b286ac980b353c11b8c04a2df08cc1178d5ca0f7080c83d82dca2db08bc623434983460d228b5c2830fd945a632b865b03d9459e2b2819aa2cb074c1488218a2c715a425e4f6b9ed61e1a8a3c041228d3aee0238ebaa2c3006c01080271c3213028afce590789457623183c4a2b70d8c20a46df850e036477c453b8a76389a36ece9d04450596191825b0dba0594001800d0dbd1b76386870b0e621b741248005011d456629281688dbf0a0436f5157834e03f409d515580b206bc374515386e219728a8c53d1c85453e144821ca29b043426f8148a29706b409d51498ac6101c815514781d201c2399c24b0e6645163ad861ca28705841935141844a007c068513f8fb61ed42dc513d892244ee342865c9ecb3d941fd5139808601ca89bc5151d3d44d61bd9074894b192425285bea133155484c5133881e1102898c59f0b8944be2f5859d0c2216e421287810f7541fe2e385c500a641fa896c2cf02460b8a895c54d0ae2149a894c0a104f1449e1c6839f00513e5e00b8f96a24b184c19981f3056209aa7f1c089010e3f8a891c7bd0e52090245bd0fb116d1c6e38d8064a243197c28385592081447e3cb84cc98f304c463c4d2783e6170234dc5130d3531f604480850aca151263ccd2718fa106463c4d278836107c693511d8cf61a6288dc65b05bd446671086b2a22f15ac21f48a58c2a229288ac6170d65444e30f8636a2231ec4887c7db0d21216e04480870c223f4c42d50fb8106021c87d50f3a1fa43b41918c70908f020c0428569025206621a7c65f068a0d3a422d0f3108a17a442350f38be217dc45a4c718106021463890eca083410435c4ca984ba09646544d5f81920314044808521e6161c2a24c919922096c6af50fda1fa05fc87e8083010e05f462d510d8d72442e3ee9054914b022404386131149442627f9107890a12aa663c089010a15846635105890613c42555103803a00540964cc78926151a638cc7f05d2331c0c28c70a20300b40304c7f81060214667818518fd43fe3f887b90b7143f60418087010a32040c28cd090c70d1419e8862a1f7080c13d47f98ff21aca452cfd3114934fe32c82e2996332c469f50ed81060214642d0ed190943e633690f89ce739cc3ff50f985de39f487bc6c70fc943d63c987e31c3543ce044808521e312642a350ef8d8a12aa34dc67d0d3541e600e80c502811f2e3e587fe99a741e42544c8599a6061464250ed82fa05fc6304cb182fe32c2875c29d03c60892874c3d9047a16d451550e79eb243967658132a1c70a5c75350e1809a029a86fca4114620de451350dd8c86192426541e983d207ac32e50db80fe0a0437450d981fa3baa86bc081089a1dda86ac23f1b25434e14781b11df1434626f836b0795433e0aa8138a19b03ac13780a6a19706d40b850c98cde1aca863c4630791431614a90c49ee3095c7b850c584da430e0ee82549d0b124474250c180a63f6a85fc41b0832318a179cc6902aa314a175c2eb0c8e0bca7a1c52508011b7e12d808f0dbe3d0a85ec5e304550d4e14c83529e933d240474fb7807a3eda85dc087053e0342377c3d7094e1bbc03150b981f203f462a46ef8dde046a85bc10f1c4d3bae02c8eeaa16b014c01450b38b5242c6341865ca15f0a040ea8259049501be06780c300de0892856c1b302120522855c4d3215311841e4508588b64212853c0eb014d42961a28e1b1c461ad2835c56b20d5428e71086b0a143269c19a8b00a13f) (ReplayFast.packedGroup 6 0x3042914d229232d4d269a48b5ca6974d2c277934b0a0a249a9a5cb5509f224929a4cb6509e224ba545ca8b0a0214144784a8b9516143447a53478d02179a9a2c65309794d0e1b083c6a683153c2ad8adaa67f1a0c2f34b7b86fa2dea99ec6711e421ac299dc31d05b92dee1bd8b7aa66f0dec99b533986f24cde2fc8d26a66b15a425f53338776147a8dfc65f237d19062b8867324320cfc3fe8e330f42190471453318d0219748f4c5a923d13e661ca8f98a65f4aa4014532d871e130a995c67102624864790cf2109994ca63268528a64f4b747a3522f8cce48ba931d2630b754c962aa8a3ea2173c7c88587fea23f447c3ec5177866645da991c5f71435411627a9044a0c3143c830532180a63eea98fcb6b06662a8a98ec7350ebd3c962aa85711e563c94744531b8ae22572921d24323994c663b286d6a1df43bc34853178f2e1f6298ac31d05bd4ac624592b10a514c4e19f835a8eeb1dd43dd53118a224182987c3571e3d4c3633e85131d253aae35b867f1d554c2e3228e28a61315ac84153078a261a72982c3730b7d2a6e2aa8a9aa60715c42b98950a57715c495d53018aaa15345d952d789fe4b5a2eac2110ba94ac695884cc88f32d9c1998a9e88e311c423c52d78f224b5a97fc5111f594bf680683caa5f7490c2e052f9822a13a425552e99ef2139a91cc16124712df69748b7d09ee24ca97bc56d235d4bd606185869c4b389473e52f38a122e0a822c66b20894bc6066847ea5df126c71b48f7839623da942c65f250949d63d587fd24e9446688c878ca5db126c32e52eb86363a62974c4f30a122522973c125040a0b8a73fc6990d3e19f428c47a386ee11ac27d8e7f23991e463d18791239949d6338857324e94b960268198a5c7449c2e252e18cde2e2296fc39f0b9146a63298546a2ef0ac48bb4f7b8f623dea734c66b235239a296ec16103294b6e2cf85c8a5b3072c49f52d38aaa4b4a3d6c7ad1cf94b5e2428e28a5ab006401383a8a5a7155c2a68b96a163167c8584f2b890a3caa968c4ff25914b3e158835a9e6f3cdc31c52cd8a0e2cf2965c11523a94b2649e84fb129d4b1e22b8407087548c62aa9230a473153c91c52c59bfe164c7014bb78a9a2eda820c65f20814b0e28e84bc8fa715a42e286570fa524d628584f50a0e24d26f3c5910b2e379a960cde50b2637aa95fce7d0cda19ac56052bd9cb203142c24ef580b23bd295dc57316bd45d68ba86b2a57315e48cb52b78bce4ad623183c2a14715cc27a90a2a567058429652b18f361e8a957c04901454ab6309913e9e830ac47a0524d8ae24932955c33f1e3d4aa634185ab0cb94a9e2358598a54b17d450a52a38a9a25d2950c54d13754a7e1b984c29c5b38b4345510d8cbe443294ec6810cb93a362ca833f1c361f642c68e8ca537155c2ac89cea533155c2ac89b4a3d71a0c8f552978ac2124c029804f09854a561588e389537153454d49d78a9a15644eb52938f5a1a42948c6130f61494e929868aa4eb1ac493a8598a51f18441be8cd2a51b13ec1bd84a88f6f1edc3b0528b80a60eb2944c48519a54a1e1be9074a50b199c1999040a50711dc8c852818ae61ac293fc55b0fe13c762ce86691e3949f630b92729ea33d4431e479d8f3a19c42418573099549ee3418314a4f319f47494cd38cc6334a93bc4770c6949d623386170c6949663349258a4e70aac31c515386de454a938c0f3058149be39b82688f0302343f98781084d49b62aa85590aae2732935c04b014949a65a4855f136d499e1558276a4cb03b405252639c5a1a42930d075221d497e19c835aa4bb114c22f863aa4b7129425452598bd21a3292bc611227d2f162758bc4a4ab39542dd52538fb61e8470845ef8bf617bc52852518ce215e4719524fa1361662911d22313793e4e04484bd097e0d8c7c9524d8ae62efa8dfc66b237d492e0788070a09f13f48278690a493008c713447988f20342923c49b00514916339833f0d65413e2b587db0f1e413a921c7930f750dc61b883630b8949060f581dd0b8d410e33384fd208648f2914d2290ffd48fe1cb913082e706cc08481729cef384473b909c9b6f08b42ea4db59b6a164c6db4bad8ae215cc5d6522189fe488291ec485225548ee24e865ca473121481f8e77095148de2b891aea46b17d48d75233822e1a3a918c4fd095d48be3648e7c96730cf459c522d80a6110a915c399088548a63ee8f26a44f1ec43ed8f26a44b13ec27e8b90a447071c495522189f613ac49a521f89ea25228dfc4f5208105961428164a14b19cc8524ed383523b4a396c1a90e5944fe2f4913e9953038c8df4c919952324236fc07b0dbd44be1bc912ea43b039c15d50d380b6434a809c4632025392e0418e4a812700dc04951098a9e44228acc1ab22b144ce2b191329f97036c7e55035806a40d2838c48b20e114ae2a6852a9ff7036c7fd4249851609227d1c0e31f45486e22784048fab00b43ea520783ca481a8f2c44723c9464e0db9192a39306dc8e451bb806a46ea8c8c56b232142f615290bca4330cfc7445217837a1fea84ec5552139409608490248a7706dc29d485b8c2a216a7e0c0491f8138c614e8e30a42b1194909c2a101a1484623084d32071483e28784bc84cf1cd4133520d8bda07cc309909ea4170a5c1145209a33e0eaa903c2f7044d48160ed8226a407))) (q (q (ReplayFast.packedGroup 6 0x40660789018a583233c0e589be938b15c44e24de79bce4b02a3ec1e3053a088aa3dc1011e5a05029e6c109279951e65dc84fd179151de22d836907951f262e891650e4a1f242fe54758ae62326a3a81cb03922322a3ac9271373071c4dc547388a2112c2cc42f180b2016c17854718bd2175aa37c40f207551b60808144a8d70a9411446c58d8a46ca237c44708dd4c1e33e9306a21713d488544af8aba045c257546994f6519e0e588f2a1df120c27790eea8cb04a474c47cb8f961ad2a31c56521055186094907691eb142c27e88f4a8bf159c221545d8b4e179aa2dce190979497692e86210c1151662098540a8af0cc43d8545580a62fcaa13d42720a9514e2928d309ce719cc7398e889edf015c7b754519d3a089a41cc087010609d441c53f9805e03ec0be80dd02ce4fe4031403f883200fa97ed20707964bf40138301044d513e0d784c9278d51361b4860b0b4e0f2aa25c087053a0342a24c3e71f99511e07d819f02cd3fe61eb841f1ff11bbe01786eea88b069c09a54438b42182a8f7c56123dd341e0a88d06a883037c032543f8da2018aa1ec6711ce63c7aa19d433063150ee22581cd0dc1450e1629142a873155c3d8543781f2123c266543587fa1822a19c339245d50c616282eca85f120c265542d9caa4762a15c2c506760bb2a14c65d09660b8aa13c7db284b1e3c8c054238c5e09f2a10c5e3270932a601a8ca8a43b0a1c90e541f8296507a6fcc5651bf14d6e050935a9f33159c7cc49d78aaa275a725c6b71e2503660de8e4a81270364049503581ae40d29a7c565269d421e2b090869ca7053c7294ee780b23b9a35dc07d0d75507e0d093c6a83b0f4c0198062a8371c843688061000a086286cc07d21b14a463309290a833166484d86b4a82f05840948194a82b154435c5413808601c2a08c66b09f21a2aa07c1ef0b811b263648690a81b15c4744540b810a020c0cb5409810602242205407810a02242a35405827a4ee42735403827a0c52a00d38b27354ffe042808303254ff632986550225025e04b843e81d303a4053416581b205926bac5651ae94a262a79288a7f719643288312a7f31c1c36645e18bc219729bfc33d11f935d69ab8547205606dc0684ca3a0d2328a1d2c3a526fd35c66b58d711ae946fe2ab91bea7ef3b240da8196978715c45e152ed8d0a4bb29facd73189608bc6d053a7840a4e9a3c8c7912479369e0cd8197023e369a859c2cb21654fce181865ca7e3188c9ec863aa7df091c0b08328a7db0e4c9f5c4950985492630f860aa477191c35a4df58d0248ea6d3c0850051328e65185a1234e187c9db860b1c624f6a6d2c205240535662aa85571739355e6fa8de0995b492412a4c919922369464f825f1aad2fce0448bf2994716842e39085276d325664a8da7195a09746b04c95992a096412f8ca2992b325412d8d58a7d30cfc19e8a56a7cf0cf41934d718d5e35c29f2d38b22754f8e2aa8a7ca7c3115c2c353df8aaa155c5a453dd817a031c1604df9823e05b40cc4df59bea1abc6fc53dba68e39429a7c16d269d44ee24c913aa793033c9e453d9852a0a6c30553d78b42469c30f93d5a18a182a9e9c29504a94f460238072a79f147c18e8dcca5e302fc97853cd8366050a9acc2cf26b13ff67528ffca797014c2e253c981860b027e5c0391f95332e0da8e2697e70d8c0144b0d89fa2c325f1cbf317c6054466553c781f204d29e2c4fd12292fce0a5815717e54f0e1b78414a783124428e53bf862a0c440dc8142a5df4bbc9d953a386664e8a977d39b25dd4b3e30b8f868c9f0ccc96745238e9a193c2918326a77b0a8c11253bb823e4e62811c23320454ee623083c4a223197c88853b78b42417430781dd272d4ed61968f1aa7670b2c89d4317862e0c3a9d8d00b22ba18e29d7c49d02254eb60b58542a74f38dc9c793a6a7574d1c1e153a98d064e2c32e53678406469a979d36725e54e9e08f82dea74b0cf455549f5a70e27d28b7d39720b9307e60f8c0122de352a9d1c2b104c52c362838b0ca7432d7419e8b2ca73f0c549cec10d0cb94e6e342923aa73305b40ca53978c1e4e563118254a727171c32c85a30b4a0b8c9c8c11f00514e3e16682cf00514dfe1c9937ea71b062c9b5538b85a24e2a75fc04d1d7d4dde24c9356983f4ddc60f4e059c0a37b43578e02a7170b4c014538988ae11fa6c1cdbf187a08cc6cd4c25984a360c11f8c18984b08d411b8c24a70f0cfc1a28a04a70b0a94112538389fa142c4994e258cce38929c0cdb11bda0c8c6a351cb8cce472a9bfc12926f14bce585834515914b462cb8dca978715cc5e152c9a5a24bcc964537d82da151a9bdc33d065a1ad479d8328a6f344b417182cd00514dde11c822d18214dd609482e4a6934d2c9a45373986a36e41198d92a6e31a1424e82d30cb94dbe2b48e190052048425f536d8ada48a29b5c2e505c60b2c18e53658142445a558c33d15614b369668b4709f62d72966c4fd2599488692293650d65385619e8e1496fb48845be4c1f9afa45bc60f536996020d1455f5367867e4d9619e8ab8a6c715c45b553618e8e1ffa9afc105020e19729aec2d306214d369a68d7d046e307a9adc56b08814d667138192a6af15942a050698b4241a29aad3092106159420a5353858a4d461088e6a8e5b075c396534f8942150a9a6c235047e) (ReplayFast.packedGroup 6 0x4b84114534d8b3a51c2970c369018a4e3c09f93b327ca4e6c26e8d851c6a3c1e0bb81be9a073a9c2e34c7781ba3c1a4f7d1cb0ae227bc2f88aa098e731cc12e825918ed31ce639825b1a05457e272865ca2134e2c83350fd8d0a139a879c565275941e62b5843a99f341e467c841f18cd41e6210841918c93e7e0f394209ed70c8c1264ed381c23dac2374e7582a204e26d3d42103ce183a6b4c4632842178c01383ca9a93006c1e24d0d80a60eba3c2c41908de1e143bc840288df10642374cdb852208dc7bf4cd789fa289a646c67b18f3187ca2e4c01980235a46c9822f1869300663c82370462300263ccd4b047a3042638d20b184f51f49244c25a69a4dca607c1b70a6605d25ffd37f11fd2fee30a87b097cb03b421b938897c32f5c5eec1cb038e25aa5ebc8d9039222e245bc5851abe0342459cc27116e2f5c4598c27116e2f5c5ff4bd3844a0c625e8c0f128252ade2da8b7e95130cfc9d248b7984e08ec11e8231181d22ce11a8bfa84d3185413448a5a7b2220e311863691030cd419689a290f719c497048738c222a22431d0972399217e19e8ab690b703bc03b484581de01d2420d07f074d14c62178531292520de248929c906b120c27784aa8a933f4c04392490a9120ce70d8e751c2d20be6468cd6905b159c1d09408904b020c043827a8a9321142a44809914a216ca3445498a9220244598821010602144128193038e20da412ccc70106008400e8015003e04b42b28da6901315244048837110615344108083010a2274a05832d032615a42b58115115a229c33191090f261fcc42d8611116d208e041808704f120265e985498192008400e8015003e15248af930d0795152633d854910121a6441680bd0a9200540108083003e02140c988091b4e15ac7e180c7010e2102404c6ab281515260648021105a0f0c33d80c5003a1524663851109224ba441981408a93005400e812d105a02f403880c5019200841e180c70106007c042880910660504111834b0a920b0487d8823106a20942fc8bd1105d20ce33d82cb06362ff418984db1c8d15267d680c7003e088c4048015003a04b441680bd00e2032401083c30112020c04284d109a615244118825184a2f442b888329013005400e812d105a02f403880c900420f0c4048eab018e03141a5801f044600740a08015025a3eb42698823104a0224041808517c22f745e78bdb17ca2f7c22680d702fe016407e8ed2901343f4404482d877619ec06480c7017a020c043801f1f5a0fb428a903921061aac34c831b044620b49ff884185b609ec160863c905b031c062834b0106007400a8085025a2024642882d10c6217a416c089010610f4062801d028631c48798f9f10f6203c63c8872901320240e5882c904b08dc4124823818e03141a58083010a210441188811909333e12e825b19b531fe0a88d1691030cf4a754825803a00540968083010a220406380c5069641e44168829104a202419d8d0d029a33825ebc237047e08f46a44bd5891614a25e9c1c91139220663f817d199d21ae5ea886b17a609645eb486b84b609745ff4835810602140c9886b106a43cc44054ed98ae16d463154eb867e217a60ec089010e183a5fec0c7018a0d425eacbd517fa097c60e53058902192498294aaa373159c1d091b920bd53a62ac8555134d520e012849f2076520c2a054e78ab226daa72c55513b5538e2ac855513b153862a6855913554a862ac92a09fa7021c0448fd281d709ec07580a4a9bf0cdc2ac87b0a9bb15b482d54db81f206bc09a47c58d8e1f12a6cc2830431535e36c91baa9ab1b2c03054d3886a40daa68c0e1283948969128b7ea99f142c4a64eb781ce3adaa66c6830631532e2d3860a8bab19dc2ea54c9a8d6482c31b54c79b26346c1748dd0a4cf0cb419d8e1706b6091c93354c5812a09f2a61c32d1c715306028936aa97f134c72854bda6be00a28f6d03b23da15027dec0191f7952ee199835aa9730b3416e5401a80200a2a18c3450cda43de2f88d5521ee3c9a6c2c499278535561089430984f35546138c0a9aab3554119822f1ac535566aa82391b0952de2b891969e4319c479086b4a96b061401a80d7011e18548dd545b8ad2516a074c04101d152ce0259080a963014425e4e71a302120c73854af868a0b1419252498b4e49220fbc71d0e3207daa56c42d00924202a55c5690985483e248920ea953187c81854a7851e086a69ec07f00fa34f2a52cb09068a2b1a8c2c03306be107c8c280d500c9528e0d180e50dd5528622a83c89b73385c19d874a9abb35746b48db9045a364a6aecd5d047608c46be4d5d9aba08d46a5530b8ae238843cf930b0d61527e2b384c4a91f0de48ec4c8782fa06146434ccf999e316268ccfc71a2b006c0384cd798d205fc66b4cd582fe3352667c17f199d341e018948e984708fc0344bef97de05740a88d1897db2fb40ae81511a292fb66118bec97d32fa40ae8d069847054c6114be9980e054c5f4549d8466506aa4dc229044a0c0474e549980420eaaa4bc02d011d525607e813483d307a412a411d8de20472a49c45d22b5524614082b8a91f08e4030548d82f6432aa45c3e723cd52260168062a90f023447d5481802e5202a42c2c5064d520e0db8170a43b06ec0a34c8180fe01f46404eb7850e3adc90e5481804a0eaaa3fc2810575)) (q (ReplayFast.packedGroup 6 0x31b28edc0cd017e0fc48ed80708dcb1b9462980bf019655245e7806d003253ac11155498dca314c0658c5f2a8a0bfc75646e5aa922f3c0a886e4aa9302fc636952d18ba08ec7628c568dcb31b45e780cb047a315c62f8ead05fe0bec3725547837606f437241bf83c606fa372c6e518a5551662b823d18d9550e0ae8c68aa83054462981b918c206ec6c2553f88a2112c2278c6b18ce31941f694beaa7b0b9c9d2c0cb29ea088a873cc6d0dcb2f3c3728c6f274a08f48738c56a74b1b94637953d05ce4e92a9ec6e518de2f3c06e819d019a54f462b80311c16018462a86cb0d9a06dc37b876918d639d409984c70992003c63485e3218e40e4a3b83ed18c6319401f8c66aa7b1b948738c6eaa771fbc62a46e5979e037463086e518aa06dc6c247df8fbe5356a3e807f18b5439e06585e31d4d3f5e3188c5c8dcb185c37281e703c6182a372c0fd29aa032c5e786e50896113c6338c651fae0da40ce80cd019615245e78ead05ce439c63180530b060f9c5f9938b0bba4e6c1e146e581fa01f40ce80cb0dc953560658bcf01560a34149828718b6318462e81e3037206d46298c5502a243147ebcc57006208f47b38e0a9eb7015c14885d10fda1ddc00294d48e4b152406890bb04fe0a8c14c8c5b18b231740eb8f5b04321c943ad8fd6aa730a4411b846108aa116c6358c6718ca0f7c070857723a954de2f184c7004e54d623183ca83cb0a34637828118ba178c0f25533850a0a4c62e8c6f01e611647be5531a8fa316aa96d52d01de543c03a552f8b2631aaa96c0ef2a570fbc03a4403888e100aa94cd8518dd549e1f78d151c8154963578c608f93315ca7687c89f9f3f3c09c5523879a0f641e2836118c53d6e2a485d11eb631ba073c29d18b601fc14b8c5d054a31bc02c827f01ce112c8a2d1450dd53d86637844b01ce173c13f80cf098e0eec7b08c5300b206b48bd8c59053a316c86d87a90c3945ee0d6805905d2401477c8f051e1e003410e50058012002c8bd4f61877e3d82184c1a10346314c1848c6083cb034c0778bcf01e6319c8028c590182079411255218b0e31aa0f2c0d301de2f3c0798c67200a31640f281e7004e030c1e584d929ed547e1738eb0a00b01fc0a881a1051208bc80287df23460b9c224844b18c231ac90b8c6eaa3b0544a8dc14118a5546615584672a2203d2a8bc5932a2b138c635453b879a034c63380f107da2f3c6348c6d02ba308a182c53b037a0a7c1aa90eb0d060c14a89c5dd0cb95446078950f98ce542e1f894f69cf314ec0de950b18ca394429e84e11c4e181c73c550b88c206f485d80d300b2020422386eb0ef6165c634921118c642fc201c35f0805075626380f107de11540ea950b2a1b174463641d58e3a1c8438c8e5b027204d417480032172318404286e7036a42ec62b80d118b60a640ea8c5caa1745943738c56aa13003410c550787de03c4038804518ae08b44228c5caa0b03bc068550382f605c2a80c1a3050a1ddaa7fc07f05163be285ac4590b0d38ee1b48e3a86cf0d9c85a54fd9a0e018462b802b03b600cc014836718c553ee62f82ff18a553e60dd8142a9ef165c63454f583b60794171427598b6315c62e827504b253daa78c019004e079c0f294f101e253d2a7bc23b13e153d663494f38b2e319aa78c3f109b20f0c0618070a9df03840324f9b84b23e6aa75c2ff18bd52967568c56a71b0f347284733851a1cca9c1c2fb18bd4dfe1af8c6307d601da8d8c07f23614dce11a8c6ca63f3e8c63052c981c64b22985c0f125c33f94856c54918d90c361868c5b1fbe3bda186c461037a0a7c85d853b0342314c2718179205242b4299830d012a07a2964c577255b174411a8283255a002c7ef8218a55b0a0c02d87ed1e0207440eb82571cde316a66dc5d10e36336a8a6d1e318bd3dfe63385cf05061c6c2a4805d05563dfc225844918de31ac07a8fe518c246dc62981bb09c64534728471b8002002c38d51d58102111c7bf514d876a0eec2a482350bb2173c8a682e7294e3b5c36580650056050c08693a8a29b05248a6810b20213dd662982f31ee9434611c8c569f3f31b41188f8f18ad3d861e18da789c636163578c6a83ab07547b04095812a066a185d2c90a0e4e0a0dfc5e308c606fc1e59477061506fe0df85e308c642141e2830b86da183a0dfc1bf018a0ecc9d282fb061612749b9802903b6400a681c8c709fa2342551c2dd1d3227be027812c86170c2c9d248f991f2250e30a894291e71844479430b837e0c141858f9f0cb914b627e8b58837f178c15284631b4e4214a3b930d0c02340c970862f0c5a06fc09f90d109ca3a7485e41bf8bc6118c152860128ee421405f861726fe3a9c9d2868505ee197489e913b09b24e6c24084dd1b0a06fc1b983fb1de20b8a0dfc1bf02c205dc1fe938d23aa04546f382770a5a27bc536833d14f927be54d89ef095a2a8c985878c93df2a6c27e89ef209d14b664a92ad0a5a13f459ccb3916dd14b6331861309fa1554256878d0f261e7c3f9852d263d4ab69d09471255a2d6c19e8b2aa8e32d6419e8b28a7ff4ffc5628345160d4ffe19f833d1569217ea52833f10bd136626c84d10cb94fa69f48a59068a299a9d6c4dd09c23a729d2c5e328d54dfe2f19477054a08a483381e528414b86970937380325082970c2a50bc6369ca3b84630c02) (q (ReplayFast.packedGroup 6 0x1a0c0a3514d821a042c2d3865ca19f53ac86745e58bba179432e5145804a008c85e85e30c020b4c9cd9534a1cf00740788f8aa19f008c11150bfa17e09fc0118223217e433c637829321cd433e85f827f004617862f182248bb7176c2f050bf98b206741478c6105123b2462d4fd785223f5c6374fcf8c06197275ecebd18bd06ae0d781ab0362314c62a914d18c13dde0ce81429ee71744a9c4f6380460674a8d844b01ca173c02c81a11ec631640f18c5b00fe0a348a24f63834203940e8801f033a0a447b9807f0102316c632829503ba116c62b9505179e08bc10c81511dae1b2c7b14f738522016422580e503a2067477c8f0f043a0ba41a98c609ed7112c2278c671ee63192786c151034203dc00190b92a063c327adc1ad0d9e016407294ff18b61b2c0048777051e31642f190ea9ceb06b402c80e502a23b6c7ad86cb0d9e1bdc73a8133098e002473c8d6918dd3d6e0728f19837e018a76dc1ad00b203940008003006204cc62b8eed21c6178c6378e7988960a4c77c4d158466510267cc2d3021a4fca372c463033a0a6c8569504807f0a0c0e982190e3a1da4a97846309a652fc90883c318ca318c1ae803f18d91b8614d8f1884eb03740ae806284970a34125420f81e201d20eacc6d03aa0da41b08c63041e319c21e8cf907a224c2107c1d501e234520eac46127720f0c2698c6903aa31642cb820f18cd086e0ce827f050e1b92107cc6d0a9206740788e3f0dce512c7be92db29da09d20eacc6d0dc207546338461033a1524107821b04fe0a0c372d50518b9086e9dc85cf08c20f0c26384e318a6068410d8c6101ca46c486c8c5b1cf23152370c1d518ce11841e184e318a6068426393b90b9e067405c844b18de31b4107821b18c20a9c76d8fce84370ba48fa94a6841f08c411a8c571c8a31720eac4610786138c62981a1098e4ee42e7819d01e20754637930b18da31842a482e901a204e415086ff18b63b0c8a741d598a60684a8381d4833b1b845e7819d079a3dda0dfc3df18d9067610d8c6701ca06fc62c819d089231ac1078bcf042a4802107c21b18ce06742238c65089231ac8b58c6907e252fa0cec21b18ce53cc10d8c6701ca083c3708bcf29ea06fc62c805b0436319c07286e5033a0a3c77c8f0f05d245ec10e84c7001a476c77387ed82a631a2372c21b18ce03940df8c59019a020403e80b118ca31541b481b3036a06dc6298c6118d645ec26384c907860fc463446e18436319c07281bf18b231b411b92012a5d085611b8c6c841f173c10d8c67041e2f3ca8580cd017e34541e2420f8b9e086c63381bf18b2016c0ce80cd041e3dac1e2908506c2319404090bf0dc1083e0df8c59051e08541078c611eb61fb43724f6b837e31648678c692a8631b411b944500023daa867c1bf18b206741f48c6d18c608dca96803318de3dbc03f8081219e316aa7acc53037654baa79cc61037a54ba8b5d4f30437086c5e783ef04362f3c7bbc0bf00e9086e63680dd04351fb67658068843706fc62c8237240231ac10d819d29ea3194040953b0fda5504aa18c6f1eb631848698f0f1eee314c26d92b5004a0be462f4f77851e0ba43f482170b9e00347bb90c69eb706e40a88c528fdb53d46328081037e316411b920118d6086c0ce8f5b18de54f47ac8f6300c2318c62b80050b06173c3f6916b0512552aa9ec1bf18b2016c0ce86cb1fae435a6dcc32d1b7151160df8c59046e480463583e1288954eea7a8c65010206fc62c8237240231ac10d83cd07da31a4aa1944580d21b2c36786f721a631840dc81b518a6315426490b9288953d60df8c59046e086c0ce94f5079a0fb41f38c63006654b46378f6b1faf0a0c7eb4f6baa8606fc62c805b033a3b8403e8c55036606d47b5552d846e0a4466d54f586d206fc62c8237019a421472e85cf29ea318c01983d900ca1b2c76b8ef718b64e962d386050bcd086e0df8c59046e02b49008c6b089a319410d83cd07b254b210dd3a518de02b49008c6b04361b2c2268c6500d20194aa1803307da54b663194f588524bc2900c1bf18b206740dd81bd18a6480463053a5815a02e40df8c59033a1144a9f8c6b037606f47b5cf7518c1086e76b86f7017206fc62c8f6b0b9e3bdc10c821b18b600349d28c5305d231840de8c6b0f9e113426384c918ca39441f68c68a74b06ec635844d219f18146324f6b8dee1cac05681bf18b206748678c611ed631ac0dd920118a5433e0dc81b5037a314c85c8c6b0f9e1134263947718c93dae05680b9037e31640ce844d18ca42141f68f75036631543028c5b03ae3daa15dc28705751b960dc81b52a76314a0dfc1bf29d64e920dfc1bf2a7a433a0dfd3a5037e314c02c80cb29ea0894a9686830bba317462f8c6f050e038c372819d05f60bdc630865d1f461ce481e8c650d5e31ac26e85390afd439e9c18c60a19f06fc6378c530dca06745e7954101ba439c6349547219e396c368806907c231b20dfc1bf284154de0a88bcea1cf2f3c37280dd02a25524637942103b6315c01880610d961bdc873819d036a54dc85c8134aa932f3c0a880dd033a54fca9e95490002000c0188ee718ae0a1c146954b98ba431462d554982a21b94a9e80dd033a5524030800921c95526aa080570dca067406e953d1c163b8462a8293036a3182aa3cbcf18d2550c2648c6b2a8e) (ReplayFast.packedGroup 6 0x314c85f80f7027604d47758e5b000250fa09dc025026e0f1400282e70216314c0ce816918b20ba409d8c610ff631ba0b4c023044d04de00282e70216314c85f80f7002e008c06780c3088a118422d845508c608ac6358c6518ce31bc62c81af0102039409b8eeb027601c4a9b413b98a60f3412487c9179d04de22a8c6701ca042c6298059088a118463581af217e116c63280810eee1b2c0028025098e04c426483c718d20fa41f88c63283a2f3a002c00508c231ac0858c53088a06bc22a8c6701ca03dc85f845b18ca02042b98f04800b005c390800518ce04dc9258bce826f05a462e80250e420f0c24e84c7078a042c62980f7026e134c63581af0276396c0a880e30b9e042c62990bf293a31642f285e3021e31bc62a845121b104de0b48c5d01c6009439083c3093a39740858c6909ce0bcc09b8e5b0da231b41f08c2282d3001463380250e420f140ce80f31f064922002c0250e420f142e783c30216314c85f80e50eaa31ac2698c691cca2f3c3ac813705e60f7462e86ff1cb605a476186d118b2018c002821c9ccb054c0ea4759804a1c841e1875518d6134c634810b026e396c17983dd0da239023aac0e5004a1c841e285cf07861274263810b18a642fc07b81af08923c1403e900518aa316408785e48e43042c1e687211cb61b443ac8bcf0eaa31640b48c5d1c820bcc1f4853b8a76318a720c0e3184631b23f6c3ed07ce0bcc6368f5918c51396225914518dd05a6011819d02d20a5c27247558eb22f3c3908e5b0da21bfc76183cd217e1d5c3aa8c5d015a05a23acc3ef2a1d1d561e690bf042a1d540324757846634543aac005042d1c860858c5303421c82397cebd18dd04de0858c5301ee131c26982f3026d1c860858c5301ee04cc12495368bc3178c31c4459846e1c6c3f4424987e21fb20b4c10b18a6016485f80f7004a092414d829705320a546378c5918c2316c0d6807f02d23be40728c6708b20fb463685d1229e3b0c1f786ff179e0bcc810445987860f1426385cf22961bf48a742498216314c85f80f7003a06740688f8d2a0a034c6338bcf02a206840998ee71cb600043688f18821b01fc0858c53217e03dc00e8023033a06b40868c5d0492316414b81112a0a2f3c0a884591dce13967b585e118dd116614b80231ecd09260888248869331b40a884e51d9904360858c53035a03dc012810d18b20ba408881690eaa0d22086c10d022311842319528821b043462a810f0222179422c8c6500fe009401183cb1cca131c227872118de0b9c85e4459821a3154088810f004a008c22d845918b217941e584c71c821c860858c5301ee452c37f87590691116622d82498216314c0d690bf01ee00940eb82e902d21cbc12641699dda3c3c09d8fb1229d043607b810b18a606b40868169217e11641248c5905d2075c01287210796131c79191568e43173c8a787210eae0d2222cc46108b631ac2928c64849301fc85f810b18a606b402c824702c2116405d8e5b21b61ea40128023049231bc73285cf0c3939960858c53035a42fc07b802500460f2c2638f051c830b9c1134249854a178c124445982160094011844508b242f42f182d3275e0f2a22cc44518de11442278c6b18ca513430586591cc904360858c53035a091c03f8059217e0094384870b0d9e3bb405d810d18b211641528c6f0896319c92485831c82318c2fecbcf0a7740cc6364459888a042c62980f7004a0074011819d01a209242f18c6f0896319c29d90e7078647145e7424984560f2c17384c722ad043638687590e621c2478781d705d2092410b82b11f5d042e85f80f7004a0424085810d18aa01f422c90cf0bfa31bc14d82a705420a9462e8c6118b63164071832300b645347ab8c6b22be31948ac844d1da917f622c85fd18ba0a5414b8c5b18b2476c38e91f50b9e3bdc7cf8215179d47d622c85fd18ba042414c8c610216033c01283cb1cca36128edc10918aa11642fe8c5d0532318414a8c5b06460a5c62c81d7217e3bec12645fd88b2033c086810b004a008c2fe8c590bca0f2c09e8226a2d708fc63645fda6e6433c22c810918aa01f485f85fd18d61144a86805b01c61ba436091b118b60a7c98f4f7187c231a23e4d52d18d917f607190bf004a005c01191db0896113c8b58c6718ca173c2718fc7289238ec1e68c63179e31b481987c90da61b043e382b71ee217f28edc05b01c6433c0848c5500fa42fc37486c1263e038c9568c6ca19f04240cf8c549fff067475ec72518d91cfe62c872d89ca31b222cc4591d7a318222ccfff021a042c808845889cb067411a823718ba54145e74459804a3ffc7ab8fff08b2042462a90cf18b20094085810d23b61cfc38580f718d61cb463291590646316c301865d09ca54d2396cc5500b618143968c5aa3b73d5c635844d18ca457ea9a860122bd3d5e27195348e7f3ffc22c810918aa06a48678c5900b601f4086810b217e009400e819d0da202ec22280d123b631ac39f844718ca138c80894768e7f0094085810d1ffe1b440848c55035201f485f90cf18b2016c22c80bb003a067422280d123b631ac39f8c671f1203c462e8f57179d476e2248c6701e640448ae853b18b9116600e819d01a60394068845918cd3ffe637914d1b4e36140128ffea2d7042c0848451089e31ac6328e6528ed45360ce914d0d02))))) (q (q (q (ReplayFast.packedGroup 6 0x31ac186802b1cb2087c7b1430d807e2f3c14b8549033a3e3463383df29de1b4c3e385ff0d12163c28e8c6880cb152401f8bcf033a019462c82971f1a1c8463342199d3a0892032c06f18de152401f819d03a23e0c0688c5b04560a6477b8c611dae1b2c01f8bcf2a4600fc5e7806900ca00cc0b48c6305e60d841f483c483a300fc7b98bce80e30a6c7a5406f8a920674086829b18ce1d64068403f80de31bc038803f03a23164a78938483a331b40378c6f0dca317403881d118ae08ec10c87890d823e8c63087871e1e0a0c0e9951f042d07460e88070843300fc636806f18de1b9462e807101e2319c0718463043254441e2421baa2a314a10cc36106d2318c63283d108dd00fe10c8c5b00de31bc3728c5d18da178c62c82350bbe173c03880f118ce1524002951918be086c62b803f29ed086e02281dd00520b54806421980de31bc3728c5d18da178c62c82350506173c03880e31dee3c3c39e8f9b18ae0746022951100e501c60378c6f0dca31742318c6d0a920674068827f054a0a841538c5918b6318411a81d700e2173c10c8f0f0e7a3e8a038c06f18de0a9c63081a30542316c03f86e518ba31b41528c59046a016c13f80e30436319c7d1873d0e723c3c3bb8f85088e11241748c6518d6314c1b48f5680df31b40e885d118b2173c03780c129e20892037cc6d03a2173c10d8c670ba23164a85807100de352210dc0f12a4d07460e8846118d611542c98c6683a331b42a4800503a2086c62e82350476316462b8c5f008a076c014836b06da0b542f2865d044e1a1497e421b83a231b42a4819d01de3df47cf8c5883a331b42a4819d03a2316410d8c5d01de3df210dd27d01e254aa0e8c1d118d654942288c6d0a9206749648c5d053254120e8cc6d0a92086c0e880b70346067c630830d18a9074663685490436101462e80e303a23e8c3e48c6118a64ab4225953f18ce31a41f78e6483a3016c6368549000a1cf439c8f0f207a08648b28c6503a2315c1b48045005110166368549043606740778f832a0a316c14c8c61080a0ba40b48c52880b3bdc38e877901de101477b871d1df6075c19e824c880b00140ce871f18aa389c290853d18ca113c9bf84048f9300147d18c611d82317a3c2c0051eed1d66232952e8eaf3174071822503b6078c62b8c5b0476406a390c13918d6438c62b80310e42116c6328c6d07be08f47698c6306c2163c63483e9078e1344a4d8c5e8e431c840ce9140827306742308139052e1c848a041398eae31a41ee846118ba1d641e584c709c64eb462982f31c821b2c37b8227044a0b9c1518139035a31823acc75718d20f74072835d06c20da46318c65088e1e123abc461242206fc2698c63079651dc019802118ca31b43aa8c5d047e3b4a3aac19d0e423df2184c75506120b9c62e80e3000a06749c18c6106b21d5c62f82ff06020bdc62994fd1e1a43923abcc6118b6021462a8323107d1d560a894fa8e43482c0798c670dff317c17382ff05f6314c73a8c608dc308cc14180e3000a06743678f0f00d21d5c17982e70281139623382330506038c2e791d518ca3dfc636434b98a606b47ba42498b42172a115c0dd179d05a6002819d1b4e050a073c29701cd04ee0ce86d30d821b2c02b854901a23df415282a318ba31bc63080e3047e40f41a182ba826f069486b410d81e61b82085d0ad033a042c14d8f8882172f3c62e810b18b22f3c0868445033a161c2f193ad0449042e086819d0f9a46dc173810a821b0a941538c59236e3182085c34b18c1039e9c18222815b115463340058216314c0d0810b18a600140868c5905d231840738bcf015a04dc2e782e7217e06741a58299053e317462d80e3046646c2086c0e7179e02b400282e70216314c02c80231e6251f41118c6d18ba316c15180e3047e31840d6810d21b60cec360947e81cf04dc2e7800505ce042c6298023034205a463082e918b204ec11183ef01ce319a0b4c13b0216314c0d080ad026e00740ce83b907de54446338c6d01a203941538299054631bc62e92ad18b104ee00b8072815b042c6298017015a2f3c1158c61027605a2115c137000a0b9c0858c5305d2309c62c4169815a2f3c2228137033a05a40ead0bb249105a6a8880f103aa319c2248c6a8277092403940ad800a0b9c0858c530046067409d80ad05e654fc63790bd18b20ba43fd8c608277111400282e7003a008c0ce813b018231b411f823718ba3df462c413b844608aa056c13b015a02dc22281370b9e042c62990bf01ee009403483cd0786131c09a8e5b283631642f18c6f18da54fc7b8413b800a0b9c0858c530276319c223844b089231946378c6b09ca3164174921718c104ee012844501ee02dc0858c530d961bdc09a84c7078606741f68c690992548209bc10b18a603dc012813707960f14263816918ce0fb41f78bcf05e604ec05b80ad026a3b2c3f6413b804a04dc1e2816918ce0fbc5e783e718c600cc1f6810b05e631b41e683cb098e314c07b801d033a1bfc63581af026a04ec72d80d301be1b440688c5d00ce0a5c11b8c588dff05a46338137000a042c629801d033a1bfc62e8fe701e631847be82e918b11bfe0128137078a05a463383ef179e042c62980e3034204ea115c21518b105a601281370796164c63584d329ed04ee0128137078a0f341e584c70216) (ReplayFast.packedGroup 6 0x3ca4aa24001801200fc5e78001047208cc0d58c5703b63162000c02b01a600fc5e7805700de314c63081ad00023be47878eed0eee1b2c00480c300e2318c0888c5905d21fa40d885cf001a452c2638fb48223002401f8bcf022200c462b81db005603041114111801201bc6298c61035a00fc5e780570056034c0008005033a54747704071807e2f3c019811080030024630806f18a600ac060807f0002002c62d807118ae07740d581110d963b5c0d88ead18b106c61748216835700ac060803f179e08cc1118c58822300ac069803f179e00140ce951d00c101c6004806f18a6318401f8bcf047201c462c82e9107501c6a6a800980de314c63081ad0056034c01f8bcf000a0b9c0388c59035601fc040800918b631940f181b118c6515462b811118ce03cc62e8151037d0446015803f08ce044407a41bf82663b2c68341b18356002400082e700de314c0d6802b01a600fc5e781b118ba03cc63383d302a2439403141b1835601fc62d802b01a600fc5e781b10da61b04636823f056e095c71841b1807e17f20d5c2e700de314c0d6802b01a600fc5e780570eee3be436587131dda06c408881ab0a7631720d8c06f18a606b4015803f179e00140ce8c6701e631743f7835918aa540c63b41ab80de314c0d6803f179e00ac06980bd000a044462e8c5f05ee0c040d58c57006208e40df8f6e8357076c1b34111807e1bfc5e7407180de314c63081ad0056034c01f8bcf00e2042e10a91a280e301bc629803f2a6d01be3c284e318d6136c2c88c6880cb06943bb402b80de00ac23081ab18d500ae037919d0f0a0444630806f005600fc5e7806500e23164119819d0216314c0d381af18aa31ac0428fe50e5d042e085951718cd044603781ad0362086a037c10b18ce00ac032807118b20a0c01f8bcf0466038c002819d03ae316c0888c6300660f4c0e88f6f0d9602040058ed718ca085c22d82e7217601ba088c1d718b6021c0858c67005601940388c59050600fc5e7823301c6015c0ce836102223be40408c6508b642ec0688c61054231bc0ea85cf1ec24e3438d41d580e23164a86881c8223075c62d80870216319c032819d03aa04441e290bb01a20f0c63082a11ec104460eb8c5b033a04447648c6083af042c633802b00ca01c462c8283007e2f3c11980e300ae067403f81d72362436c77c85cf0e621b3c0e88c6306c207548ae83c518de033c75b824d067a3ecc63041d5807e2f3c032807118b208cc0858c670d9e074463183cd07d21b820e8c03307a653ba085c02b00ca01c462c8283007e2f3c11980e300ae067422a810b18da152406882a118b601fc0e88ef923621b3c2e790330b06318a0e8c10b08aa0674636854901a20a9c0e8410b98da042c632808118de1154015806500e23164141803f179e08cc0718057033a17443928c6103a240f43f4833f0e720aea0e8cc6108aa06740d681b118a631ac0b4c4e30b0d042e637802b00ca01c462c8283007e2f3c11980e3021631840b49477210a0f341f68c6d0696336c27181b118d505a6038819d1dde01941558c6f02160aa46308c59050600fc5e7823301c600142e7816907da0eec1a581490d064e920b4c07100ca31bc0858c6100563164141803f179e08cc0718e51098e45ec62984db09c631a463581b118da0f8466d410b88aa00ac01f8bcf00ca01c462c82331ffd00ae032807118b20a0c01f8bcf0466038c0ce84450056042c1a582f318c242ec62d816918ce07440ea8c6f0b06318c01980610d9631b476b85d11ded05a60b48c6b00ca01c462c828301c600fc5e782330056042c1a58c610896111c6378c6501123f920eac19d088a01940388c590506038c01f8bcf046600ac085834b03aa31820e8c16918d601940388c590506038c01f8bcf046600ac085834b25c231820b4c06500e2316414180e3007e2f3c119802b02160d2c630819d089211442268c6718de31941538eee82170674a9f8c6f021631ac224844d18ce31941f68eef0c4e4212085d53f18de00ac629803f2422134c63181690216319a0b4c03f179e02dc032807118b2111c1e98c6509ca51da015c03f179e01940388c59046600140ce814102860b9c26f84db09c631a4635844908a211346338c6f18ca31b485683691dde0f841508c5b1f0a3b5c3658d15206600ac631938b23d6160a09dc10b18d501c603882a500ca49cc0388065007e2f3c09d916b0546318401f8bcf07ce31b463190330da61b047d1413b80e20a7462d806501c600fc5e78c6d047e04ec80d8c56827701c4636829d02764924842413b83b6019401f8bcf00e209fc06780c7000a319409d903318c6014c1b08028815b0b541b3407180e2319c0ce8455215a0342038c065055631b43ab806508ce0aac2f0406598ba0194636406f98c20ba4a8d406980660f4c7694065807e2f3c2a480650b9e01a462c8755052e00fc5e78721015901a60328549033a17440388c6e80cb152401f8bcf033a01bc0328237047a316462b8c5f1efa3b7c6308c6f08c23612032c06f18de152401f8bcf033a019462c829103a23e0c0688c5b04560a6403f8ef718c23c3c76b86cb061a01a40b48c5305e606b4174953f08b10c3601f8bcf07b20f846318c69242254fc8698c6a80cb01940378c6f0a9206747be82970a9200140ce8f8d08c20ef41e083b918ce)) (q (ReplayFast.packedGroup 6 0x1d1c1764d438cee355269fc573068a38ca67bc13119ed34562b894189a2315a49074d07890619ac27e85551cfa1f6c3ec87e30f1e1e5c3d7883523021334a1b8599007a06840a5811901ca1bc47d44d019f6a0fea67bc345058a50f266dc21f03d932be338833d1e7a45cc35a4ca7a23e1a2a294c485220e14a408a92dc992f156c9434c7f8cbe489a63bc3a719ed31d633085eb0b3a184472a948e98e7124c94b8fba83ef31fc6154037845a074c12f803703ed31be18b814098db06940d186c898d735d420880d118d315f48794737866e02342af873704d5319e30a94de98cb16846518c63872e1712630c40f23da12840968051009244ca62fc07f1e211e063c08c7318e931769688dcc98b7167c94e46798ae619e262cc313062a0a8c10c4c578a96420a62acd0b02a23042629cd7b0646361a626c31b2005260e0e28982984f16742024c2385964bba60cc34514ed305624c905a98131f042ea4c059f4224425ffc59b0c8644543054bcf8172195ca374bc1867a44342c6922e976f142c82a497f8bf2286a41fc4f523650676275819c90770cf478f47fb8ad2066a3f7cfa50c1d1fb62ad8e328fd3155c95347df82b23eda3e6c15727f11f2626b921c8f8f196416982d125c51f16249840f23da130a234c50708d215d494947898cea43742eb47879d361ff43a687a126520c9a3c2c78513020cb44bf478586660cbc4d043b18cc60ec23aac17102ee06dc2a047398e721d5451b4781811631cc680825f1a211d6680683c28eaf0064011812c8eab437c39c837714551cfe092811f23d11ce68fb90de8e63072c57e441d883210743fa46ef81f61bba397c44d1e851cb608392468e4b35543e285d48e430b2c38fd0b3265d1c7682985c48e37012493246ff80920292372d00d078d1b867e286988c4f128424f8e368bff4e3c32e45fd95622b022f0c02704aa0a848f045d18b5e02e22e4c023002e081a2c7c04500e516269d292488a77159c84144e589ca14ec2c48593180916266a98237181114ee11e82311832164c60a44e589ca35dc2c98d6e89cb139429d822f0b26368a29dc593189d13968b68d9c88b3390ca54444b8c463d2a224d38f05c5110e69f85c8880b0df48ec43a3874647421dec59f25bd0ee630f847724ee0d2e355844286930804186c12505c50c266e88dab0646350a182c2cb0b3e4bbc8d34301866a0cb44d542f78a160bda12cc4fd299d00160028caf192e096465342f789ee13fc5d842f58ae62f02179c2bb129e13ac4ab42ef836e162215dc4fd243d0ade49f84fd128d0a969c2860a853b032c1124289989231343578c38849b0cdc30a878084570cdc30a808d0abe49ba111c395293d086e30b9442842b0bbc2648e8883cb0d14162813109f243e20ebc33f0c9d0756277819c83a319543298129295606fe17181b186e6503a0d6c569258506ae91f8ca2833b120c1be855b095104ee1ca851c82730ccc94841119c7e042e7c7863c81cf047c0ca40b9881e183a05ac20102560b8a04ac55929c901c60148e19071e52aa037c555176d00fe07680a280630fdc9b7402b97fe0cfc1a2890e8013010c8004005800a36a412e8d62800b097c12d8d5a80071aac0cd4001800a0b9c0388c5900de314c000802b00063ca462b81e52a610016002800380063172002c07118b200040378c53005602d4630800518b6079462b81db01cd001605a8c6100e23164004806f18a600fc5e781510056034c002819d03c6025462a8e0b0062315c1368e6e816b00ac0798c6700e23164004806f18a600fc5e78151000202e405a80d305263b6c63780610d963d6c8cd4095a19639bc7138565012901c662f802b00020a2462d828f18c20a446378fd718ce030c0ce86030b2631ac90b91ff0b0e0bd489d40098056030c06080bd0e7e000401580bd007e2f3c0ce800918c20a14a998c5d18ce1bfc088400380020a14630828118b60a1c637828318b24e0c7094001800204e462e803f179e08cc0858c588003000401f8139005603d40388c6500de314c5e781ad18b2000c36586f71dae11f47289085098e173ca8487ce80e301bc629803f089e113409d4003835a31640378c53007e2f3c0a88139005603d462e81ab01a6018403887ed0006318c2c191e70b9e131ca4e8e5b0f9d06b60d5802b018252940378c53007e2f3c0a8813918ba00ac0698d070da61b0409c8c5d035600ac7d18eb118c1042e09c8c5d000200fc5e7810b21a104e60d58001016e01bc629802b01a6030c06080bd007e2f3c0ce80f31ed6319c6378449027205446358c59242e318439691a28357000405b806f18a600ac06980c3018202f401f8bcf05ce06ac1a48c5883570b9c05b806f18a600ac069803f179e06ac62b813918ce03cc62e8151047206fc779830921721b040f181ad284231ba0d6c02b0272319c0798c5d08a23e8c635830518c104e601f8bcf0892112c6358c6f0bc604e20d5c02b018231b408581db00de00fc5e782250bc631bc225953f18ce31a417983e108fa236a09dc13b18dd042e0ed802b018200fc5e78225021645ac62e410b805603040ce8f6b0bc631ba004d383007e2f3c75795448003000401580c1033a0d42000c06f18a600ac069803f179e31840d681510002042c62c400180de314c01f8bcf000231740048f2918ae1f7c088c03f179e) (ReplayFast.packedGroup 6 0x492c35d8569065a2e444238129221647548b68b3f09d212c4852856d0ae22d048da93768e631cc448846bba49619b490a8b0d16221aec96690a51cfa442c2b685710fb62cfc5a0874d0aca450c84746bb82f60c2c35d4b11865a4b34852910b0ada15c459f926f16811aee0e582c51c3642947e290f90fb61f94228874d0ec652bc74e8f3d05021aea586d215161a48bc885856d0ae22c3c588926f8aca1f5e24c908f26ee147c81287d7077e4212932c0a10ad6065a925cabb03962402913c3451c423c0c9138e88a48f04c4a1e52278ada489ca4251838ae2460a913c16123dd487e5a381cb12791aee07186baa33b467425f5217a8fa4f6a8ead1d501421fea8acc56b22b118ae19689108c5318a431580d0a42b2a2455d8a89068a2bf2909cd2102a230e2900c66121fd47fe0e58910a3ef07cc78e51f58ab23cba8f5c0531c31479e2a586ac971f17c45c751df89224cc28b6c4c321e6125c24a820103fa00a2440c88122da2bf28edc01904a947562b484bf098a12541d5804d0335471626193c121a146de0fe8e18a36b15a42618d9d033546c69e6819497232e4457e833314d14676094919ca34706d40ca519d8cb64c528cdc75705c545b61968331136521ce3098872a03b40742a2516b839624e2820ccd30c8a41028b3c2cb0eb12c5e282910e961b2c3458b515f87fa52a28acc0a126b606641fe92b2a2af3a5497c92eaa29f028413d514d8cda3cba516c5f70bd228b2887c79d221d2e46197832d14f12dee5c18b7b1721452e8329459005145167d2865c9f470df459e4f9f9f463e7a88fc2470435446e0929390a22b087c99f51098202050a883d0c50c6d440619c910aa1e743cc17150f78252412432d94aaa1eb04a4824865b097d30ce6198593185d41be6c38c2b046e3742294c5550ae214a25f6c5ed23492fae2b0906e97d31aac31d478197da05740a98be9045a2faa0aac86b192a05543c050f38cb6130a873c12921a1439611c822d1825437e32d9048a1bb0cb463f50db814209f2765cecb1b51305e27e90f524611b1627786c50aba305a86cc6110b3a50b286bc129223652aa86ac55328ad434e8ca865720b5305e2779180979308e460b4b9380a24b9252aca5521a62f242fc8b92a1a717cc2f68b9094ab28bc52985eb14a9407e029901e86ab033c1aa4a0f8bea17ec50750898736145434b86ab211143462b484c4a19f194444c4f518c6a18dc93880c1019e11fc7a850cb8b4a076c2e350bf867643da700c5971c0142e68d383ac991301ec0408c889deb01f477a45398a7211749e150b58cc2198c5dd50b39c32130a17bd2ed28010bce17b82f2885710ac3564385894e00f41c250ad8cba4196250849f00510dbe1b790b29e53195c794504b808a01b40608ea70bc6011403680f11f1e18e2796c1011e5a050a810c5af04a2182a797c65f1e5d406e2508112a00339249a34fff810e48527afcb7917360dec5d340df81be08fc7af90329faf08dc1ef91d49f8b386c711924493cf279c4bd85e912f1279e2f685f713cd3ed602194bc9f6716449624ccf999e00027d4cfa903253ec60c9819b0aca332a7d7ce990699018601780dd02ae01827d4d16702f13e8e263893509ee24f27cfc93512ae14245c54f9b8caa19642f34f89887e477c21d4aa79f122ea430a8aa69f13184c3088a989f0b184c30894689eff17ac2ce948e83db09442d781ec8f4715c43d14f398cde3ce27bec24706513a0e19d8e8326a505de0bb8175004a03341e24f778e9a1e84193864d1c513dd60db81749ee7231430888cc9ee32b143088abc9edf13f48d54f6ba71600a42d7913c9ecf0054a4c4f638cd217c43464edd8bea46d476e4f618ae23b823c3c5710f0d3d6e22f84148dfb1d343a386fd05d93c8e3d387a50ea6200479149c38a0a14344e14bdb82a62f6a7abc24f0c193d0e09e81129e673d0c7994f4b848e49227a1c5f70bf62d0a799d2a5143d3b6631590308f0f058c2a987868df7031c9c58ed883073cc437d416583060592798c33d1e613b663428ed922113cc61a289909e5703548804f29822647a2719c33d0fd638cc78186471d393c8e91d8e9c9e3315644d24f119e0a0cf4a744f0d9c424322782c55529cd3bde0e58b6c9de733a40a58d1685170a3c1458d7a9dcf072c4d94ee1867a48ba37ed485064a36a437e8ef68eab1d542a34c97868a3c7a345c3451d11132e335848b0ade1a2c98b84ca8f3b184464b44ed89da1e723e6c19f0f990aee28582ba9dbf06f485a4edd8aaa4a3276dc67125013b5e20594829dab19a49a6416583520592769c23321a9100e20c84029d1709c47454ecd8ace4cb2761c0d52911053e0a7944e9d8305f4a234ebd8a1e419275bc56120952f461fc8bd0990301ec6404179836605e2758c0ed29a519062a686409ca703e47294eaf85a64e7a3d1c5550f453a7619693e69d23158c9634e758a9e3caa732c2d12551395635b92768bdf17d42f74e4186c24faa5c2c5731709384e304860f08c6484a706c3e71f850bbe29e82ee9c17013c7484da9834e52526d3c25b292d3676026836308620eaa6c2c1b521751b9632886590dc935de15182289aeb0d8476e4d6f9e66170220ec7f325121e9420e85269ac71664293846707fa41e23bac7751c19356e2b994189aab19f428886969aa744dc32990469a93))) (q (q (ReplayFast.packedGroup 6 0x155c4ca528da54a157494652ef83fe3862976c56902524fb487a84bf092e38da972c7eb1c42164490c52e193c215444e752df866e2a0a5d1c55317454b46572855115ad4b2619b833513d54b1e4fa86b2a07741940b7903aa5870cb41998a728d771a242fa86baa5671a2435d52ad820253e2258c5c309610e461c885c4852f43ac14b52a9813210fa953c04b009e066a93bc49d24ed4a96518855f12e14a362ad896ea36b168c8da4297844a0a5c13b4c239e8a130a1cfcb490c2a29f2035c06b2406080c1cf85a10a92308c9019477276d0a9687582a48c4318848ad516baa6a18d23e3c4fd0a16237a1cfc68300d645ac94085490f8e167c898839f234e07fc8568458a5030e5c7f752778d0a5012928c1c9258148264c5861513a112c6258865ca3ff22cc5f051cb8b1e4f442e651b79c6e168c61151b58b4a3d12748ce910b0d468e14b949aa33f11ec23980d0a32f014c7df516b994601aa8b3d27709fa2eba800c333066a26227ebc33d24a13ed630b82ab252d3e4e541832f160d3d462aa855717353cde542832f16113cce27e894a9def0e2c9b74e658c2250e2035c06b1bfa2e3c73285f11ded39960e58a1e9bfb17a42fb88e7039628823c2cb6d0be2287a1dfc785077e0cc419b8a6698d3009c00d820693cf1a242f485f713ce07245104b998abe2e625c7c8e50be2257a516c49918d128ae12c85f10bd2142c47245ef8bde28b42f78b8f145537ee24985610eaa040c2a34ddb817e4bd26b8c61f0c69162626084c30a1e15842bf4307816a46da144d1b50c7101ae16583070d0601ac2d3828909661972144c683060e0a242a48d710ace3e641ca916d0b1238c49244d718d060c1c16585a719ae11626b4c1c91353071c4914343866a26a2035c34305960c1c14486830b4e335c924861f295231e422c8639222a0dbc1108395077209bc0354cd7892619725d6c39d175a0fea624ce1927512eb602184c0962750943fe4a27975a465a183c689060e146c1a18b13043e17746b482cb05121a0c2a48639076a492486282e326be3ed4014805107f501ae2a482c100d600a4103935f05c501ae2a48019002e01ac51383fa96271a0c63c4a2786ce283e02882e286870a24341854908ee0b2c2d392490c3e52a463c84590cba445429a90ad1c6208041718fed009209f2183c3bb05130c1c144846118910a2618389350d12147414483430c2e472c589849323de3adc2b08e650c4b48947c94343860e1a2428e828905961a0c1a18221043e3124061854908aa179431c8e19016a0b021a1c5490bce335c32b85ab0b521aac7a284be85130a24183862518910a2618382890ada289c7998ee1141d0a267998689060e145c513868320aa1f943b183430d564a5c31a8cd7055603cc8b58f3d00ea15ac2b2828916260bec6ed4343860e1a2428b8a2705961a0c2a483430442087c8b58dfb0186033403a83511ae211cc31c93c926ca41ac1b7911a9ae315241d38d71201a115479b90e89bf70c1c624c68322cd0d0e7998689060e145c51386830b9e179c72891dd0cae16a42a08fc7162637f49178d9f1bf63124072834306823f5a7a2c12b2501355e2c38b7f836e151a2bcc9a90af226aa589cb850bea4932144c289074e355c39c83d90bee2c4a513d2a5144e17dc5c384ef16fd289e51484ef144d335e2f385a91f8e18d2183c3070c2e335c7998e25067a283e50791fe877f0cd43c24307860e12441df85dd27650efe18383bf233e0b2c248934709b616aca66916b025215a482484c32346014c0ca83ab040e3d147649128860f335c1838f510d06137416595129ea30b2c341928c860f335c18385e30c2e0b2c7128339299a137c80843078d120c1c8b5821f077e0b2c2a4911b0a3e3a649b582ff1c920bdc025820103361aac2b58f50860f0efc34493470cae16ac28f8307200248248b5cf3317c217dc2fd916aa4131a242a4911b26d6012c7d450e9a236066a6b8cd57051243a46b84cd799ae482416584912021482666b84e9233f0efc2a482cb233e482409191e9222a00a2904c49124121302183c6830a9243f409e91e9060e179a8cfc491025602d4912919f0d563d42183c683060e544a912d4b1097d335e34492a5244a17dc66b52a58bf617d42808a40a53b199c2a685710f594a5e3558636a51b15b42719432a513072c4a9528788aa1d62683c5731a0d1cde30a8736a503048c014527d85623cf293bc4f909de252a939c1250e7e4454856501b82da406a937c49329560e741c5924b8b4e4ea290fc5570aaa2e628dac6171c49450e8f490aca1f34194390431582020c527bbceaf277d3a162b984f52395277e88589de8937126c9984e73820604b25dbc33318fd2c461988345281a15c40b18f770ff9271e35d921e938b0804014478786621e1a4d1ce7502fa46aa37ec33725211aee35d921511022c4492589c513461bf428589208dfb271c162866d0396442c2c891af0d6a39cc2f485f70ffa1bf43ff49c78392271a4e2c88120aa48bc4d187db0fb21d349139485138a058c0e48b4096230c2c58849a395fa07244d14b11a42a0d349e74b0d865e4a42398c4130c111aee92586bb0e622c3458889210a162edc85287d90ae2489c5a04b119d0a2c425c2c57117093a1627485691d0a3e7a588c2c50ad2386c3ed874d282e3a72586c731242a) (ReplayFast.packedGroup 6 0x2fc2362c183263e17f436292f2a8ff0e2c7a2531799ea052c6925255a4aa23426fbc3d11bee2f9a252d317094950de86394a10c6914361bd850c9c5b375ca2c450d90be4bcc01593ff27864694333850d1c594e5e91387d8a72726940e28912a6d3489c57f534da69a0d1419f8afea69b2ab419e8abc98fb31f48328542814f066c05380bf1c4d4c5e19783331615334e497832d123d129653b832d150d0ec63f883b119a61ee42524d498b5a17862f0901696ef4e4c9a64ab18ce61acc6a487fe8bfb17f41a28ab116052a3e2ce85bc90e721cc5bb8615151d03ae075827697534c5c5d48bbaa63f4da419e833f155d2ea61bb837b17514c5e1bc837b1739250e30989429a2f054c68b5255839224ba90bcde118720f646f64b4196222d028bfd38f0bc245fa8f5c66124a946369cb8608a31349444964dfb882637ea8bfc659202e4e3a86bc50509f140ae60e82f6a02f10343074db1882240aa6a3d31f03fa080498b4ccd9fc63e7a61fc49123190f6e805915d0c690f460ab815119990f3e1e783d107c20f541ed8c3e82cb370c6a38db11bda33ec0b28cc49f3f169c24d4f6787ae462266ac211119d321e6438cd5000137d62d38d80893737d424d80289be742148ae905c988f169c41b43cf87a237cc1eb83cf188d37ce62183dd1be521ae00283e110d52a2e5458a9d0a0623ea6ffc02507591426284850711d13116423943721ad2f267cf83a71ece3ef409490b523d612fa1e8cbc9188a0f441e98c4a988b31141ec8dfe9f3f15a42b583a69bef052c5fa4df1a56a18d26c0c61f2952485c92446fd8abe1bf260dcbf505d2306a279c4f31f3d24d69c7901689e724d42794d618ace11026a8c60b0c1a02247d24c07989605446954bc99bee37c41ef8c4084672f248bf8c07046635825e4cd8117923542a2cc0510759513e21983a684bb352c64c825d1af5375e012801b025930d68068e590eb130be6178c3507be0f446164c35986a0f4c6eb543789720e3ca1b44f38a1213cc4ab544da272163c17250179e8a0b7a6ecc9fb026228f21aac1bd06aa405a6e9c083011210f2617cdd9185e0f646e95447a88e2d342a989b4935b2c7c2af89aca8673b5c9c5413ba0ee04ec5f553f98a1650ca9a0c1ef0b794b469a092d0a7e751dc21d4a5f8aaa297a887d10f27e5417e82f93f8a8972abc55a8a5515593fe634687dd1ff106fe0df916c8b731ed43c785b90c9212b28acd1ab239a04548ac5373a28e3042813d02726e53e8e1bc8fa2a88f157c2a889baa88b2d248e68b4ca883209415f94c501a150fe138843ca87b155c58c543983fa1122802c0a1200950de1d182dea29b3a348a6543389fa24928cec569233950b602791f0a03f506c80f5375848e52ba0d8c1b126e925f60e2897ca84b15544fd54218b1e44e49b5541d83fe4ceaa0dd0d7108e0e4c9115419a3222fcc9b2501fa6ea04a480f90d6a7d7072c9f653a7838e060a9c9c32d066629aa9a6ca7b065e2bfa973c3b3271d43ee87d85c70cb246d28dcccfb02ae312a8dad2e72725443e19a832d131d417e19a833312f920b682f882d236a46e2729c0d51ca50e8e32d83a294ab13f488745ef8bde295285fc669217d132e27a84ca9b4f03546d340af816202ba1d2c3a50fa54bb6423934ca22b211c97650f58b56445285ac56921e93b5e2b18ed68723168c1c84c8980fa3222827c65f21693b3624a8ecc9ac715346b150058aaa413a10ac67104293fe633086b88e4b19dc3924c618ac63182126c55f04992a8e1658aa28063011c0184e5380723fe2635c02f1ca51bbe24c8c6a82b7056c37747c58ac61f12057c0af200945ee0719500851f0a3c8bd51ed8ac647b2911d3a7263d47f68fe81c9244547f64de81cb11990d0e8fe834327d5505e199832d11d9503ea078a7d065e2c02a07c333065a29b2a02c1cb12354fb69f68335065a22fa9fcc991066e29629f9caa9066226429f6c8c10662243a9f5d1fd160529be8c08a6e874b211c1d253e7a7ce26d419b8a7aa7cf0ccc19a8984a6674ccc57f833113694cce19a832d134939269998e48a79f0bcc6ee53cd80a20eba9e1d3ff0c264fa20d8c1b121ad43de42390f72662412294fc1ef05b64a7c2e053c18cb63b341d153b98aaa2b9a1d1c2cd1e8a0e8c9c753af8a9a2c9a8acc37322b141862b49060972b15542ab8a3089f324fc27c8b94a75b0e548b652ef873604a487b94ab040a4bba853c273214d4b862a492e0877b08141de52e1876a4e3a5d1d2e10abe2e8a9d2cadd0abe266a9cfc50f20c54e6e1cd85cca72308d45f053839e8a4daa9bfc65b0caa1b747cd534587da179ca4593449e6f0e7402784c494eb3cdc199832d14e94b0e1f484e69f274b0c7c952fd8aaa2d625ccd2fd17310bd62b882f4a5bf196416682cf25c54186094906097332e644ec5001a0024b7c4de47858f0a17a42fb8a20a5934b244b5833312c9262e9bf898b066626fa9bfc335066e2a12799c50b1e654dce84682dea33b04a48ce534d8252435c99fc2df26630e741c5938ea65f04a45f5532d8aae155456b5329865e23ba98fc2dd05ca04949c75317a2364e3c16f53159a0e2c0a52bd31506660cb452b531595520cbc52c52a58ab24a92934d2690aba156c4da530b8aaa15644cb52fd8aba156c4e752f9867e442a8cdc2cd23354bd627e910ca54b)) (q (ReplayFast.packedGroup 6 0x26744f18a6b135d25f61bd897c930b184ca4d8985038a23ca4e7c785066a25e24baca630cce1a343ed87b50b820df48504839969e07244e7482987fa091c3074579a9ea4922105d10b15dd0606401924481d7480c8fe820b2666082c0c082cb05c625d46b489f127da0d0c70f87db0fb21e84710832d066a20a41a183bf025644b4353883901d609446fd83010af24ae45d18e0e9ad3082c0c082cb05c625d44f8806b27da0d0ca0887db0f420efc09580eb010e09446fd81c7134226ec88583211e8d27c64ba818104160b2c171812b225a44f441c83be92eb082c0c0806b27da2c5c8504973924a23160e389b6895b0df4256420b918a082c6b448c5841626d4195c1cb1189082e2ab81810c2201ac63f418183024ccc0c0910f04160cd4a7e81830bee3c9c7c387e10fb2185c3b98e2114aa428489683bf204253f42fb8335065a20a44a1940d110239a4180420b8302082c2fb910f0cda1a343ed874d12e642844ba8331058a3cc41a79431137e46bc30b856d299640c4123832b02c247bc7214975830226840e393ec92e717dc52a420b92d60cc4502418192e625d40c08e8d13e106064ba8973030217dc63f820b13e127e62908e42841717dc79387e50ec61f6c3a692030416499c9c949f1839226524bac973030217dc55e8f2712ea1f649349369288d25d64b98abd030217dc9018f2718fe1f6c3a68aff0dde0d3ca1882470c2e532c5a849738aae060430885f718fd15461238e148303154450b89f9030217a42fa8a39144a0eec97c8a32830315444b989f90cda1a343ed874d12de31fc0c08f1b140d25ce2a889f90cda285c346920313e21f943b187db0e9a499c50345518c2215442f485f5240625b64ba81c912f225b41dd91bf12e525d63c28a15077646fc50d45518e764a342af855112ce25d43368969272e1a3239dc61118fd190e32f8ff90c8643fa109c2130e752e061bc8b808a030dec28045b9822a16e263ec56518f9435e00c94389deb005c77a50cf804a49da168c5ab05a1422610190faa02f16b480b5043a19e422281dd347268938ce1968e329a7f19c469f4bc1865a2f0277ac0c52075331e663926e8a8b15148a541a7834e3bd276ec4fd1db9356e3388d5a9f6715b47d94031871600c27c2d1a30631001600a80048893009408f84489cd315846fd8731073a43ca539d043253a10648e64a63a9a63cba4a1c50708d60de41f148f986fa1702399ca63286229ca105c6a50e66082a2a2c08501121512479c8f9128623ca280c5011cd13a86342813d093a4ba266dc13d18b12e8e30b94348c431684307862128852e660678ea0963f087c18c4a978ad2049c0cd42d185a2336a27cc4f921ae13bc4a04a6b868a50324d6c0ef04f925f628091cc8e6718443098a6b14ba52bca18824724922a5a105cf270fb2199c80087331e5e2c7c1058a630c2a2b72105c345041523ae4be88ea8e672e8c4d68b99244e4e92105cf270fb21d0c3ed874d1f0e46bc228866728620b14a5782ed048e082c92487330c2a2e9a58fcb1f0c2a29ca4f8cf8513e154461238a378c2e182a486c1c7121927c64f88615146d35766008e631ab928ae7978a2b22193c662ab8f18a6b7047c16581fd22360d9c1b7935aaa1f41242588c72aa1b1724053c1950336012c0534005818a021c05e80c7019245040368004aa170ac43614ca78cd6329aa84c087000b15240418004aa0f466c112550591de26060e3898090733e9404380ea84933f4c71b8248800b00144598838a70b08cc5f045db8bb64e128aed08522ba183270ece1d02e6139a60dcc1b18794fd69fa88e909ee292a6eacb7b1ba94c761998265263a193aa81d4772a6a1832598cb2d09d62cc29ddc56527755076166941caa0307f410082d5215953fe423812922da0e741c593cda87200a2549c5570aaa2a4a853c04b214d4f1628593c4a33b1ec43a29352a22b467450f44b1874a506c88a87d305aa12c28ceca1714aa2862622c31d188a4672919d233121134369e68d0d05c5340e2858d02a9fb0cb419a8968a9f708b4176547f998e421ca3f90769e53196479454f984aa430c8cd54f783e647aaa5cc227240a52e2a58cbed29621eca5e2cbc5177553d61238832a1b30df486c4935816a0b740fe8934a9e7142c27a8916a9e307244cd54e783fe4b8a9fac50b09ea2382684cda11ae64fd41168e8f1b85302e684815118154b8e82992e2a9631d0c6a151df8256477a3ebc56507761f5aa14c19b296206524e0d4e713820cc458551e9a3d250a2a77d19f0c712ea6171856b22fe02740cd4b7b97522dea771c6611dc54cfe2878491267e1302a76c6570b5a0eac26154eb84a203aaa73c335065a26c2a72c60b0c1a16b420a54df829a00021c9c3931e8933666678cd8a9ab012409653cf8a364f3a2f0cfa50bc200a2398cd51010e3e9439880289bf737ec7a24cd7998e335aa69c64323d500fe01f843aa99f149c7078485175d53169da94a51c2d52c602680a6a94f15545804f718c221aa2377cf71295e2c1c3088afe812f15ac20780970ddd52961238161179d527e0e5895ea93b072ca4c549b8c22184c53d4cd79f4a335a5f4cbe90875526649781c71381525e23b945f872a517aa4ac55911a1523e2ad94c2a9130cb43d886a90ebe1d4c93354858ada185c869528f8ab64a3aa41c15d02a6) (q (ReplayFast.packedGroup 6 0x4efc7548ea7062633960658142999f0b2c8018e99024a047c7c893be862b1d5c14ec29d277a0c549df429d86260c4414e910880030004667825f19c9333646e837d11bd2e4e185851f172531de169940297272dec63b498d91f6071c4c641278ad2049c5c994aa995b049c1ce94aa988b0e6404e91329757155c5d54b818cae196c7bb4b138cc2156c86c4b09827a3daa3bac3790eea3dfa54bcfc907561302535c55516b9299e5898eda94c7274473d4a598ce215cc7384a258b623d7c1be8b80807f159c01f8d60942f416c8ca80b928de376c0db8ffe93ef49ec08093be8d8b155436249f19fda10fa4f3c2510a8926be24e8f429357026c54b436f86de40c24d0c36f295126761bd837916910e3e2b39017071e103413884409333196c17b49959dee516a172c0ff05ca15ac34489951c6a3fb4316882323c2262a4cac0ff05ca1a244c8d365081a02244c5450d9bea17ba172c5b10d1203fc1728477256617d418e8c451bea1432172c2e501fe15ac6fe85a72492187c31c91951ed20a547a78cad032d263e206838920f10b9634480ff1e4e1f6c3da856b0b620d3418e940b05ca07bc4c391f12492374442f93c3213d262e18e8d46930f15ac04e922c930b15ac04e922a85cb4cec172812522fd14362d8834d1ba2143498f46ef8cae3e940b6946e8d93103401446c58a9a2d5a321c37d24b648c22a2c565269e15121d1c56b108e04a49d6434f89320d3a15bc6890a160ada180c61329ed090e0b18e74837f3a8ca4286c881ff06fc34480ff13ce169c6c085a70c3e11dc31c93d90dde49220dfc68901fe16c432186c506023f8c30f85a7295249248f0902107fa091c12786ef256603fc79387db0f6a090c35286a70a0e44d4850856707463d140df46ef88ee18e49bf88ea84873c9c3ec8e210fb61d3412186ef067e385c4c546ef8a0e07244c78f611331090e79387d91c421f6c3d086ef04862684582896728191bbe56189911552058c2954301930a199c34687d91c42190c377910f06020cfca0649858cce1a343f287630fb21d0c71087db0e9a1b1412b86430dde26149898667133a038c19f898713170724a0689aa930b199c34687d91c42267434687d91c4226540e48f3913311bbe3778985131526760e489ae932b07240c1498b961226fc5888b68930b27c44b38f39143a50c45824967838e00aa377c991038e23fa362c68901fe1b1423b86ef0c3e4924a3e86391f3623ae862933a8ddf0efc333868d0fca1d8c3ec87431c421f6c3a6864312ce23ac90c93130dde038c4c285711541261619f8985130f385ca158d431dd1261679c8a7091d7190c47589678cce1a343ed92a125225412362cdf50d891bbe09c82b10ddd1b1632186670d1a1f6c3ec87b51c421b144b3905f0666262c19a833f1e72261a4b3c9670cce1a343ed87b50d8a1f943b187d91c4203fc92293130c2e0aac8f093b092cf199c34687db0f6a23ac362c6672a0a28944ce46438d1203fc2b1840f1abe52a44b38477110a39b41b983990c8639ec4e886c51309190e07f8e6d0ac6103c1b988850cce1a343ec8e211f1202fc4fb89cf01fe22147828995227e262c321499581fe103c2b185b1132927de07f840f0ac616c482f930b132a190a4b3c0ff081e52a44b38e7b13a203fc76b83c692cf03fc20794a90cce1a343ed87b512ce285c4fb8a25a59248344c54a1792ce03fc333868d0fb238844e7896701fe103ca548a8513d650c453349f7881e52a434687db0f6a184c8a6899d8c2626749068b45224226fa4cec55912d5259e07f840f2952199c34687db0f6a417c4fb88eb91d6199c34687db0f6a184c4b3920d039226724b3c55912cd27de5638a59241a27da0c0d4c5232a1d4c30b818093e3060c4dd940d132126164c291af0cae53724e8c40f0ac6357c24c914921e2416c0db89d1087e026445b844b1ead27463168f57233d273e9229485243126569e192f7203918a62b690d288e3169c2b18975081e3b5c76c9031017209440148ef50c5211c495445598ab231fa4c2c0b9069e09448324975813e0e64899496da96e2e8c8954885881e124c7f083951d6e51bc0db8e9090630dcc9a046ef8ab24a8a1a7d19520b6185c9b642439e4e1f6c3a6834f2a2252ba07fc5b112da03fc2fa85e90bee289451c83bb269a442c51940ff8b6203ac0f7896d0cce4d3479387db0fb21d3471080ff1c5e192c5ff824726660c9478c8a6281ff3c9c3ed874d0b6225b49a68f870c2e46bc35280ff2996091c37781c90b22265441989a481ff3c9c3f0872701d616c44b68975269a3e1c8d7845104ae07bc2bb80ff0392285c4428887157a2d44108861b04823b9412140ffa35e15dc8858f270fb21d0c3f087271f0e114407581ef132a20c44b789d1136a381c108861b03964d4415982eb01fe3baa4bac5b112da25d42fb896f0392285a4bac5b101d607bc4b693e712ea298c9528e8d253125d62d8898512db18444ba85e90bea17dc07589f1040207f44b689cf0b4e36049708ccd221e4e1c885834293e34b244b6497592ea35a46fd80eb03fa07bc3088f1d0cce3c9c8eb87db0fb2166c3da8e210b820dcc60e89f127da11640e38a6a9bf703ac0f786110aae298a6b4c0eb03de18442ab83bf14c525d630880eb03de49b44ba49dd8ae62772535cc1d135e27c66fd8bea935f) (ReplayFast.packedGroup 6 0x165c6f642898216294c233821709d20aac144428380d6085a01bca530eb20b5c0858ebb006e30745ee82ff00d61a5411a8216806f3aec529875905ae042c670803700d6085c11d823518f9085e0e58a22806f3aec529875905ce0b5c7848d6d196e2ffc0e9822d006e0a0c10b4c5d845a31725ffcbff1b3531f663e8d4c99c30b6c16b4a5394a60fac9e84a5399c21d6416b810b19ce3a3c7c78c1d05fe1a5466e8ced17ba01ac11884438b6a110c5294cef9bca05646774ced9bc205646764ce799c236f40ac8ce71de203c42cb8dba99c30fc4422913900ea01cc67380bf002e052c7c08d1298bb08d46b6475985ae042c18e42d785ae3c2c77983f100ea01cc05f80171f010b5e6e6815919d23bc40788c5c8217042c3ac82d71b9a05646749139260e3cb23accf0b02163bcc849875885af345c6e6410b82160b5c7d68cad87e2163a16bc31b05ad2d0e0e58b4285af32b43ac8ce119e20b5c75d8cf30b6a042c96d91fd07e23482679cd1d029633b2670cf0b195b3eb40854c7d9ad631f40a982ff1a091a566cc815919c10b5e08585cf1e1232dc6b686951b7e0b5c6cd8bff07e2477489c84db262d2ffe6f68bff02a60bfc69246959d1e4c5c67a81591bda0c6c3ac42d783a600dc11694d882173c2416b8cad0d2a406418d87591a42144c0858cf31d1e18f2679c19305c6066c2b290b7036e33cc0e592ba821732b480c8695021534862c78e70995b0c6c16b8f09195a3074812819299bb35ac0ac8cdc99e333740a58d0498fb37c46b54bdd9bda056467a42d797ba0c6c16b875918fa4c5c16d8ef11d1e35b40608dbf045a08a46cd4c7d87e231f2664c1c7258131f68e591fd0bda17e49288b448eb31d64289807500e602fc00b814085af0c6c5ee8fad05ae307463e90251e1232149608bff0bda47f435b8e930ca241f408885c485af0b5c656cef11d1e03c435b863c85af0c6c16b927928d931f663e909519e131f60ac815d17bd307660e814b02a633c260eccc902b234825ffcded02ba05640a98c3d19ea51ec6924bcd89b6051257dc1c915052b5619992948b13124c6568995005215141f481210b112ae62b49077266a434424b94289407172463980a691d7020c044843e9107220c4d088ea932352a420688eb8b4e187c60e8d6921ea26ac62448838b4e492430f85690d123604a3e8f9b207623ac31c460385e6367c70193911b81112e23a844a8007180c8f8804b009e000c44146038c06264404381dd1fde449c9db93bb1c79180e0ee90c50c0618e24cfd00b079d264644186ab19464a9c8f8488383ba09548628882921b13d4929447b8aaa2baa093c127121a267a093cab902f6319423d812714c91546325855090db19842ab82431dc61aa43fe864b0ea615462a88bfe8dcf0e5c651447b933e2bec71a8991140602842b5863308ee11ec76b912915aa1b9c979834d28fa17e46c147ed8cc61fb23e9c1ef26d5191e27585730aaa120c76d933d0ffa1e3c0a591048847198c93f432787361f4a132c6610c2a1ed439a87b11a4e108c13541279592280c197833d0c9e1d7c3ae87350e9a38840938e1504ca0ca4161864715f6058499d86b5283a08142b68c7c824f280c19e864f0eba38843af874d0e6a1ed412b8247024e4cec0f7832702c23a74325864724421ad430b856d2886434c57d8aa715c2449458684230b7d0c9e093933b048e0d3450182b1067a15945e7819515c204a416d861515d62f34a474127848e280c19e864f0eba38843af874d05620cbc2b2886d0cb60b0c32a8659064e02e40b08ae10a86151c30a856d08261ad42ff863f024e530c2ad8aea84cb3b94309832f04ca0ac45014ee7865a1fc2772c1f314053b5e7f6827c9d5b17b42ce85d69d53169c9ea4df182a605640ae8d0519ba51ec6014be38fb61f643d08e2112d92f6e33e869c91b71adc73f478197de236a3acc145028e005c05f806c8b532f8c0ac815d17b50b5ea41921284671e04119427b849e09ea00ac31d1dae3aa434a801505ae16a416a867b250e37c216bc2d50cf60b5c75680cf0eb1005600a8ea905c619646c04ed9a50e0f3a691c2b12639005600a8ed70252146216bc65d06d64ada00acea9063a0b5c00a801d025a348c7d642d785b60b5c18e8ea90cf63b5c28c912d025647a276bc31d1f5a3aa2691c4b7210533ce691814b19e53aa618e86b7286d33569a183ce917b335445e4ea38d6e0b8c32a86969d2315a48b64e71a2723c2403a8e7105c602fc2b293589bff005c6ff4315862a287a4d6cf09135a01d2738cf090335285646d81cb142939a60e38ee6897f24840e488c287ef386485983f7097d2e063298b809ccb01ac7c346bd9d921af413c4e2f85621cda6b0c20320050a76165867f053a3a640918d61200527762b889dc99b71a149c58cdb005131de3428c76935f0b4c4d74e1f8ac6103c3aa46038c0618148b74d6386e6358a276c4ed100220ea707c5a123291b9637293430b890a960ed82a49c0f048c8ef49f78d0627da4bdc8e9038e25ea225c44b0c69090e3308e6482c70cf42b8824302c63c8a6fec251005137ee2aa8a449ad31a0c9248e3118f10b868c8936506e60ff43c8429d85960b8474c829d03fa400a07ac54d2649026604c80f4999f155450c43b18cc20ec218aca1906f62852170c2cb199e0c5417085c91ac3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4832431c0f510c601bc79387e50ec61b140c0927d0eb1218e0358eab00dd1d869ef8b9518ae35640c082b10ec24cb40358f270fca1d8c79e88628ec3315c6ac93df172a06041588257012a1a9c98987610fba3c9c7b185f71ea2487c27091a69453448c906474b8aaa2822343c555155d180e050913312c6103c8ca90210c1a195c32c8651049e51bc343836704f9101e2aa8b2883d717840ee85d08303315c0c081eb10c64f7c301833d25a6356404a86a71e4e46bc7c387e50ada185c3b1902106b61514155809b040209f20f5c4070aaa315c0f58aeb00de22b45358095030202843538df91cf64bcc5148acf058a1d2c0fe8a9283d7315c20381eb00dd101e62b818114be0b943018a9b03d702540c08acf014237e42a58c570596502c84486ad1526009c0fe90d7229e436ca118e8f03d627c47f6913b080e464487a851b1a020eb2567c12520d52a6e04a86a70d8a2a343ac4a93812a060401494190c5a47823a5d14f21b6091c155874b06492a36793833d0fb61f943a6876324ca0d6c15581611efa44a252fc0952112155497e86b58396252a301c0950d6a42243018a538aaa2eea301c0950d6a3564050806f0a92152c30186ad059637e46fd85ed0bfe1a0c529820103fa450a529c68305960284835942324e5180e35a8095211215246fd85ed0bf2180c4e383b5131528a62aa8b2c93af41949be80288d6b02542a5806b0d6a1b149ef90890142103c97e843f0bea11dc4e346b5812a1ad44eb9089243d275e35a85f717291ad6035809521120b9474693b88303163462b89d70cce2a6c549818127c60cf435a87fd0e9a279ca628a5e93cf01ac8d749d78aaa2a724b1c16d094251ba43dc555157d218e2aa943c908309f413b809b13cd1d662aa93ae8303155453640958eb20604a7180ff18ae02523aec6730d4e0d1435987fd0e9a52bca528f1a83031d64985926d13ae3c142d0818129d11d664eb926d0a96420c04a806b1e4e1f6471094e91e223c148c794851cc91a6633d86968d2b33248c446878ad64d947ca85408c5f15a4094916c8c4331943108fee8c4f07bca444603975615543018bbc8c4b124c70f4603825241aa2ffcb710396258a29fc54d1a2914e69778ca28a6f19cc1a291828a6b15c491e8ba31ef514ce431940c8a6315343f987a5264d1386001924889ab124458490fc88874bcc17293fe872715cc9278eda8227195c32c81128003000466c430f80fe3faa16bc3611fdd0a7600185c6850714cc2bf41df8ce60bb49b08e8882df28a41418b8905ae0ce41a681df170e17b40b78f87053a2e2a16bcb0f14520a0c5c481df170e17b40b78b3f067a37420efc16f167e28a41418b8903be3584a5c8acf04220cfc1a68d8683bf2cfc514828317122a3419982b103be2b3c7418b0e83bf0b5c59f8a2905062e2432787611d561f74187416f99460a0c43d8b3f002a0c6c5c5806b0d1a1f647108b8902de077c864416f802a0c6c5c5806b170e185c0b7436f86360052187cf6317150c0e1a28d428507187c14142d783be2cfa144c67b1d560a22152c6b70c6d0a0e6fa8eab17160a0c03582a485830c6c2d386831d3240841b78c4d009e52f2152c683167e28a42cf93672406179c54681ef04123d02144c6b7002a1a62141ca2917162e1c2fb816f967e05bc0efc33d161d05be59f8f270fb238843ed8e9b161e15b41968b8521a6090c5ba410b8cb6194c58f40ef82160dc407784151fde480c06780c308be18848b8863881df042c07786390c02171c30f82a503be05bc1b8810b01de18e4300861f0112171c2e280530c7a1adc35586270bfe150c270868683bf042c07786390c02171c2e2805306e2187c04493e528ed05be08580ef0c7218042e385c50a7e077c32a816f2276464c31e86b705120e6c14142898b8e1714029863d0d6e07fc2a2851b28ea180a0b7c10b01de18e41b8863d0d6e18048c9808905124d3c0b7831d204d0a2671b85c681df480c86280ef0a6e3fcca2142378ae632ba101c6510cb23e149fd40ef8b42171c2d080ee828f306453240ef8406042c11b862f06e235c4871918b20fe3fcc29a8d4f23ce0a6c30b90a70b8a014c155808905823da407782d70bfe4b7c0a393fd05b60c3c144896719610a261df818303ee230446386630511051e08082df06060c74986814685af022471b428986b638e43ae8f0d241108de2d093d4821708dc0854283a3de1584249851d0505042e7f7836308a61684901915b1082124c08591ef1cba077a141c1ff0c49077e32e81df021e5152085cfef2406014c04483630b42042c9f08539050613542ff428388a63fbc8ad85a1046e210483b8fef0b4208dc420853123423fbc04485a10c1649041c9423787ce3fba085cfef0a62468408542179b06085c11f82371afd085e61082351825042e06592030b42182c10190c2808b288c19e8a12806f294c16b8037008a042c89c821718ba0fc45ff421785ae0b6c085c045006e294c3ac82d717ba4c5c17f8d9b195a3172022c03714a61d6416b823b046a0114085904b195a1a52085cd4d05fe33c2022ca53006e08d411d82d722720b6c1f88c7c806f0a0c01b8759203237a4035810b042d00de01b875902160a24078806d1de201146768bdd19ba01ac2214289850633bc6f281531a3e3cb42718de685071d6408582830512) (ReplayFast.packedGroup 6 0x382a007c1071b1a003c20b8120801f041c6c684b91b1200242518159005a504c608803329a21b2c36686f70ed20e04007835f1b163944a5f84c709b636442bb81351a15002601683d300123042090c4b91b1200b409040fd81fa12e46c481071b1a0564016850f128204862108c9902521bfa07ec1071b1a131c0b78515079a12e46c484b30946056401683f11822364c070803329a2152436586cd0daa1c143b4878b0b4a108420c8c991b16012437f8e4306d251dc0bd818b024214849258d3123de3fd40cf80fc8b4b05644a383871c1217a46ca861f128905be25c8d89020e36342518159005a00247288c111b160f4c01994d108320d7c8be86cc820f00b4083816f1f8512de2c88d8e82df17643618d8b096e05bc84385a4896f0f346c4835f094605649078fc1193200e420f83810ede1b54761868682df1b0c25984b70a1e16940b78eb68d87041c016845308fe1b0c1f68d8e8b4b05642bf85a48d87041c2ec84e9210e390a2ecc107005a38320b7cb7f27c1041e20b816f020e10a4a548582820f36243a490870ca6196c24881071702051468592870bb21a1e1f78c108bb30f346c78417094600cc13a86cb0d9a1bdc3b48381001e1f3c264857f1b2105be2518bd1097230446c4816f01ba0fb4019815900c61b2c36686f70ed20e041ae800f08aa0f0c26384db0f9e342a2d2d3031b210fe63188d7c83830f7c6c94159805a070460881591a16052c7788cde82b30704608802d0b4a337c0ac8d8f1fe23d4c6c885d907f213d22ecc02d00e916960e08c11005a3bc20e0c05d02ae057462a8cdf1b1e04040e08d910b4a136c5e6814313ee03341e483ed09e9169602e815d1b1e055c66f8c5502020b2c5e644f58b26363207ec16701fa342a26bc7cd1a610ad62cb8d8e805b0ad46c7802d080f165c6c641c18382304215ac2b509a6376c15ac02d055b034c6c642619a6214840bc8d0a84bf14848ad4105a422034e2c98d9080cb4f446c4402d81e603b40788d7d19323044203802d1da63caa016c40700ca36540788c1101da32640798d7d08ce034c05e802d079a04140848d8f04c2337c15684b90b060d84a4580510bbe176485c84d104bd0ab66c4816f87b2364a084c3e11b2504160d281a109ae36446858d8f07ae024ea248d88805b1b3436c80f1182203b464c80f31afa03040168cdf030a32a481a8da71a96095c8618d7a805b00b436686d900ca36540788c1101da32640798d7d184a18146bd8da702f62f82016c6cd0db203c460880ed193203cc6be8d8b005a0f9c6128d89083e40bc8c2809304ae096c2d88d4b285a35ea016c02d01e230440798d7d1da6363c0328d9501e204146c7878109c60602082d0c702de177c34e84f5145d00b60168d8b055a0ad2016c0d308ce03cc6be80ed193203c460880651b2a101c27484d704c2337c1f681091a161b3438c86cb0dee00b406180bd06d239448428e5d098e13448088c25026a04140068e0b1d72352a156c0651b2a135c069846701e635f40768c9901e2304420384e904c2337c36887170d96015c05f8137055a073c0bd817f211a34c2156c0f31afa101c0788c1101da326415782ad03923d22130c6d10e2e1b3436c86cb00ae2f2c0c29035237652d40e78da704c2155c1568d7b0c0a1fd409b8d8a89af06940d181a11b22361c68584d71dbd11ee8c98d30880f03c460880bf02ba31540ab8d8f19be136c88441c198aa055c26b92ad19bd01960328d8f03820ad66c884d31bb507062038d8901e635f40788c1100ae03b464c8451034a1b7c36790331b25042606180bf09b63f72032c4071b1203cc6be828701e2304402b80ed193200b403d80d307ae09d436581091b221144032410981a603cc07880ed1932101c6c48c11005a0f5c13a81c10d9a1b640ae8d7d021234c40bf8e531b4e023c0ad8d8b1af6095c66f804f0c0e17148f841098d9a1b6436584071b1203cc6be828701e2304402b80ed193200b403d80d3056a45ec3bb8d870342342c084847b083e362c29e817888f7523404842b5889e362c29e8e6084bf4d7c70541c18da61b0436686d90d9e35f41438c1100ae307c6a58ca901261c8c12f8cdf083e05ec0bf82b51b1634c40e081030dbe47242288d90880f0f9c06183611cba160c30b945c8357363c0c0c5911b2103d686590bc812b0cb4308837d10d901be3b08095035601bc04a81810d4e1b143ac9301067619cc07a82b11b720e4688f917480df0e4404a82e70ec20b9462b806e872302543b081ab8356103c35383450eba185c869860d0ada091c74481eb9e7652ba0d5c0950ec20604a53874b03ae45cc4e74095872207ac04a87610a96420c0d5847b05ca4ee21c8c09503021a1c1c8833d0a965094158908308f63d8c79a94ba8723025443d41eb812a1554574409590c63aac04a87610302095c0f5806b0a960e446fd8a530bda35a42ff41eb8ec202542a581eb0723357c65183910dce11dc63189850b4a1c7488d939883d7297c2a58d5f03021a9c0f592fd080e294c158833d1e661b0a0f5c0950ec2258c207818104ae35242a581f30d5a29ac5498ba9000607ac306862d130d2a4e0b58963081e049488d818b0fde094c8cf91bc94d71d84207818104ae02542a58bcf21e2000c28d82f31ae5297e6fd874b199e0cf42c689e690c73aac43147b78f6e)) (q (ReplayFast.packedGroup 6 0x462023c04700cf019c6c840938012024c66f40678072362c0048159005a48446c480671b1a039405283cd07e23044a6886d50f1611ba052c4d308c20f0c1b590ab0072034c05280db9aae15fa069c4d30a390296355911c80cf134c23083ed08fe0f0c855857f0ac6390484885168073002466f806701a632640c2803907da0294a5f8d90814b034c64c800919be0614052803881a7036c2168d8d02fe034a0d7cc1103570f348a3417f80ce002466f94bf09a605fc1e683f11a62304480a87cc82ff134c177410582b2201206dc06701b6134c06d80670012337c9c68e431ca2454429083f11a621f3460840db855a019c229836907da421472e8c78814b036c0334093830a00e2033c1ab0012337c0d78d3102fa024c64c8067086204146c440678012337c0338d8908ba06bc69880931932363c052801b00821054608852107ae1f32052c0671b12024c64c802d014a05ec082c00919be363c0d78d3101f605647db86f10b2e363408281bb02fd019e0498067193106be0238093193206ac2169150812712dc6c8847b096e36440048cdf030a00e46c7817f037604143788092820b1c540fc40db88b600b41f68e5100ee1be436c81fb08fd02460048cdf0366135a045c039009e00e40048cdf006a05640468ec30faa105c3668ec7011635f402986311aea170c1f3836108aa4eac2c1408b84ae014c0048cdf006a056412d8d7b23e207742e18119272a03dc5f98608807300e4023c4071b1d00e66c680390116036c0048cdf006a05641f884d309b63644685807701f21be436c8ec71f96024408d8d89082e128c0238fbe811700e46c680db0012337c01a808b07e239446c5841b01221b5c3b2810507e239446c58d8d02b2362421e91e50a4215fc6c8856f128100e66c6800919be00d40ac8c111ff636240d78ec3011a1b2c20b841b0e0a362c01c85931b220bbca498d310a423b020e0c3e91ca106be6c681c1182101de0048cdf02b2131c26d94db1a15019e0168431206e02241b18d4721c100e61f484c70012337c0ac8039297e136c6c88d0b035e4f1c72d86d11d863aec6084039879a00b401c829900cd00e66c883cd08b600b401c859308fe363201cc3cd1ca2131c0168417085210c464c829f1a1601dc01c429f8012337c0ac81af278e535c37c4299879a00b4a5f8d8f07ba363421493888303002466f80f9030a00d40ac8fb9283d024e0048cdf02fa03ec0ac8d8f01263edc60881811b1107ee0048cdf082e10b48dd8c9883f300b477784530012337c3848fa703f235f47c1829918a507e60048cdf01f6067c38481670a4200b4777819102b205a46c3829f03f2363c1b483ed0c16169c80541f982fe16442c08d908323056414d82a71afa05a46c3418186c6011c1fa91c08127002466f85971b1a05fc06e859102b6024c6c8417f833e002466f80fb1a1605fc60880dd18d6056c3848d8902ce148471e417f8012342c66f80fb02b238fc6c48fb70dda1bdc6d484c71c7505a607187828243451c64c40e187e23f7206fc3d51b250356019827480cf01dc608404f9c7e304201ccd8d18220f7426d8d8e801f38fc6c4400982b204841e6800f02fe3624033800902f6013c20b842d193200e4343808d9d8603547fb404f801e019c027800902420fb47218d8f0aca16446c89151032d013e007806702fe36240908fc1295a095c3568fed1b2618b46be8d95050e037c343400980ce003c0168009085a1bfa004c02d00120382008cb630bda2d82004cc990022013c090815902fe3624007800908ee3fbc66688e4809f040c6988121079a056476186cb0dee04046858da9098e01740078067184a30043188ea928ed004602e8009002227bc60040119b26326409083cd02b23b0c366871901aa05fc6c48039001204b40278d4b117216d40fd81f9011a00448c3406780ce06446c7406780ce05a40dd818082d3003c03384550b2205a46c840679b1605fc6c48121079a364c0c88d8f00ce0124021804f193230446a58c010b6a46120c8c00f07da0482033cd0b001e04840048067098e13246c8845707de06442748dd705e6391c1e54191982213a46c5817f1b12003c004815902f6394c64c8fc103160bcc72f91a90d39019e007812107de342c6c5817f1b1204841e6800902b23044019819100ce1b2c37b8da91ce634c2033cc1102b2019c7618c2518023bf464c419182fe36240198121079a05640bd8e531932062c6988ecb04e905fe00783e70241003e6c682b51b1a00b407083870322034c269800f09a623240d08d8906ba05fc2018c9882ff134c0bf8d3108c206dc2c34403839200248818dd702b23624a6886d30d8203940168049255e4e3c12b907b05ba3a2c77e8d7b292235f21aec15929a21b2c3828009022a231c7fd8c99009204b473980f71a62059c1ae8e76832305641c38d89001205ec7fd8c990322164c6c884d32106146a1c3c3e90243002446d812086bb1d94201416f8d9e04d67ac8d9282430484004851e8243363c004830b17b6363c0048b7c820f105c7e140fd898e13241e184611b2100260048d8f020e101a007d2ad1a1500260838d8d094600b425c84b31b12003c28780fd082e0024070cef118210026004815901c200cca6886cd0daa1da43c58381070e0d741af8d8b1b260224a3b8e090b6a36546a590130bbe) (ReplayFast.packedGroup 6 0xe46c5800f1b120d7c003800919be34c42928ec10e1e1dec397841f06ee32643e69372807b00bc0078d890072362c003844d034a02040ac803d008e326402780611822015c0b78ef880c3011c090404f81ba4dca023c02f001e362401c8d8b000e11340d280810012337c06b8185083e0414069403d8082002401e804723e61fea01ec17b005e002466f800f1b1200f401c8d8b000e11340d2808102b2304402b80dd023a3be2023c00f1b1200e46c58159008e11cc8a38c99083e24fa023c00f007200b423f856b228e110201ac107080100be0168035098e00bc60883ef1a3100be13f8007005e013c1e6800919be00b41f684551b1e364c0a785491a16011c068404f808200d42638009005a11547e3847f1d9a1462023c0391b1606cca298090808312dc0034035806a342c0208d7d008e35ec14686311b29011e01a8d0b008235f413f80870c6236541498d8703723e32020c02d050a0a041438d871af636540438faa806b002466f941f005e30440c08c9907de451a017ce5b0da202ac0078d8902b204d2007c007034a002466f8159001e01041e680471a1603e401a941f0df23bb472d8ec70e2a1b4402780ab0b22073c6c78e3f182200bc030811b055e128c6be851f0c6639fa027c007008e342c01a800919be03e402083cd0072362c22681a50102056477591c701ba35f442d8c10808f010471f8c111b260f846c784db291501060238d31010a01040d9804f0072362c003800919be05640168057005e037403186cb026e09fc7c540418012337c0ac8d0b1c7e304401780dd00c61b2c37b8040808f001c01c8d8b0012337c29287cd009d0106a0f8035898e522a007c00919be05ec0c28eb11931001e01c8d8b0012337c6c880671b1e001c2238d8d001e00d4608802f04ea1b2c37b80411b120f9c7e683611a1603f4a0f40419b22019c01c8d8b000e111c6c6844f1b2a003c6c7800919be00d4608802f04ea1b4438b86cd0ed21b2c39580b7088a00b4253835f0702105c20f83ff19321f340418d31036e3ffc068810d1af606446be817b215e49ac6a540359b22019c01c8d8b000e111c6c6800f1b1e002466f83ef1c7e362425380350376138c7ea8fc71c8e00948b08d93170601ac0a440358012337c6c784a70072362c0ac8d0b01f2451c06a8c98801f363c0848c111c7e037c6c4400780ce363c00381091822003c04981ab1931003e0338d8f000e0424608800f00ce363c06f8007806a36540458d870346019c6c78d910072362c040800919be00b40038c11005e037413a81730da20a1414587171afa3ffc03281b71932165c698826f1b1a05f40ad8ebf1b11001e01a8d950116361c0338d8f1b2200e46c5800919be00b4047800700820a141458d7d1ffe3e3c0db8d4b1a6203ec0be80471c7e364c6c485b506be1f7c1c2876f0de9001e0338d8f1b2200e46c5800919be01640038d0b023236340498c99014a3624253841901b1046602c8d0b09c6363c0048cdf28920fbc7e38d8922c2129c44f408f81ca038c04740419b2200d46ca84650116361c0d180671b1e00e46c580810012337c01686e90eee1b0438980651932020c020811902f605f40518d3104ae06dc068829b1afa0d6415c4119834600e46c580810eee1c4c0ac81690b2e023e6be86311b1901960d1800919be05640c2809302d20fe201ac08b1b0e068c0338d8f0072362c040800919be0a4c0478d890232326401a80d701260194027817380ae05ca032c00919be046464c818501ae023c6c4808b1b0e0a4c0d180671b1e364401c8d8b01020f340328c1100ae3be46358fcd1a1501961e6808f00c904660478d8900ce363c08c81af005a0f746c684351c1904660458d870526068c0338d8f0072362c040800919be04646088057005e03740b9ceb504e904660478d8900ce363c6c8802d0b2e363422b843507ea11fa052c3eb228d023e0458d870526068c0338d8f0072362c040800919be05641b984a7011e30440528059000e342c06a8c990356036420b8419205a363486883ef113d036601c8d8b06be002466f803d02b20e043b3876d0eca1bcc200811b0a4205ec0be81731a61035620f8fd0814b00e46c5808100ce363c0458d8703460a4c0478c110012337c05281ab1932035c20f80d3a9ae1b8a052c0391b1602040338d8f0116361c0d18293011e30440048cdf094e0dcc6c880a501ca035c0718d8d193235f46c983ef1c8a2f946a585cd098a2ada052c0391b1602040d18293011e30441af800919be129c01e81591df21b8c81e86f10ed63bec3898381082e107c64c8041205a03a40bd825702d23edc6be800d219a092c6bd408f80ae0f5c06e8eb501a9022e0338d8f1b2200e46c5800919be00b40de804708ae42ec6bd808b1b1200f4253835f011e304402b83d701ba035436586cd0d9e1d943b48381083e32640418fe51b2a0c3c90d819f03420982047c00919be019c6c7808b1b12129c6c880391b160564016808f1b2a03647f28c99010a107c7e880fb1a61023e6c881bd005a011c22b90bb0072185c306408b808e013c0338d8f021203740048cdf005e36440de802d008e115c85d80671b1e09d436686d9014a32640c2808f01160972052c6cd1d8e1b2c395800919be00bc0de802d08ae42ec6bd815901063afc7588fe504ae05ec6ca824b001a))) (q (q (ReplayFast.packedGroup 6 0x1674093893d0d6e1ab42a5811923d6184449893090a7639ec4618933126e058c488410d805a0464093893d0d6e23c408683330c2624ec2ce85ed23ce47aa08cc1ef024e24f435b85b10cc200b408c86ad189a05bc2a589011512041c488834d12760cb4a448e830c2216dc1558239126209f421c8c36824f16c40f38f27024e1f643f281ef1c421d8c016811902de1a2440a88131222271c79e918f00820aac15782b308a2069413b86eb0eb618742e790eb1165079e2fb802c824f3c9c3ec8e210fb61d34333802d006623c4488832d067a15448eb8931151a12fa019c3330065041620780db20b503de50c85f71e4e1f6c12187d91c42428407b86171d0a48a47c394b716aa041498f8b57059a07f40f681e7227503de50c85f71e4e1f6c12190a12042041407b9228820b223c2b685730ae22d545ab85651b6228b42a282bf0402210207bca190bee46bc98f806f143217dc79387e30f5e1f6c12190a127f251cc1658b010c221e84446888b235e4a4c1498347064211b4a51875b0c3a495c78e837508320dfc0f781f10a563b441868b5701ee1cc2016c1fb11b2049c474802d11ca0b940c087d91c421f6c0358be1020a235c546918f11a6163494841fb824e23a4082802d11ca198446e86110aae090c3ed818111aa23649728e1a830b009c9aa4127824e2f84082802d11ca198433e867f2612238446a88dd0c22155c69f88d6824f061446e8557024d061635b8e3517c1049e09388e702b33aac0834127805a239446e8611020a198463a87f3142a1e4c98690471d26238446f8ccd02b1041646c832d11ad00b601686b7020a44c4093818511c23e842e285a307b504161b985a1005a049c0c288e10cfa1adc274810500de237c2e381fb0952120437041fb97ae1e3c3d5802d024e061447086b71f422854274810503f623741b2907f0fd215b42b8935711c507ee984802c824f041403788df005a49e435b88e10d2e120c275865124ea17143c7908a820b00b408280fd11c104160169043098e041433d86e4820b00b40c28e92805b202c016812727ea142450a81051d79049e47490550fb600b4474865f1016480c83481ff040a14e445c88d31016319c46e8d49024d00b6474802d0f8e01bc46e81fb20d2234a0fdc8e90c2a443419788d6805b07ec651839708ee00b41fd41fba502147a0c2c1fb0a2a06145f041fb89d21adc03792750f1e07ec046918083f728640e588de821b187c08641f98cd624320f5c5eb0ee9073e2ad84ac837f007422441bb8ad253fa0dcc54f200d06ce00f90d6835f1684a7641ab840a539a0d1c33f246906861e68a8a833f491c326932a832313fc202837d2485061e35b900e830b0e94a0d831b05b6005498886ab1aa906060358f2682ff2d0c49c4173814a480a0b7c58f135905a66bb800682b71e3c3d0805682b313a48c0410d8b4e1adc6b8810d0c6d053e06b8ca2829308ac414824c826f0e34898413589262fac89987c5031651ba093c3a10ace3864611412199f6370c6d08c4b198a37b40c29022823b193c19982670ebd046e86d94d504f9046649c81f311e104369ec927080cb52e403240338fb60ac4019929082134bfc14441078d6e187c6468c710c6d03f6288927881b3145428780d912ae208407e81070ad24bbc094896117d63a44330895d11f6184c298832f123d041e06c851524a90416091812b29ce4e6a07ec51501b2495428a850f01b2255c2b9839b12c219841ca89470c22155c25c84b5032a058448f8e33125d03ee20b80ea81b3143c06c806b01ae03f407f88cd12a6242448d8331171e246c924824703d603ea07ec0d900d603e206cc0d701b2143c4a984e90d221f64710892b1076246a07dcc97123503e628a80e1863a4bb206fc3950ace143c28a90f702523e442e4813b23a246c48e18ccb0329036627486910a1e03647cc888507fa037448b89271ec2254206ec7d91c421f6c3d08e11123220ec49440d989d21a443ec8e210a1e037444180d90ad21f6c3da861121ee06c409481ef253e4c1484f865709262f8c4ad40dd8fb238843ed93ed048603664a089231076244a06bc39b1fdd035606a89c323f5035646889cb0a06276a069d3cb0b8d02ee3379174816f251ca4388d081574f2492e40a5a20e510a04bd3d72225024e53b833d150d02460938af6811f19d4a17408d86e63fba045c33d037d01de2428be280cf1bbc8ca40658422001a031c5c506da45aa030c963081e46f49b28097013a3e942f082530171016662286ef069d015e2429158809f52e40034047a262465c8d34041867a3992019c6130fb61f843da873504ca1c9c693826b048a00cc0c3808c807b4ea436e4039807200f462882391af100f611f823b181900e66e28c29047a359201acea5063100be7d98e01258900b61f58fee801f4c7c27f802a801303140db81130051001e00384f500820fb4020802f001e362400380391b16002466f8047006a00b464c80d7083e46ec36d86d70ade3bb409b941f00ae342c608845500ee06cc070402d807a128c020802f0072362c003844d034a0204016806109b601dc6858e5b00b2013c05d4035807a128c02080391b16003c6c4835f0012337c003844d00c6326401c8d8b089a00b403080770df21de401a406386be107c8dd9319080101867e184370d5a1adc28b4047807a) (ReplayFast.packedGroup 6 0x22604486c8805f182c7ad860e80131a1424882cb016a4ecc62385af0b5a05d4017815d027a26bc004919303d60c6478b8ec90c1907ae87585db0c1905d624893b30b5a16bc1658c47016a048c7a28e59017a0314063882517fa450416d8c6f20cd00be24893b30b5a0b2c62380b50d0a00bc00e813d09aa143c1e2915d019a43ac7648318805f12449d982cb188e02d43429145010e15244118bfd1aa2080c31884db005d05768a28cd7257902660ae89af093a04f434292c3036e07ac0fd850f1f2e02648a481748133005c04c81eb02ba1a1424e82d31f760b8a04cc13d003a05744d78685093a4b0c0fd81eb0a1e3e5c28983f307d60b4c0118f75181e14f421f936b04e602620fdc13d093a05744d78685258606dc0fd90771d4107ee09e849d02ba26bc0f580170046007434283e7076e0fac96182d31f2e07ec7dd81b7057e02660db809901a208ac127831904f2176c218860c845736147f28f750a7a18320fdc01d002e127401283bb0046336c18d936a83d7480c0128017003a008c2e1940082bb057409e8685093a0eec16981eb05b631620f5c15d027a1a1424e83bb258615b408182d3004a00740118c4d1e8a480c0f88f9713ce0ce418c81eb043107c6a4e925483d7032c067946f0b09057601281eb024651620a9cc0702a605720f6c49d05a6179463b41eb802e127409e82d3004a1a140f586fb18ee316c10c41eb893a0b4c0f590b1219d07ae18d8f6c83cf16742f68300839f386499a41b1a8fa482c13b415d82ba2fd20d7c4050c92073a026c3ad009a09f20d3cc871ece20ba0b9c37d25f6073a0b2c4f71ab50426459802c81bb144428a836e814b029445d81c911dd02960e58980800b4f740024097908e18ba042c37d06e60cbc198808511622ed4550862f13c50216196837d16b60dcc997832d066226fa041c0571c624e02031c085010e020c5fe93dd02c9015e02b80a50066016433d867d0cfe1a4c48e88fd122e15cc01682112972368c1aa87c9298d016602c815900650166019805912261adc71a80dc80b3247405284e90066155c031861700b204342358173123644bc7bf81eb07fa1eec48b8097021105ce35b817280b300cc35b80a509d24c34823863502e6245c48a8467123615cc02c40638aae00cc35b80a509d2069c233846b021a4c348238917122a299c1b9837d00c6246a0d3c557123a19bc05284e900660e4c48b8513021a069c2b686b121361fa20d3c0a50066144c8428109814a00cc28889150a2604343d189190aae24749bb93ed18ea246c16b8df2814b029406ec8bf0392243a052c0570066029435585651d2a24642b8869700560d347278dee814b420c01940978f5e15b43f4407781b2265202bc057006600b403b904301b2246c2f68fad123901de0168057006604342f9810912390166019859907261eac30b878f1caa067448940578066015c48d802d0bf217b4086891d0d6e3eb41f68d7080af00cc02b867f1fde0dcc9018915005a1adc04b80a50d2e01bc48e861709d217cc5338c05122d015e7f7837324062454019802d0d6e041c052891d00de185c2f98c05122e13ac53340338066245c48f805700b21f64710807721463c7c30b833920ba0ff40fc89191c1e03ba03bc91b00ee015c02c87db0066245c48f880f121e53cc8858e850392185c45f81af01ba180c489835704850376487891f0066245c88583410ae60b9c02c891901ba122c822929d088e329c07281a6835f00cc02b8059123e53cc0e488bf00ee1f6c3da88ed282e184c94281af048601bc48e8991122506be906802c80ef015c02c87d91c4200cc48b88fd2556243a02bc033122e247c035802b221500ce48f80331236015c03b806b0226187c48e85f1005901de03b80331946246a03bc0590fc21f0c3ed878f0066246c48f80571226203c2ab85a101ae0eec7f780d3122a4f1448e8373071a01dc25489190c924f9447e81130c2e17540164113a0ba0d3407740599e4e247a02bc0331236247c2d0805718c604342fd802c80af00cc48d85a100ae245448f9069240607fc8c6840f1e4e01dc48c40578066246c1d08fee8067247c0f38f270fb61ed408981af05ca0b2c0198c3f092241241b981ef0b7a166c9d94033806623b448a8113035e15ac48f81e71e4e1f6c3c786ad00ae04344be89d11231015e0d78113006623b448a891f03ce3c9c3ed87a10f1e203c02c89190a9e4f1402b4033922a247c01681e71e4e1f6c3da81f3266e00cc48741af822600b448f81e71e4e1f6c3da8913035e23b499c8d27021a0df48308914835f244c3088113123e079c79387d91c421f6c3da880f035e23f4487831d00560d349228d470362185c2d689150c120df41b18dc6835f244c1658177122a04a42b480b520c206bc89e41778c221ed42ad837d0b7235ba089c91f03ce3c9c3ed87b5101e22fc07f82cb0226244c07586110dfa07bc476909f03fa08047cf891c82274fb445f891f03ce3c9c3ed87a10f1e044c48a855d252223b49e28a6313462462089c91f01fe22fc0f3866723ea3f8424886850596203c30988ed188e02d489e914514c6048c09e81770225079e2f485f5123a0eec086416f8bda0ac40f98a28824f0cb48ce41198f6e193a086c10d194605fa086c921102e049c49e810d023224ec083861f05810466315802d0bda)) (q (ReplayFast.packedGroup 6 0x285206fc03b0b624acc0d4837b1dba19242fa84fd0d221f6c3da85bd01be1f943b1806f24c21a940e687d90e86121432682e501fe0274a3481d503a617d417280ff067e3e1c23481a30aee4c4c73586170ada0aac8d69021026a228a0eac23f15b5074e76e85f509fa1a443ed87e50ec61f643a1864d0c8a0b941099351140d06a606f803b05ca03dc5b98ad703522c6485f8a308353141c1728ad717364924a7a8b1881ef06a42fa80f6835300ec2d892b281ef141c1bc846b0d221f843b983e281bf01bc01d82e5013a1a2496680df16922afc59e86111f4619b4235913f1cfa2d6c3ed877d22be109206fc2e501fe03dc53d8889157a2cec33685f51dba267406f8e7d0c9212149308b4b0fb62d3435287b50e9a15945168db10b7a0afc57f81ef26ea09da07bc5b10d76295201dc03b01ee074c9a581d5257e1f6471082e503522af464b8afe835306a455f8c971601075601d80f701c30b9407f8689169603845aa932314a9074e0e980fe81ef03fc07b81d38d12038207bc03b05ca03dc2fb81d309f228cc8d987db0f1e0b942fb806f0cbe075419687b10b66460451841d585ca17dc50341d38bee01bc32f861103a606a441f87db0f620cb450441d3947a1844037837d14160cb427e9040835319ac0ea84ef20b103de01d86670d1a1f6c03780f70fb2388404e873b05ca06a407f81d309f21f943b18743269a3b8479e8f870ada0aac30b9021026a116417a883b04262b620e9c2e5269a3c7c58d41a994ba4aac54a40f785ca0cb4333868d0fb2388407b8a55263e3c7c59240f7865a4c3c58d403b835203dc11e81d3077600ea0e9c61124ae0df434492590fb21d0c78e81ef0bd201bc17285b118fe0cb4a25832d26760b0c9a88a08807708f403780f70352184401d837d03a500ee037803b15d229542fb8a008077207433386110076074e5218b2b0bee437201dc61114aa13f460b85f720aa3f143ed87d90f6a1e3c3a18643095200ec3268489090e39ac178916503a61afa11ed06101fd03de0d4861101fe027407b81fb1a220eec1b9913f150903de04e823d14fa03dc0d4423d835201bc308837d227e199c52a84fd0bee41543ed87d90f6a1e3c71087430c8612a43268a05047a0eec563423d847a15d4345423d868a1acc17682911fbe45920d4c68905ca03fc04e85b1035229ec55e8141169213f482a87d91c422bfc9a6868b281a15b45a687d716a217a4a189114835303fc83083cd013a01bc1dd81a884271d34196833b28564d4c70b81cd04260d6a0d4c0ff05ca51a40d48b9b15ae17a492c833f0fb646bc3a6856d0ae22e5c2b2908f163205849da41a985ca03fc27e90550fb61f643d08e21047a2b7c43288670bd208fc56d94b71cea4a7479c861b035250ea11fd0550fca1d8c9a68aad1f0e48bc79e86170ada0aac8108134847b13f482a87d91c4203fc33382e5067e3f1490c940d0c2e15b4810823d065a2c742b28a2d1b62151404d820104f6510211ec4fd1f8a185c81090550fb2388490c85770ada1f8c3d79473067e50343f287630fc21f0c17280ff039a4c4c1558287026a2e9445188a11e02084475641358aca2104953854481bf17d4280409d847a184c12b8689026a08fc03581810fb61ed412585690b6204a49b581ef0336170404e837321ce037c8e2424b847e06043ed87b500d608f409a85690c26095c2d8868902520b2c0e8936b2a1e543211fc135047a095c3448239863a407a07cc12901f22ae209ac0ff03021f6c3da86130cce01ac12b83bf1e5e08f411c85b101f608fc4b589b5254204d4693423f81fe06043ec8e210472184c11f89691782162c8c7423f81fe06043f287630fb61ed4035823d24fa349ca708f19026b0dcc09a423d847e08e412b823d06660cbc98a940e847b1a2412b824b01fe08f430f924909c20936a3e8f9b267508fe11f824b06664fe411f824b065e0ccc502824d047e092c03586910fb61ed412b920d077629d2126c23f00d601bc3098689049a2edc966424d847e0b2c035806f0c261a443ed8b0d04960ccc12681f324c6166c324913b15fa1f6c0378613226a2f8c5ab424d942a44d450c424b80d6092a11fc23f1bea08f2125c06f0c2631fa11fc3bb047b0b9411e866700de184c2d88a2a847b184c2d88333047a17a478e81f3222908f62d88b5b16a21e1452a423982f603fc309833700d6156207dc0fb01fe01ac30886670aae0efc79740fb8d1203ec57d898881f7185420b929b200203ec0f7865f0d521ec43b187db047a1cdc11c823f04960ac497a8a40849714b4886423f81d631cc332868d00d607aa11ec9bd12ee075c0c0899a847307245b38b070f0e06049ff422b83f600240f5420393a607245a941fb82521244a55814f20d60d8424894ab028226ac1d541eb83e205d607f91fc828305d41ce839b0a1e00242489061040607f4a3f81eb003a02f4062806d028207ec062801d02820c745f7882101fe206a0f5c203001207f40ba838b1e8a4cfc0f5831c840705d41ce838b104a4de4412906102ea0e741c58fe129d63d120fdc67d25d105d6004920f273e1aac0ba82d90406208c0fd831d076624d2101c1750a1e421c1368f8f1fc2080c23a863129c9080e28783fa83f70b6c34d417582ea07ae33e904682eb00249cf8825063a04ac97382dc82bb009c2d78251005d) (q (ReplayFast.packedGroup 6 0x204438822b0c2221e42e0907106e62fac43e407b80161a24896936b010a002c03e807b022a04a407588270c4a0cd4074818880ff02ac39a808500f601fc90181ef00b221349d1883c80b31d3402c40b38e9a02cc0d1405980b20212059c0b3030a1e843a6807d010240fc08781a9035a021403e807f03a506b603c81fd040239ec832946f20b606dc4e884610b0d06a63a6808500fa01fc0d6410f80fa1d34042807f035a020403e87a1207e1d34042807f03a606a4087865b18c20b8a087c40f0ac651bc3aa91ed021e0b8a0d4c5630d5a01e405094230c0506163d0807d010202ac2d0920303de061481f81a910a2215c70780b90542430a0d4c1ef0e9a1cd4042807b00fe0ccc13182b10351061639a808500f601fc429833304c60ac442140ab830a1d3439a808500f602ac89281a9810a01f403f906d107902ae03e80aa82f3021403e807f02f102ce00580850cbe02cc0de855b039a06a4901885906662fea0d4c07d0e6a07bc0d480ab8e9a021403f80aa839b01f43a6808500fe41a40bc41bd8e6a22ac90181ef035241a442941a9810a01ec03f833304d102ce3be80b30e9a068e042807d00fe41b443a418f86e6025a0c2c08500fa01fc3a68179a0da21fa059c08100f618448394085801602cc4158079010a07bc0c2889701be01ac16582e320920c3408a811f0302223403790ef1f4a1f640bc81cc830b07bc90140858016061444b80df013a213c059882b001601ac03c807d0102204433381810a161f6c3d0852b112a21bc6a78085110e0284301840f0c5a445a042c77d001602cc415808100f6155c8eb879d0c22090c2ce888d084e220c0424185816620ac03c85a1240641a4057cca303fe081414e92e327761882005c0af0166002a0bcd13b112102ae836884c8017002c055882a81d3209c2a9887c8167071c40840af839202ba058c6611ee102be00580ab8396201a054c4eb24e9016603e807f20d9002e005889b0396207a005c00b0636002c02c807d010201ec65980b31a81002e02c800b00fa020403d834d015202bc42e833f015502be005805901520d3403e808100f60cf4055cd45031e32d2054c07d0102213c4378861065e0d1478d87510ea61e94401852b1d12325c44a856d26ee224202cc00b00fa02a42b680590156213c4378861065e3c6c79d868a81570164054856d001601f4040807f0156068c836937b0ea2191433987a50a5e518c43440ab80fa01fc0d4884c80b3016405491930cfe01e403e807b25d6047c18d82cb189a320c8a98e371d150166054919300fa01fc02c80ab063634ca055c86f00fa01fc1a68861068a34d202cc0a9232601f403f80ab00b20d3442e833f1a69016633f8058815715b403e807f26f60cf433786730ce234d41a681bd06a20a8c6998d2f05fa02bc67f40a98152075443740a980fe02c405580a900f632940c580e925d60d3443083451b5d03a6058807f015601f49bd866f01d101660e58058816302ac05880e9a4922072059c18b25d502c605480b3031602c40bc92eb01d102c605480b30162062c05585cf00fe4bac1a68591030a36b2059c0a9015602c433e85cf00f601fc0598c9f036a0e0c64e91e309ce06162899084816705e405980e882f30cfc7aa40e990c20cf442e40b380f601fc18d8c9c8163173ca3b40ab8156002c30286b70c6e114c0c293d28157181c00586b727e2095401380ab26a902a605486050152002c03e807b0c0e02cc64780b10c0e03a435b88a523b502ce054800b01660a9414a927081d310b484040b38152181c005807d00f6164c64580b18d6e18ec9f88f4e815301f403f8d3b1902002c03e807f0b2634e4216908129663afca5680e91b4a34b469b8cd11a7a2fdc2da81571031002e129821304ba322403d808100fe32840058cb51d4a3612005c08104ba01ec109800b0496330a005d30904a6518c109825d1912096c040807b1e2e32d400584c7010201ec644817918f632fc054930d078a009471392f10b2632ea054c0a90166020403d85cf0bc60a3c64d400b842601ec040825d19123c5c65a825328c605e463d825b197e095c11f84c9197a40e465c80b1001644c492640b1991201ec04090c721060fc40c6930329be2f62005c07b010201fc650800b0162173c2f18c9b19820ba42da821d19263c3c862873d195608d47ce424b84b6092a129c21304ba096c03d8081019e322478a8cb508c6020403d825284bb4c24a318e4284b7518c109825b036e32249328e4284b7518c7bc42539986092e3578cbe847f224419e8878847b0b6c6a34213a8c61adc807806f014207343c682131146225443e88a9065a198c3f5861120d222ba109c6b700fa020429585710f4a2004109886f111a1a2c242915710c1084e03e80810a561e9c3a9807f20da07560e5880c831f1adc0c741cd80fa01fc78181cd112a074e836887c839b1e7c03e80810a5506b68368870831f063c35641a9909619cc9bd41a390de21748bb883c82bb527c5b640f7801204a428e91d481bf03dc04e82e528d200ec2d88689138e03fc17280df108e04d42b485b10d1208ac01d815d0a3a48920aec0ff0d1200ec06f82e50b6208ac4238135035a141c7de948117e63e94304860f0c2e091c7428b4b163620cc56c4135892e124c24a815d135600a206fc03b0352037c52a85f70bea) (ReplayFast.packedGroup 6 0x6c011813d00a20d841e2859f0596195c2f293d123f2015474b859f0cae0024990938327ba542202ace9705965164860936a80a30d848fc82cb0192014472c402380360d848fc82cb0032007c01180550b56414c0f083c7210a0f148058fdb1f7a412406180090ace3e2203ecf5d019a050a02ac01f00320d84165807d078a0f0c623805480fb007c06180cd08b6384a02ac305075901461b3804b80a2474a00dc04b004e0094165802106d6006c38f836d05ee0f2406180752942403433f851d079d012e02a808317320f0c26883c500fa012c18d82cb202218e47fe80090a3d03464e2936a810747e4165808323ba3b64041807d017b0c6c28e4083a3f20b2c02a84db09a20c6404183c5019e086202ac04b00fa0c6ca1083ce80970b2c7e3900b0096020c02a8221299a137c2d393b281070b2c26d84d90bba533202ad00b0106115402a8fe301a1015603e8fc72016012c16580c5027e533410f85dd0bc617949b888372276126c26e805505b60c6c10785a9007e01ac1858e0480ab0b2c1868f06809701f48058fc706362ff417d82fd00963ff43188fe7001239249a3404b81062ff403e900b1f8e0b2c0258055017a06d406a86bd0126008c2d5913b1995035622a8083017a36145fe805500fa402c18d82d10052040c9b540bd80fa020c0258bfd20163f1c05e80d505b6446c1688ec927ee15ac97840d5935e3ec205ec05500fa020c0258bfd05fa402c1078fc7059602f416d89af1e5200a426c81b3077e035205ec05500fa2ff417e900b1f8e0b2c05e84d91e52381c07b40bd81062ff403e804b04fa0efc17e82fb2016083c7e382cb01aa381c3ab810b0211015603e808300962ff417e82fb2016083c7e382cb003202f407680f300aa381c07b810904fa042e737823302aa25940e289ea81ef0c6c28f40f381e601f4041804b1f8e02f4076820f06360b6c10083bf01aa1344261851e81ab0bf419c831b20c6069c2d480d5005a00fc45d88c100d6542a079c07d010611540258fc720162ff405e80f301a20a9c94b40f3859603b417d8bfd041e0c6c07980551c0e147c185938481e7032c10090c3249103b60928192817b005c00c8bfd036a332c0b8856521d1012e0258f1720163f0c21690308127126c2cf820680972ff48058fc70596024c05e804b00923e7a025c31b1f8e024c05e8bfd135e00a4025936a817b43d480540939f8610dc8d04083a0163f1c1658083012604f475294cc812702f48058fc70596024c014871f09be3a940854093810603cc07680bf017a083c8058fc700fa0c6c165809305b646dc75294cd05f23ea48318171034e0354090921700d62ce42fc8044812702fc06080bd00fa0c6c165830d233e03ac0f8408381e603b405f80c1017a083c8058fc700fa0c6c8fc82cb043e17742f282fb05fe4dc424d88372276136426e80f7061a387413e94f9021e325490b809300d6054c041410f90d6068207bc2ff05f603b405f820f06360b6c10085a9007e01ac7138193034e0354041407d81ee043c8fc900b1f8e01f45fe81ed0596087c2ee85e5005220dc7158aa2821f47e48058fc700fa2ff40f682cb24f6137c7d78e0b05b903de8fc8c2f00ea030c1e283c31d4a01f6165906700fa0c42074d205036102de0e381c9125102d62fc85eb149d022651a837d147d021605a8e18810307f410f825122d101f626f85e480f328045248131248e15cc3268f20807f01e44a781f10cc6021401f8057125e0cf4669802d010242244a389610162025430882430ea63b9ca6187fd0aa21ee411d840480f301e40f8403f807e2584632807c807f00fc4a7807d125e00b402b88fb24fa1d7c19e813903e6184c08c854f011100fe03e892f005a015c47d927d0ebe0cf403c88d1007e258433081f30c26046486a80899a4617fc4ae82470b4e02e201fc07d0ace01e4410882d074208140ff90b3007e048c044407d925e00b402b88fb24fa1d8c3af82b1067a334c4a3861500fa2584059894f00f2234405b855f28ae047431f83908167198c7ec407d928e24bc016805711f649f43af85b1027201f42ad894e81570ccc0f3407d92c201e4468807d11f50216a4a807900dd02064978079010a015c19e806f08ee4d941fe894f081e2574040923d05e61e941dd88011e7217fa042c079129e0434497806f061638d4040805709da27444ab408192ba4c6c03fc15b05c21eac8284079904204a429c8081278201fc16f831d01ee04a4040892f104214e44b0802d2782412447d80790f7a483427085fe8103208429c8961025200b44a38611010204341bc85f926d607bc66985571cad020641085390ad243dc06c80771e6e000ca3085c918d23e94017407f81b2088a03bd0f725da0b5403b407d805a07cc4a386611c5e24ba03bc0b5209207f403b40798ec649f402b40598aea1864914400b801601643ed818100f101ee18e800680f301e4042800b00b21ff48c787db0b22415203cc0590ffa021442e92450c2e002c06f81c910fe209c2d0905d2886034c1b8924100b21f6c0058e1b09d21a2403c936f10ea1414019405981661d34388808500161a2403c807f20d205e402c883d0bee01ec0fe82011c3201f40948827038a00ca03ec1ef0e9a05e43da800b00f201f41c782e523a2492c1b98a8f103901f63a681790f421ed4005868900fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3fa44c98ad102c62b32055c005240a366a027c005020602ac1a686b70d5a043450a85ed0b9e209406a821101da013c171836f0cfa049c6388d9a824f09f413b80491f8209443968fcf0c750356002834d142a17b408180d51ad9043600292148157040c023810d142a04740bf812f0156001452d8661026221cc0938a688263040c35b8e35130504be090817f14f2047450a8b9103cd04860238102823b152c8418102821f1a5c34f867d06dd040e6518102821712142b88d63239901ee108807a820700144e340f79cde38c48e140f580d64012026d28b0099039614e8620808f3aac7f7804720d23da41a99203276e1adc077842f0d5902b62fe8532808f1adc023907d24f21a5c34f867f002a3c4c8348069869a03bc9db40478d6e1ab435b863d00d2144c288867d1cfe02b40238433226102b67e980e50866399c96a80ad240503962e285a3276101a635b86371d5603d431e901900d23094072801480d31adc31e806901cb0fcc7f740698a32061c5f04059885618ea029c0691855004e4aa81cb16c5002e08e8b5d0016042c2d0806f02062d6ca078b01143217c4a188c7f157e0e7c63180048017002c0f780128017002c2b98b550ae22d5c2b6811d16ba223c53180eb108215945168db1057d002e08e8b5d02062d6c50c85f11ec648a48d787e10fc6185c19c87c30e02408498f800b0d0a004c0f7829724062d64165936b063224949fc8115025e057c1178ed48027043c8348b58801704745ae810316b628642f891af24522c041a383450c36016412b866f00de222c5aa934b0f5a0394005805300fa3bb45ae8a191ec61f643cb87e10f861c9c2f8888b20ae03dc3c4848d091e04cc0a8820d002609140fa81ef24062d6208ec925023a15c45ab9463118904760818b5b14323aac55f821116024c7c16281de821f040c5ad810f0bda2862087c10316b6043c08e859d0d4a16ec3d987bd0e521efc06f8b5d0d6e1ab455f8a19042217547da8240823b043c55f80df16ba040c5ad859d0d6e01bc8f58611169238d44db8e7b16022c445ab410f821e3aac5ae410f82062d6c2ce85b10cd217a4085818123ae1f6c5a487b50b7a0dcc0028477232225ca085cb5914fa184c0818b5b23ee2862081c159111e2d740818b5902160c1401e410b82062d648d381ef22620dcc5ae906914fa167c32f84e11bea26dc91f81491691040e5ae80df0596042c801810305c5042e06f80050c3e43d41658683013a29f450c85f7111e0804a5485a707760ff48568b5503f22d5a081c61f05b62d749fc80df000a28642fb888f21ea040c17f810b08ce11dc94e80eb16ae049408f90f8821724945ae8a190bee18e4747810b0a36054a085c0df02130eec00241039a120eec28d40f78cd6133a031ca6f14d900f62cf803d1132001201ec59f0d0601ac3449203000a0b2c83481ff077a00f416d851b05e633ec03190ad076a15fc0148e0319f24c0c0a58d2a81e70b2c040808481db08442e786550cb651442f692151b3503560f981ef0b9e16c43308a5b15760354076865b05861964a288a8915560cb4841854b01e6091c19287530e9a200c35480b10ebe43242db8acb1e7a185c2b391e1055608b40268d9681e719bc13b82ab146e45d2076cabb03e6296c0f785cf15122aac19686b7210606c40f782e3227243942a5810d1576198471c8611159638d473440d58caa19f41b782dc817b173c19f821102d23732005c00b1cf1029600591548027002c009408380161baa03ec00b0dc5015600587e680a7002c3a0403d80a6167c34185e721ea08841da859f0bce48fc7e9905d01a600f48328e4280a7167c9018683076a178c7578fd31c6d001600d80a51d5600142c7807d1d56328c2f7868318f23aac65180050b1e01f42f78d69000a163c03e85490106076c10080530252073a029c0050b1e01f42f7868300d61524041801b021a0b2c860830b00a60b7c8358b9305fe2dec620814d1a51014e34182cb21820b6c9ad8dd4800b0b2c0028c4d05c644e40298ca30bde0152029c01b021a39a400288250d060b2c171913900362854186811f0e7e1c7c0298027043e43d495b88b30c6213742724053800a0b2c17188251342446a002cd6905960b8c626801b021a28540028209240628540bf80bd168e2a440b785fe800b00140299049236a147c18585ef1a1102f604e81cb14f10296734810c80fb006c086808300fa13cc743830a8107147428f86850922002461f84b1264101f66ee82db2371015616582dd189a0b8c03e801b021a0b2c1718c4d05ba2854004851d09e6015203ec01b021a285428f830b00ab342417f815280a7480c0254051a6420b8a025c1f10047029404e91fc80370144011801b06c247e4165805500962ff41b38a0f0051012e00d8361059647e40118051009601f41e2805506320c4c2ee831b106e014c0568fd32181014e1b083c5298242e2025c05506c247e41658c3500a6012a02ac36123f20b2c00e801700aa3d749a192b5019e030c0668b990632177462483ad07524d9c79f94ee80ab0d848fc82cb00aa01f60678b9907822f4a02ac36126e2005c00e82cb078a167c6ff8009012644b2028c01b06c247e41658051273a01f426f93b280a3195c00d836123f20b2c0288f5d268601f45cc85e50b3e005c080935d1bfe02f454b405189b6) (ReplayFast.packedGroup 6 0xe542b394090096130c24b8035130a01c40ee90f6806b159c1ca84c3092e10eca04945f081a02f47f0803504aa339407b40358ca600640f180a3017e00d2025c3950ace10ec20680b5226e04a40918249009502d6a2f8049072a159c21d9409081a02f47f086531c3207740f190f70092028c7598035816a00d205ec65b271601248e840b7872a159c7f083ed27e502d68848143092e130a054c6571331026e2b1800c80b7328c02ac0df0037006c344850d00aa016c9ff80a90ad2211c094809720d6066ca40809b1b3a3e94967860880b7015402d80a980f653c202dc6890472006a02ac68900362b1403d823900362b1403d81fb0261006e02a8689003624ac196803280ab013c283868920aa1f943b187d90e86388418e801b12123d344958e891c4a0d6c016850d08a20a1c63680e300b6147c05e861c8037072c02785070d120c7450f944d00be147c618400d801a011c054801b00aa013c05a846b169902d600686b71c6a02da054c01b16ce006c4948a1d001a1adc054900f016d02a602a804f00be17e400d80b700160dec28183e50ee21e3c3ce8e3528890156006930d003624a400d8b5f001a3aac00d8ac319ee2c1200dc00d008e006c0e589588037006c02a80a91565006e0068eab00aa006c006833d13fe298408c815915e9006e0068eab003502a6755800c812b065c9f78278803702dc0069309016e003400d804f01120154572832d0cc22b6c96886110f621adc98680a915d9006e02a83cd0036072c4834089825214540dd8497266901f678f909703390156006833f0cc202dc35b80552106403c71a854b146a02243088a0d065a34fc3d887eb148e1ff4781930d0aa2013c0ac80b52401015602a82e700fa173c07485ed04220cfc1a68d9a80fb02dc006833f00aa315c35b866102b2403c71a8bb5174a184459a86270129015600686b723ce0cfc02080ed11ed01060e5802c801b055405b800d0082015412b80e515e62ccc03e8bc72862293203ec1550082003402a8257016e03945798b33058a2d9c19f84792492187c81885a7048e38c4192813327b5015603e8055008241a4599407d82aa003405b8055008201f419e906915e6442c5df8a4d03f642fc5d98bc709fa15e203ec041016e42245b34055808202dc0728a9e8083055406f800d82aa06043f287630fb238843f087c30fb61d3403582e70cce02dc0bd80f5025e2a0442a8a711e7a01048c781a5050e038c228805500fa317c383800d03b2059c74e412f82aa060407a80b701ca02743f28763025d03d60aa81810fb2388405b906901ea07ec09a8b67177e20ec5994135816e03d409a80a1292e001209ac179016e03d40fd8155108e04d40c087d91c4205fc58e883b173d05fe05b856903021f843b987db0f6a01ac3088943009e4bb494f90f682f303d40aa80b711062da45a6818f24ad03d60bc906902fe2ccc05b815503021f6c3c787b500d6001423b8b27232203d41b98649246216f408a87d282ff05e48348b3302aa01ac0bc82cb03021f6c58e8177164d05e683480b702aa06043ed878f00d600140bf8b67001605e42b58477014246441b9904d246105fe002815503021f943b187d91c421f843e187db0e9a01ac1738667016e05ec1968f3d0082463c54680e3034a0aac30b828708a218e423a8055048e539202ac33d065a3854194864b05920b1c0b3870d0e161ea402a85d70c3905e60aa892900162c5c5a6416f8b420a740174015800a00520b4c19d212e325a0b1c4eb1ab503962d080e482ab2dac0a9c1cb007d05361bd804e829334347b2413b8cc218440588e392402395c363864b29f504be5268b33025e2a7a09cc373029104ce1a282c50e9e1d4c3ee87471006415410a83bb177d02de09980b70396232a099c9bb038e24a2097d27d16cd03fe07d93e6814b279c4ee9303038a4aea03dc2e701fe01ec58382e7143e50c45b685a7025e02945b0413196c22c1c097c1e51255049e2d380a58776360203dc2e700f60cfc0e480ff13ca169c6c083bb13bd020e30e805b8eb61ea404180a500b60baa03dc2e701fe01ec2f881c912ed01ee07f833f0b9e19b4344868d235e1f6471081c90ae227844e780eb12ee481403d412181ae001208ed167178903361be83b081870334061844a821b3ccc04e88f4820713fc03f40f98aca028420583890881029ea4c906116ca19c497690f705aa04a42b4889d0ae6040c5a98557014e07f40dd820100ee0fdc27b91b1032a406c0b08b6b0afe4ac40a89178814f040c5a9855721ee04a42b480d716de288c2528a8701f217240f380a7198e17fa081d06116ca04a42b480d716de19841d1813b094a2a1c5b586130a61013e002804e80ff15c403f404f8206013a055c6630ae202aa081c1590205013e0278ad3168a0cfc090817f0cc219cc08e810d065a2c5208ec04f15a6040c3088b7921064c2458a856313922c445c6410d809e040c8c181c9171a518c4e440ed8cc2184c56a404f942a013c07681030d6e38d40028e7b13662aec5a08afc81db040c023817f0bda013c08e8005021a2aec1a68afd1a8603b43a28b3b0206011c0bf86610d6e18443d881771102403c59e40d58c221fe2055c4850f95013e50a811d0b9e040c002812102fe16742f6810d0d6e0d3402781ef01560844555832d23d618445658e351cf6)) (q (ReplayFast.packedGroup 6 0xcaa054c01d006601ac0c087db0f6a07bc00f80f5011326a44da401f806607bc011820103fa007c03581810fb61ed407a801d056e022404fc7d91c42027400685450ada463c0e58056813b072c7b0805680e30b2c038408982f60b2c0c087db0f422224683803b00e31a140549145023e26bc0b0816d016100ce011801d01d620940c087db00d60b2c171830d037e0454038801f02ee01bc0c087db0f1e007415b84ab0c9a120441a85650d121d3404e8089039600ca04ec0110d0a4512044cee11d3a072c2b68161211e250200fc01d03021f6c0058089065a007a044c1cb122901c616582e3022a00340c087db0f1e1ed43ee806b003a197c0388611035e50540058357246d01c60c087db0f1e0adc8d592d9001501667478f0904f9007e12192d8803b007c00e804b08ee008c03880ad00b101c6025803500461a2417984771cda00348c882e5059606043ed878f00d60b8c08a91ab0016072426589d480b3016492482710771016603884772a0609c41a5843d0c0a0162038c26d2492540a00fc04b08ee00746e98e6d001a008c8c8803505ca0b2c0c087e50ec61f6c3c786890d0a0ecc1dd801f0812022404e82bd057e01c4112813f00164fe418c91ab036a04544d780d0813b00d4044868508ee0b2c04e82012056180431c409d85c6046c13b860726bd01c634282cb05560af415f813f00e20ce418c8ea72a0d01c69f5835a803f008c02582e508ee00746e983bb0d0a39b40069191006a0b2c0c087e50ec61f6c3c7843b087a027c00f807105560af477e826f05c6466c3f78115044a04f48d583190016428492f40718d563c4a00fc04b08ee00d417281810fca1d8c3f087c300d609649fc86670b3a4f142e98f3d0c2e0aac5f4401d809611dc011803505ca0b2c3448373073201c41dd8a63001a022c00f801d018a031c5fe8825044a0c5ca0c809d278a0b6c68190ed067a4fe204ec1810fb61e3c8e6800b1ec221da045c389073200d4045856b01421ab40cd80999a8e0b6c88d94232041022e04c812d279901c602583890732008c01a82e5057601c42b1840f013a357c4eb8471019d01c6006804b06e600d417281810fb61e3c8e6800b00960b941b981810fb61e3c00691cd00e20ff401a87d91c42022c30b8a268117012c23b802326ca52a401a82e507320dcc16581810fb61ed403586090c1a195c2cd8651010e43ac8a285bd03de0b8c08081c9063244044ea4071809600d400681810fb61e84708852b011625245928321039601c2070c9752159033e2b1943320ca51bc82d8a17020a40a47408651019e086418c409d84a21742045c1810fb238840358e651d3648dc30b80e080c71504006402380c616c4011406380c603dc07c80e5013a090ca33406381be03e43d0878f01fe11dc01a81810fc61ebc2d8806300de01ac08680618ad623ac030800d1ec2042c005406180c239b4045801106e6509c005406380de15ac475809d14da13f4085800d00c239b41b9806281ff001406f40f98fb6060406f40f781ca037c04e818114f6090c3ed40e581ca06043ed82cb00d6012c07b86a70d4a1a24a07866702ee2ddc07f850501f241d453a83731e3a07bc1718477022a1a3c08cce6d001903e607b940f0d1203fc28283bf01ca06043ed82cb00d605dc5bb856b0cce1e3c35380f905c60c3408a811f0d1e12ac0068481280e1c8207fc033282e4ca207cc4e1077d03960728a5681ef1a942d8804b006a037c03581810fb61ed407f90f7025207442b48a0281eb184447c40e585ce037a034c06924050386314800c81b70ddc02740b5816a2dba05ec277049e510205cc12921ce42d499a8ab917924cc418340b7890a155420e40b583962582058ce75001902b6206943f202d02260fe919a802301c41a180651d56011c5b080ad0d6e02245a58d4f002217f41a6857f257637ba056c0ad00e301c4044c0650d6e249c71a89b880e301c45b08b4b011202c436380651d562b0450d815900260c0c58140898a96420c0324071808e01965b2803b91261a244648089030201ac3ed806516c200ec00593490f3a2d2c58180b70596286c05a800d00e229fc1a480a101f21bbc6fc8dfd017101c63da81f3241a01c400940b58a9e2c340ad8a7e8077019401d8b60811302240328b608113038402d406591921a244498a1b00960224560831d244604dc032801281131a244648089269241a453f806b00de02d4888861518ca2d2a05ad069015b29fc1978b0281130c9c025403b919216c405b90f7143600d401d81ef1e4e2d2c3ed861100e23c740094011816a00ec5b2946301123aac00680b500762d942d8800b06fa02b40088a1a815b2b0435b869909d202b201dc06b007502d64bf804e80e31e8403880b4816f001402a40b582b22d9479387d91c42169c449809d01be29fc16586830cba120407993490a3625b49e78d732a020032038c5f702b22d92025c00500b500d66a99281006a3f84442857f009601c2051d2dd1c5101c61a680708097012c5e14071863a110c6e7404b8076493201ac477072a3f842b393f3006a517c04f8567072a50248b6804b01e612f2025c123059612cc38f4049892651dc75b846101b500d61ca856708761034a2f9409006a3a7c8e88049249602da01ac39528be3c2401a84b307f500d601a8567072a131492480b6806b) (q (ReplayFast.packedGroup 6 0x1044006412382d6003208ec4130019046e2bd800c822715f4006410d893e0032085c4a1001904162b2800c8203158400640ff89320032064c61102e5030e06480c281f7115480440f98b2a4b9207bc005018902e62b680b90ae63054008405580aa0724051404381e201b480c8ec500863a8a07ac379009d03ce66a804e807b3d9401e40ef88d6013a05ac16d0019000e00180b481d7000c0a940a78006029a048c003012100fe001803e81cb000c10140e1800607c206fc003028d036600185fe808b000c02240d780062632069c00312f503460018b30819f000c4e040cd80061292063c003154d031600192f2817b000c9d040b980064d8a058c003114d02be00188ac815b000c44e40a980062ec2052c00315e1028e0018b0a813f000c5ce409d80062b8204bc0031531024e0018ba0811b000c5a940898006274a042c003159102060018aea80f7000c424407180062a72035c003150d01a60018b2280cf000c53b406180062cb202dc00314c9015600189b08097000c5094049800628ea01dc003149500c600189f2805f000c51140258006291200fc00313b500762ab84ff0199006e2f5804e8007000c83480490d56007c001801d0d12502c0178f3300aa41543ed878f0096003400d803126d6045484e92890075006e00d801d005e3ccc82a87db0f42015400f80490d56502c001817b004a08040fe809f160e2db46839431007601c4562404ba0aa1f6c3d0878f00921aac00f8f6f0ae2121408a80a2805f0124355804b003e000c34490f720c204a497681bb03fa46c418e82d5203601ac0174055803a1ad40054049803e353c0068e35201e007402a87db00921e3c5a7800b0a5a29ca02ac01f201e006c012801d0d123d8ca3c90548093007c6a7800d0ae2403c00e87d91c423a6ca3884fd013900c62b28db1145a008e15f80bc800700c40118003004a007402a8ab500921f943b1927d1589015601880030046015400f801b003a1a2402d88b5166e0cbc1a2910b00264184a3c806f214a443471285710c2a185c0068ba7188a019a02dc0310046009400e8f6328621f943b181d7160d00c601180030036009400e87331549008e0118003803e000c7e985a1015e171a001c01d0062000c00e801f1e6601bc02d804b08ee06043f187af0fb61e843c7806b00c1016e00e8f93000606043ed865f00de1ec4479805b0c2a072c541405b803a072c5a74003803e053c00d804b21ee418463480032a05012600d8025003a3d8c57c401f80b601a400e801f01f620e200fc06901d6007c0c087d91c4207fc333804880ef252c0e389d880d30074025928123f9016e00e906923f9007e02580250cce05d49019069003e3d8c3ec8e2100b5007e0ba920303fe41a400d866700964a0406b825920aa388c024401b8102007c00d806900ee0074270807b01f62b7203bc0690d12492430f824c8037007c00e806900361a2401a8077023a41543ed87a1295201bc1fe840f001a4934a674081810211640408069069a007c00e93ff00361a2401a8085014252a41dd83b9249a070408e857f1bd50216006801d00f6266c57386672465020630f801f003a01a49ff8fe30036169c810860b0c12091c20980810d02021403d858922ce41543ed874d2216004470b8b2e810b007410540818b4e01a4305947d0bcd01a61658d6900ee169c341865d0902060400f8089011a01bc04285a70d0619742508fe3010201a487c40858fb238843ed87a1003a0212046cfe30b4e1a0c079865c811301dc00f8fe30b4e1a0c32e848103021f6471087db0f420074025808101e603840378085801a493429383fd233240c203bc3bb009501a61a4820101d5007e7e985a7234e492430f80d303ba4d9c02592df247e007c089403d933e013a018d405160d00be00e88470282025c2b4812900ee49342bf803123620f446274025805e009406b804a804b0094017c01d0082287a012c06f20d2009450489e909fa00f4017861518ca281a01ec02520d227a41998a04804b00f40349069004a0cb419789ea804b480c834804b00de31940428809035600949dd816e810b199c90181ff20d2197c3d887fd009101a6834804b00de25c4964896509fa00bc30a85a118c625ba01ec01d007a072450f403d807a13f482a87d91c42199c025920320d2016e0ff928100934edc07783391cde086c359403d803a197c520804b240641a40f789ed250228c42d081391fdd00ce60a800c805f023482040238b42016c6318068803f024c01e401d8046007400f80850cae196c24a8493006603ac0fe8049005d00ce01981ef011100ce01980df0302007c01187db0f6a01ac308818f0b81022604290df003d021606f801f0066184403581810fb61ed40258085003a03ac0f785bb0b36427c165865d0d061a52042c56921ee4a7ca324049810e0212019c0a5003e007401180890ad207ec441803316960124265800c8113007404480a58066007400f85b10d12008c1158f270fca1d8c054833d1e7a3e1c15586172042037c0e5804b01b2208c02580b928fe0292054c01d003e008c0198f270fb61ed40e489a511062c842ce804b012e20c487b403380d6037a00fc0df03021f7432f801f006602a4308806f21421ae2054c0330016007400f81c9139900ce00f803300d606043ed87b503de007407a80a90392) (ReplayFast.packedGroup 6 0x3600184bd0d56130400486970cf6003402c83fa801b44e40794003807e072c006808d000600240088557003a1f4407780f71ab500760538002801b038400180350012211c09493c1002a0b7a001c17301c200fc006801d20d2413c001801f00de008c2b88153004a002c081808d016e0df4025807c804b0cb47eb402381c200fc006801d20d2008c037801f023a413c01287eb0fe61e7c3c981cb001613fc294402581b201bc001832d00160554081816c8047042400e800d20d2413c001801f01d6002c0428537009a008a006c01d20d2000c00680eb001500360178663003a01bc00f85b1001a031401187b10fd61d143d587fd1e06009471c82ab01c6208c0148049013a070c07c8e89248a0c0c1579473010500a604d8091025e52249da81fd040200a2012c08d010a02e43454023803a033c196808d00660092006c02f003a007c002800d019e0cb401d811d281602340458030801b00140178663003a01bc00f87b10fe21ee4006808d08ee04bc9b280e0801b1ff4002802308ee04bc08c94a906e6003406c40238ffa02c40e4883b0112008c049403b819e0cb4941808c805f0074022801d0ab6198c00f837d005e0cb421180b30f621fcc3dc877f0ea61ff43c9800d01b252a492483fd048e109401d8e17107603bc1dd80a48077169c00282cb07761a0c32e82f3239d00362ce8bed0b7e01ec0f7883b01a6003401d402f86fa16c400e855b003e02b4017804d000a014406c815517da2c4c3dd80cf0f260674032802380460032028c3bb00224d2452c404d805e0df400f8085018a05a403294b1024e036200ec0eb003a033400f800b0cc60134001806f0fe61e94028913101b219bc2d0853501f9014633180cd0fd63c0c3d88745005e0e5c0028055010901360058663005e01ac00e80cd003e01bc0f380d92952169c0a0812e803b038400f811d019a007417380c5009a3f4c65192df236a06ac073805b02c23c94028404d809a000c031904f0006007c00e82e7018a19cc066804d00de1ec435487450ebe1d4c02a864f1c72025c033837d285608d409d405585ce031406680a31a8652bc7a580d8803b0074331904f015e018200ec0cd009a0154001806300de0072031c071001602f403780ec80ab3f4c030401d82e6007c3f987a50f261ec43cc875f0216013493e8085007e02b4046801f023a013402a84ff0a52016c031800303e60072031d1b72405015601f8011269219c42419105029615cc266404d81d600ba00fc01f009a031c40480550c2a035c030c5a11946171c03081ab00d2016a02ac01f009a031c02a80e500c3168414e85c7276e1714a21845f04bd015600f804d018e16844048055020a328c2e381ab00b702d40734055803e0392011c68501fe0b2c1009145023e02d47a1400d81fe003408d8113004500360828063001a04b40918022809b007c0b58611008b41a4001401f98ca007c022850d069a031418e8dd0808b007c00240258ad604cc71a80a1025e030c4f884410c5a4784026401f803e319400186130215007e012801f00aa018423b936501a20b84097403388ee15aca05898f1315007e23b8025003e02a407086a326ca04bc179807e803f1a94019800b017a20ec11b81c90ffa0aac00f874d0ad6028404a4033804a00c623b82f301c215ac71a80a12816263c9b2919101320ff4097837324720662012c031008a0d3406283bb01b219bc23b80e9004a026c019811311d6016c08d82bf0c46093c154402582e6036401282c501d60212012cc6500061674012810d01560202012c0ab0049016e09780332552056a018c04518ca000c1dd80d90cde1674309806701be016c018810d858a1a8435282111a86077c3a2856d0a4600ca022cc650006184c022810b81d601aa022cc6500060eec23b804511d6022c8c880e081fb04bc82e85a10c1e0a8486185ca805305840868131021600a2061c09b087d0146320800a801303f406181fb00a200240f540c381fa0144004831d203e07aa04fcc2b03ee055c7678ce880a3328c07e80c28013048400290610922002434280510256027c07040c3a0c2038204fcfbb18990146342800909220b2c0028051273d01a608e856b020a1aac03486110186000a034c56b00d2023419e8569013e05d408286ab0186000c02294a924920ff412381b90f4e1e943a9880124763852061d0891946480c7f780c304be4eda08ec1050ad615a408e817501d602de005808d0cc6059c05b41758ae2041208ec11d02e703ac051411d819a04748448002823b15ac196808d0ad2002c082804506fa00fc27f915f0f21012e01f804b0396028a025c32125ad011606c80e1020a15ac2b4811d02d60094022804b005e15c4308866f065a1fb20b7c1c9001504762f6859d020a15ac2b4816b02da0474030416d82d616740b6811d017905b633786110cc2460c79c832d0ffa002c3da8c2682d703ac046416789fe00fa08ec191007d0436086811d026104ce2a6813300fd056e089811b116d055606c80030bda00ba0a9c1cb0021053e27b8573067e067a0a3c9fd0bda2bba0a1cac70396242a0a0c7eb0f3e14d491e866f07fa52a406c404f87a6013a09fc3df009d017e02f804e827b17cc02741398bf2013a09bc3d9009d04d6281804e826713ec027400d8a860032098c547001904be207800c825b)))) (q (q (ReplayFast.packedGroup 6 0x126000801f0076012401f8017009e00bc034804d00cd013e00f801712a62414026c5ed0079012600f8001007600740268013006300bc00b8002805f19c42b98edb00571ffc014c79b285d0076026806a8037001c00ac0410002007c01d800b0022005c016800f8006191a003c007008600dc022834d10be30e2003c01f008600dc6258007003a30e2003c043006e0d32000c0070016005c00f804d002a0004016892b125a015c00788fe8003008c000800b009a005400f8029009201cc0278c3700be287c510801b1bc500a60058135009a005400f802f12d6288404184af0cde00fc88c4015803e000400b885f13ea0074015805100be310c0398049030601fc08b8be6800f013400b8007002a217c0248029005e07144bc402f803e00bc09c91fc805307244674015802a00a40248be0805f008c0008054805304f400f80230002005c01e802927fe01544844029802e0534014802b038a01240c140298b3a04f401e803f0cde005c35980490ffa1ffc88787b50f8202ec6db85bc802b005c03a801f009200a403b803100b2003e01f8014800f005c0078061003e00bc003805d00f201bc2ce801b0cee00fc8ec8eff258d00be09e801700ea19bc01f86b3007a1ff4031806d005e1ed407a91a480c3003c0008017003e01cc03089f5003a00ac028805f1885018600f80730046010409e8061029a378a030c13d007a01cc0118001002e242456e805f01b630da007c01710be003c0308a01142228e400f8663000619cc196855b01aa2942007c01710be008c000800f00d6007c02f806500e6020461b400f802e217c01180010cc6007c039800f186e017c4af890b128a000c33986110ab6015c19687f8801f036c03d400d801a003a03bc00d00ed01460068050809f0034027402f801a00ba014c00d0051001e0068006806300340184087801a0522042c00d1bb1020e006831481030034512407f801a38b203dc00d1ebd01e6006873880eb003498f4073801a0e9a038c00d15c5002e006800a80df0034518406d801a2b5a02cc00d00b101ae006894c80d300344a54067801a240a032c00d1771018e0068ae680c30034521405d801a27ea01ec03f04220cfc9228ab10ffe192c6044019801a22cc1138019004e0ebc01e405b801a002c2788010809700340058ae7029e2eba01ac00d001627ec0a78a3c802b17b42ce8724801315cc2fe40038c2e00fc02e804b02ba00340378035069a217c00180250c6a004c233816302ca2532001c00d00de198401a8673002a1ab400186370c6a13a41558467289e0184510800900b5003601a800d0d5901860e581c90a7e015c082809b1ee6530a02ec03f0096050a02dc1391bc501660b789a680ab017c61e403f8c2e00d431a85cf00aa0fb422a803f06da0da43044009801200940a6800a80ab115484283c506da1822002d2070009014e082802080a34c7c0a693fe809f002c0a680db169d000e0878002809b0564001404b820e000a024d3090005011e7258002808b3eb400140439d26000a01fce4d000500ee2898002806f19fc00140358d6e000a019c2db000900be00180290d6e011c5738611005d00c60b78970805f38d456b402982de265a012d30d0005008e00b834c802b00540024021a106000a006c003000a037400640179d56000a003c003008e2902002c0031d560d340018021004608a40038005002e4c340178023004a005c016801309ee01e2002c00321220d3400b8001185600146e381371ba1001600b834d000230ac2c18004804b005c2e7802500020d346158031268652840148dc680630094001800911b50096001930d00061fdc01085cf0452005c1a680070b9e00bca3b83e901f60fc46e48dc700a6372a010c34d0196005c012802f004200b2017cdd1041208c411a906f1ace3e3c6d94029809e372a012c0072972008e84880028043005c01b809e802f000c7558003008e000c0118003002e00049ff89f50d6e0084004931f0056053402f8c2d074e38d49d340218b9e005c00089f50056017ca5090a91865005e0018017004a000c675930700560b7c16781450296346a00bc003260e17f49ff8339022a005c0108129005601bc98f84f1213a120c3c6879f0f2e19e40148dab03962aa42b9831f06460c246ef8bd5251e062c0c6812305de4f8421f934c8053000c012c01d0047424442f4017802e00864b38182802f000c4fa947d000e021c08a93070bfa4ffc0928129005635748f8806f263e13c488281ef218a08f42418795184a1c0c02e806d02be376c078898f03960ba46da8abd046a0322002cdcb027e3742000d44d0006451c002834d002a163c690913900e601d442280090cfa005c06080bf02e20b8c32d827d03d200046428c91006e22ea000c02b263e060c9f481170001003600186ab021e000c355800d0c7a1a5c3298bad1cc6008a006c003001a011c35586970ca21a7c08085670012010c00a847508fa27e4726802118d200947b48e12804b000c35586970cfe19eca64856923fd003600180090d561a5c32a86530d3e003425d801505c60444a45802380061aac34b867b001218d42318d00803b4ffc2f689f4801b12f43a484c122c6003400e80030e360404004801505b6411c13e86510c6227e4304401f808e000a006c4bd001a007600186ab0d3d003600682db0981) (ReplayFast.packedGroup 4 0x16000803f000a00b40048035004a001c02780108013000400f8005005a00fc2f6802500d2254c003c4eb005d0016000801f002e00340128015000a17b40a3804900c500160008007000a009400b8019004651b490e8157002e33d40048cfc8033001c00a8019045e37dc0198c0a80330004012801902a2343a00cc01728da055c671400d800200fc0038025002a0034108803f248a0cfc3ff874702a20baa00ac0410002009401f800d8016191c00840058002007c0128017007e00149059205044e51ac02380270072005404340078002007c00384e9008a005c00d8023004a011c0108019240a003410b4035802e002c035803d00cd008600b802d09fe00d200dc017069a001c2748045002e482c00d800d8002007c0068017000e13a40228025004200b47a6800f0bda306c48284eb00cd008627b84ff00b60cfc038401b8002001c2748045002e482c0068bf11826009400d84f709fe004c042821100e1006e000800709d201140168c3d002e482c6098231180600840198bdf004a164461d8283202a2fe4029817d117900360008017000e008c00685911876009490e400f802e24b419f890a800f007c00080070076006c026800b001e0042026c1cb0035012600f800f802e003a00dc007003600c6000801f0076012400580310021)) (q (ReplayFast.packedGroup 3 0x1c27484ff09d60114012800b80260044027802c8013005c0058009003e2422004c01f00120002005c00d003e24ac00f800b0ce6001c00a804509d2254c2b9802b2555005600f800b0ce6001c00a803f248a254c3ff84eb0ae600a200ac01f12bd002e0128000800f000400f8017000e01a4012804a800f001c00585cf03960072003c007005a01ac2f68034800700540e58002802b0004001802500160124008400380060114274803100590036000801f002e0026012804b00020094002c04902a5000e0008005000600940098049000f072c0054003805a007c0008005004a004c03584eb000e00c400180370085) (q (ReplayFast.packedGroup 1 0x400185cf004a054c00540038002009400380050006000400483f10089002600080031e12009400480070026003c03e9099128a4b2c34a400d8002) (ReplayFast.packedGroup 0 0x3800d000600fc00085731db61ffc3cd808e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31409 : (runProg 6 (evenMask 217) (s31409,get4 s31409 0) p31409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h112 h116 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31409 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z907 90),(R Z5097 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1893,(R Z6796 u28 28),Z1893,Z1893⟩,⟨(R u117 Z2757 117),(R Z7846 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4400 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5239 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6920,Z2083,Z2083⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z415 65),(R Z4801 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R (R Z5511 u93 93) u96 96),Z1376,Z1376⟩,⟨Z2256,Z7203,Z2256,Z2256⟩,Z3437⟩,⟨⟨(R u16 Z656 16),(R Z4924 u96 96),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1734,Z5667,Z1734,Z1734⟩,⟨(R Z2449 u112 112),Z7584,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4044 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R Z5122 u84 84) u96 96),Z961,Z961⟩,⟨Z1937,Z6830,Z1937,Z1937⟩,(R u120 (R u117 Z2854 117) 120)⟩,⟨⟨Z293,Z4521,Z293,Z293⟩,⟨(R u71 Z1171 71),Z5287,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6976,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 Z3188 62)⟩,⟨⟨Z473,(R (R Z4826 u76 76) u96 96),Z473,Z473⟩,⟨Z1450,(R Z5537 u93 93),Z1450,Z1450⟩,⟨Z2295,Z7261,Z2295,Z2295⟩,Z3503⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4966 u93 93) u96 96),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1755,Z5723,Z1755,Z1755⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7628 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4140 u84 84) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z992 u28 28),(R Z5151 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1975 u118 118),Z6859,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4738 u76 76) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5434 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2186 u122 122),(R Z7025 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3326⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4850 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u63 Z1562 63),(R Z5590 u96 96),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2342 u125 125),(R Z7356 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3550⟩,⟨⟨(R u16 Z761 16),(R Z4989 u96 96),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R u99 Z1808 99),Z5791,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2586,Z7727,Z2586,Z2586⟩,Z3787⟩⟩,⟨⟨⟨Z162,(R Z4319 u96 96),Z162,Z162⟩,⟨Z1090,Z5214,Z1090,Z1090⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6892,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z341 7),(R (R Z4759 u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5462,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u99 Z2232 99),Z7098,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3382⟩,⟨⟨Z599,(R Z4892 u76 76),Z599,Z599⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5619 u96 96),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u126 Z2380 126),Z7518,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3616⟩,⟨⟨(R u65 Z847 65),Z5030,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,Z6742,Z1838,Z1838⟩,⟨Z2657,Z7772,Z2657,Z2657⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3976 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z5105 u84 84) u93 93),Z917,Z917⟩,⟨(R u117 Z1900 117),Z6803,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4428 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5247,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),Z6926,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3071⟩,⟨⟨(R u65 Z424 65),(R Z4807 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R (R Z5516 u93 93) u96 96),Z1384,Z1384⟩,⟨(R u48 Z2260 48),(R Z7213 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3445⟩,⟨⟨Z677,Z4931,Z677,Z677⟩,⟨Z1739,Z5675,Z1739,Z1739⟩,⟨(R Z2453 u127 127),(R Z7589 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3694⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4068 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5129 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1951,Z6838,Z1951,Z1951⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z302 7),Z4559,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1177,(R (R Z5418 u93 93) u96 96),Z1177,Z1177⟩,⟨Z2157,Z6983,Z2157,Z2157⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u90 Z485 90),(R (R Z4830 u76 76) u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1471 u61 61),(R Z5545 u93 93),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2318 u61 61),Z7268,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3515⟩,⟨⟨(R u7 Z719 7),(R Z4970 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,Z5741,Z1760,Z1760⟩,⟨(R u121 Z2547 121),(R Z7641 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4184 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5160 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z6878,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z326 71),(R Z4742 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1254 57),(R Z5441 u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2196,Z7044,Z2196,Z2196⟩,Z3341⟩,⟨⟨(R Z545 u67 67),(R Z4859 u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1574,(R Z5598 u96 96),Z1574,Z1574⟩,⟨(R Z2347 u125 125),Z7490,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3579⟩,⟨⟨(R u48 (R u16 Z774 16) 48),Z4997,(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5855,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7735 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3800⟩⟩,⟨⟨⟨Z166,Z4339,Z166,Z166⟩,⟨Z1101,(R Z5223 u93 93),Z1101,Z1101⟩,⟨(R u48 Z2035 48),Z6897,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z4766 u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,Z5468,Z1358,Z1358⟩,⟨Z2242,(R Z7128 u28 28),Z2242,Z2242⟩,Z3388⟩,⟨⟨Z625,(R (R Z4907 u84 84) u93 93),Z625,Z625⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5627 u96 96),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u126 Z2393 126),(R (R Z7529 u28 28) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3633⟩,⟨⟨(R u65 Z854 65),(R (R Z5059 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1846 99),Z6750,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2668,(R Z7789 u116 116),Z2668,Z2668⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3999 u76 76) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R (R Z5110 u84 84) u93 93),Z926,Z926⟩,⟨(R u117 Z1911 117),(R Z6808 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u62 Z2789 62)⟩,⟨⟨Z269,(R Z4435 u96 96),Z269,Z269⟩,⟨(R u7 Z1148 7),Z5256,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z6950,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4814 u76 76) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z5524 u93 93),Z1389,Z1389⟩,⟨Z2271,Z7227,Z2271,Z2271⟩,Z3452⟩,⟨⟨Z696,(R Z4953 u96 96),Z696,Z696⟩,⟨Z1744,Z5696,Z1744,Z1744⟩,⟨(R u48 (R u16 Z2461 16) 48),(R Z7594 u28 28),(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4079,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,(R Z5138 u84 84),Z974,Z974⟩,⟨Z1957,(R Z6844 u28 28),Z1957,Z1957⟩,(R u120 Z2914 120)⟩,⟨⟨(R u7 Z309 7),Z4632,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1193,(R Z5422 u93 93),Z1193,Z1193⟩,⟨Z2164,(R Z6992 u28 28),Z2164,Z2164⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z503,(R Z4838 u76 76),Z503,Z503⟩,⟨(R u62 Z1510 62),(R Z5557 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2323,(R Z7322 u28 28),Z2323,Z2323⟩,Z3524⟩,⟨⟨(R u7 Z725 7),(R Z4977 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1764,Z5759,Z1764,Z1764⟩,⟨Z2560,(R Z7683 u116 116),Z2560,Z2560⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1056 117),(R Z5178 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),(R Z6883 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4749 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1276 121),Z5446,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 Z2217 99),Z7056,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3355⟩,⟨⟨(R u16 Z551 16),(R Z4868 u76 76),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5603 u96 96),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2356 62),Z7497,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3595⟩,⟨⟨Z811,Z5007,Z811,Z811⟩,⟨Z1830,Z6715,Z1830,Z1830⟩,⟨Z2620,(R (R Z7739 u28 28) u116 116),Z2620,Z2620⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4379 u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1108,(R Z5227 u93 93),Z1108,Z1108⟩,⟨Z2057,Z6901,Z2057,Z2057⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z367 71),(R Z4772 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),Z5479,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2246,Z7141,Z2246,Z2246⟩,Z3415⟩,⟨⟨(R Z646 u93 93),(R Z4911 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5645 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7561,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3653⟩,⟨⟨Z868,(R Z5067 u84 84),Z868,Z868⟩,⟨(R u99 Z1853 99),Z6755,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2675,Z7808,Z2675,Z2675⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4027 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R Z5117 u84 84) u96 96),Z940,Z940⟩,⟨Z1925,Z6815,Z1925,Z1925⟩,(R u63 Z2842 63)⟩,⟨⟨Z289,(R Z4451 u96 96),Z289,Z289⟩,⟨(R u71 Z1163 71),Z5266,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),(R Z6961 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R Z461 u26 26),(R (R Z4818 u76 76) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1393,(R Z5532 u93 93),Z1393,Z1393⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7253 u28 28),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3489⟩,⟨⟨(R Z703 u94 94),Z4958,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1751,Z5711,Z1751,Z1751⟩,⟨(R (R u48 Z2475 48) u64 64),Z7601,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4124 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R Z5143 u84 84),Z982,Z982⟩,⟨Z1968,Z6852,Z1968,Z1968⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨⟨(R u7 Z316 7),(R (R Z4733 u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1206 u56 56),(R Z5429 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2177,Z7010,Z2177,Z2177⟩,Z3319⟩,⟨⟨Z518,(R Z4843 u76 76),Z518,Z518⟩,⟨Z1553,(R Z5575 u93 93),Z1553,Z1553⟩,⟨Z2332,Z7338,Z2332,Z2332⟩,Z3545⟩,⟨⟨(R u71 Z748 71),(R Z4982 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1797 99),Z5774,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2581,(R (R Z7695 u28 28) u116 116),Z2581,Z2581⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5209 u96 96),Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z6888,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1322 90),Z5455,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u99 Z2223 99),Z7083,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3373⟩,⟨⟨(R u16 Z559 16),(R Z4877 u76 76),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u16 Z1614 16),(R Z5611 u96 96),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7508,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3611⟩,⟨⟨(R u1 Z828 1),Z5015,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1834,Z6725,Z1834,Z1834⟩,⟨(R u99 Z2651 99),(R (R Z7761 u28 28) u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3858⟩⟩,⟨⟨⟨Z194,(R Z4387 u93 93),Z194,Z194⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5235 u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2069,Z6909,Z2069,Z2069⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z389 1),(R Z4778 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,Z5494,Z1370,Z1370⟩,⟨Z2252,Z7158,Z2252,Z2252⟩,Z3424⟩,⟨⟨(R Z651 u93 93),(R Z4916 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1724,Z5658,Z1724,Z1724⟩,⟨(R u63 Z2413 63),(R Z7566 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3663⟩,⟨⟨(R Z888 u26 26),(R Z5091 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1862,Z6770,Z1862,Z1862⟩,⟨Z2682,Z7814,Z2682,Z2682⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z908 90),(R Z5100 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1894 u53 53),Z6797,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2758 117),(R Z7849 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5241 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z6922 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z418 65),(R Z4803 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,(R (R Z5512 u93 93) u96 96),Z1377,Z1377⟩,⟨Z2257,Z7204,Z2257,Z2257⟩,Z3439⟩,⟨⟨Z657,Z4925,Z657,Z657⟩,⟨Z1735,Z5670,Z1735,Z1735⟩,⟨(R (R Z2450 u112 112) u127 127),Z7585,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4052 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5125 u84 84) u96 96),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1942,Z6835,Z1942,Z1942⟩,(R u120 (R u117 Z2855 117) 120)⟩,⟨⟨Z294,Z4523,Z294,Z294⟩,⟨(R u71 Z1172 71),Z5290,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z6978,Z2136,Z2136⟩,(R u62 Z3191 62)⟩,⟨⟨(R u90 Z476 90),(R (R Z4827 u76 76) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1461,(R Z5540 u93 93),Z1461,Z1461⟩,⟨Z2308,Z7262,Z2308,Z2308⟩,Z3505⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4967 u93 93),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1756,Z5726,Z1756,Z1756⟩,⟨(R u121 Z2541 121),(R Z7630 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4151 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z994 u28 28),(R Z5152 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1976 u118 118),(R Z6861 u116 116),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z322 71),(R Z4739 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R Z5435 u96 96),Z1235,Z1235⟩,⟨(R Z2187 u122 122),Z7026,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3333⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4853 u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u63 Z1563 63),(R Z5592 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2344 u125 125),(R (R Z7360 u28 28) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3572⟩,⟨⟨(R u48 (R u16 Z768 16) 48),Z4992,(R u48 (R u16 Z768 16) 48),(R u48 (R u16 Z768 16) 48)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5794,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2596,(R Z7728 u116 116),Z2596,Z2596⟩,Z3789⟩⟩,⟨⟨⟨Z163,(R Z4320 u96 96),Z163,Z163⟩,⟨Z1097,Z5216,Z1097,Z1097⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6893,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4760 u76 76) u84 84),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5464,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u99 Z2233 99),(R Z7105 u116 116),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3384⟩,⟨⟨Z609,(R Z4896 u76 76),Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z5620 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2382 126),(R Z7520 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3619⟩,⟨⟨(R u65 Z849 65),Z5031,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u35 35),Z6744,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u99 Z2658 99),(R Z7774 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3980 u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z919,(R (R Z5106 u84 84) u93 93),Z919,Z919⟩,⟨Z1902,(R Z6804 u116 116),Z1902,Z1902⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨Z247,(R Z4429 u96 96),Z247,Z247⟩,⟨(R u7 Z1143 7),Z5248,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z6927,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4808 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,(R (R Z5519 u93 93) u96 96),Z1385,Z1385⟩,⟨(R u48 Z2261 48),(R Z7217 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3446⟩,⟨⟨Z683,Z4932,Z683,Z683⟩,⟨Z1740,Z5678,Z1740,Z1740⟩,⟨(R u48 Z2455 48),(R Z7591 u28 28),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3696⟩⟩,⟨⟨⟨Z35,(R Z4071 u96 96),Z35,Z35⟩,⟨(R Z969 u67 67),(R Z5132 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1952,(R Z6839 u28 28),Z1952,Z1952⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z305 7),Z4567,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R Z5419 u93 93),Z1182,Z1182⟩,⟨Z2159,Z6986,Z2159,Z2159⟩,(R u126 Z3202 126)⟩,⟨⟨(R u90 Z486 90),(R (R Z4832 u76 76) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1473 u61 61),(R Z5546 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2319 u61 61),(R Z7288 u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3517⟩,⟨⟨(R u7 Z720 7),(R Z4971 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,Z5745,Z1761,Z1761⟩,⟨(R u121 Z2548 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4195,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u53 53),(R Z5163 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1987 7),(R Z6879 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z330 71),(R Z4743 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5443,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2210 u35 35),Z7049,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3351⟩,⟨⟨(R u16 Z547 16),(R Z4862 u76 76),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5599 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2348,(R Z7491 u28 28),Z2348,Z2348⟩,Z3589⟩,⟨⟨(R u48 (R u16 Z777 16) 48),Z5000,(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6409 u28 28),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7736 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3823⟩⟩,⟨⟨⟨Z180,Z4348,Z180,Z180⟩,⟨Z1102,(R Z5224 u93 93),Z1102,Z1102⟩,⟨(R u48 Z2041 48),Z6898,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z363 71),(R Z4769 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1362 u28 28),Z5471,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u48 Z2243 48),(R (R Z7135 u28 28) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3390⟩,⟨⟨Z629,(R (R Z4908 u84 84) u96 96),Z629,Z629⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5630 u96 96),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u126 Z2394 126),Z7535,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3635⟩,⟨⟨(R u65 Z856 65),(R (R Z5060 u84 84) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1848 99),Z6751,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2669,Z7791,Z2669,Z2669⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4001 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R (R Z5113 u84 84) u93 93),Z932,Z932⟩,⟨(R u117 Z1914 117),Z6809,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u62 Z2790 62)⟩,⟨⟨Z270,(R Z4436 u96 96),Z270,Z270⟩,⟨(R u7 Z1149 7),Z5258,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z6953,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3107⟩,⟨⟨Z436,(R (R Z4815 u76 76) u93 93),Z436,Z436⟩,⟨Z1390,(R Z5526 u93 93),Z1390,Z1390⟩,⟨Z2276,Z7239,Z2276,Z2276⟩,Z3469⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4954,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1746,Z5700,Z1746,Z1746⟩,⟨(R u48 (R u16 Z2463 16) 48),(R (R Z7595 u28 28) u116 116),(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R Z5139 u84 84),Z976,Z976⟩,⟨Z1961,(R Z6845 u28 28),Z1961,Z1961⟩,(R u120 Z2924 120)⟩,⟨⟨(R u7 Z310 7),Z4644,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1199,(R Z5423 u93 93),Z1199,Z1199⟩,⟨Z2166,(R Z6995 u28 28),Z2166,Z2166⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z514,(R Z4839 u76 76),Z514,Z514⟩,⟨(R u62 Z1515 62),(R Z5560 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2325,(R Z7333 u28 28),Z2325,Z2325⟩,Z3525⟩,⟨⟨(R u71 Z742 71),(R Z4979 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1793 99),Z5762,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2572,(R Z7688 u28 28),Z2572,Z2572⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4215,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1062 117),(R Z5181 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2007 71),Z6884,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z334,(R (R Z4751 u76 76) u84 84),Z334,Z334⟩,⟨(R u121 Z1277 121),Z5449,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2220 99),Z7059,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3357⟩,⟨⟨(R u16 Z553 16),(R Z4870 u76 76),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5606 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2358 62),Z7498,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3596⟩,⟨⟨(R u1 Z814 1),Z5010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z6717,Z1831,Z1831⟩,⟨(R Z2634 u35 35),(R Z7743 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4380 u93 93),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1114,(R Z5229 u93 93),Z1114,Z1114⟩,⟨(R u120 Z2059 120),Z6903,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z370 71),(R Z4773 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1366 u28 28),Z5482,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u48 Z2247 48),Z7142,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3417⟩,⟨⟨Z647,(R Z4912 u84 84),Z647,Z647⟩,⟨Z1712,Z5653,Z1712,Z1712⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7562 u116 116),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3656⟩,⟨⟨Z877,(R Z5071 u84 84),Z877,Z877⟩,⟨Z1855,Z6760,Z1855,Z1855⟩,⟨Z2676,(R Z7810 u116 116),Z2676,Z2676⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4028 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R (R Z5118 u84 84) u96 96),Z942,Z942⟩,⟨Z1928,(R Z6816 u116 116),Z1928,Z1928⟩,(R u63 Z2843 63)⟩,⟨⟨Z290,(R Z4463 u96 96),Z290,Z290⟩,⟨(R u71 Z1165 71),Z5269,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z6965,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3120 u122 122)⟩,⟨⟨Z462,(R (R Z4820 u76 76) u93 93),Z462,Z462⟩,⟨(R u90 Z1424 90),(R Z5533 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7255 u28 28) u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3498⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4960,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1752,Z5712,Z1752,Z1752⟩,⟨Z2507,(R Z7603 u116 116),Z2507,Z2507⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4131 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R Z5146 u84 84),Z983,Z983⟩,⟨(R Z1971 u118 118),Z6853,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u120 (R Z2928 u118 118) 120)⟩,⟨⟨(R u7 Z317 7),(R Z4734 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),(R Z5431 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2180,Z7022,Z2180,Z2180⟩,Z3320⟩,⟨⟨Z519,(R Z4844 u76 76),Z519,Z519⟩,⟨Z1554,(R Z5587 u96 96),Z1554,Z1554⟩,⟨Z2334,Z7340,Z2334,Z2334⟩,Z3546⟩,⟨⟨(R u71 Z749 71),(R Z4983 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1799 99),Z5777,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2582,Z7700,Z2582,Z2582⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4232,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5210,Z1079,Z1079⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6889,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4756 u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1328 90),Z5456,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u99 Z2224 99),Z7084,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3375⟩,⟨⟨Z561,(R Z4878 u76 76),Z561,Z561⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5612 u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2365 62),(R Z7510 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3613⟩,⟨⟨(R u65 Z840 65),Z5019,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,Z6731,Z1835,Z1835⟩,⟨Z2652,(R Z7763 u28 28),Z2652,Z2652⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4388 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5236 u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u120 Z2072 120),Z6911,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z392 1),(R Z4782 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,Z5497,Z1372,Z1372⟩,⟨(R u48 Z2253 48),(R Z7168 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3425⟩,⟨⟨Z652,(R Z4919 u84 84),Z652,Z652⟩,⟨Z1726,Z5661,Z1726,Z1726⟩,⟨Z2438,(R Z7568 u28 28),Z2438,Z2438⟩,Z3670⟩,⟨⟨(R Z890 u26 26),(R Z5092 u84 84),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R Z1870 u116 116),Z6793,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2686,Z7837,Z2686,Z2686⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3973 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z910 90),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1897 u53 53),Z6801,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2761 117),(R Z7851 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4425 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5242 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6923,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z421 65),(R Z4804 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R (R Z5513 u93 93) u96 96),Z1378,Z1378⟩,⟨Z2258,Z7206,Z2258,Z2258⟩,Z3441⟩,⟨⟨(R u16 Z663 16),Z4926,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1736,Z5672,Z1736,Z1736⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7586 u116 116),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5127 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1945,Z6836,Z1945,Z1945⟩,(R u120 Z2857 120)⟩,⟨⟨Z295,Z4532,Z295,Z295⟩,⟨(R u71 Z1174 71),Z5298,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,Z6979,Z2145,Z2145⟩,(R u62 Z3192 62)⟩,⟨⟨(R u90 Z483 90),(R (R Z4828 u76 76) u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1469 u61 61),(R Z5542 u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2310,(R Z7263 u116 116),Z2310,Z2310⟩,Z3506⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4968 u93 93),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1758,Z5727,Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z7634,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4168 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z996 u28 28),(R Z5155 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1977,Z6874,Z1977,Z1977⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z324 71),(R Z4740 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R Z5437 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u122 122),(R Z7032 u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3337⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4854 u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u63 Z1566 63),(R Z5593 u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2345 u125 125),Z7364,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3574⟩,⟨⟨(R u16 Z770 16),Z4994,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5805,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7732 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3792⟩⟩,⟨⟨⟨Z164,Z4325,Z164,Z164⟩,⟨Z1098,Z5220,Z1098,Z1098⟩,⟨(R u71 Z2023 71),Z6895,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3018⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4762 u76 76) u84 84),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5465,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u99 Z2235 99),Z7107,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3385⟩,⟨⟨Z620,(R Z4904 u84 84),Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z5623 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2384 126),Z7521,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3620⟩,⟨⟨(R u65 Z851 65),Z5042,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1844,Z6745,Z1844,Z1844⟩,⟨(R u99 Z2659 99),Z7787,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3995 u76 76) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,(R (R Z5107 u84 84) u93 93),Z921,Z921⟩,⟨(R u117 Z1903 117),Z6805,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨Z267,(R Z4431 u96 96),Z267,Z267⟩,⟨(R u7 Z1145 7),Z5249,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),Z6928,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4811 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R Z5522 u93 93),Z1386,Z1386⟩,⟨Z2262,Z7218,Z2262,Z2262⟩,Z3447⟩,⟨⟨Z685,Z4935,Z685,Z685⟩,⟨Z1741,Z5682,Z1741,Z1741⟩,⟨(R u48 (R u16 Z2458 16) 48),(R Z7592 u28 28),(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4072 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z5133 u84 84),Z971,Z971⟩,⟨Z1954,(R Z6840 u28 28),Z1954,Z1954⟩,(R u120 Z2912 120)⟩,⟨⟨(R u7 Z306 7),Z4584,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1184,(R Z5420 u93 93),Z1184,Z1184⟩,⟨Z2161,Z6988,Z2161,Z2161⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R Z488 u76 76),(R (R Z4833 u76 76) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1504 62),(R Z5549 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2320 u61 61),Z7308,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3519⟩,⟨⟨(R u7 Z722 7),(R Z4973 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,Z5753,Z1762,Z1762⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7656,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4199 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u53 53),(R Z5166 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1992 7),Z6880,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z331 71),(R Z4745 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5444,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2212,(R Z7051 u116 116),Z2212,Z2212⟩,Z3352⟩,⟨⟨Z548,(R Z4863 u76 76),Z548,Z548⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5600 u96 96),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7492,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3591⟩,⟨⟨(R u48 (R u16 Z778 16) 48),Z5002,(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨Z1818,(R Z6533 u28 28),Z1818,Z1818⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7737 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3824⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4364,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1103,(R Z5225 u93 93),Z1103,Z1103⟩,⟨(R u48 Z2045 48),(R Z6899 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4770 u76 76) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),Z5473,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2244,Z7137,Z2244,Z2244⟩,Z3412⟩,⟨⟨Z632,(R Z4909 u84 84),Z632,Z632⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5638 u96 96),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2401,(R Z7537 u116 116),Z2401,Z2401⟩,Z3637⟩,⟨⟨Z859,(R Z5063 u84 84),Z859,Z859⟩,⟨(R u99 Z1849 99),Z6753,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2670,(R Z7792 u116 116),Z2670,Z2670⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4003 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R (R Z5115 u84 84) u96 96),Z935,Z935⟩,⟨Z1919,Z6813,Z1919,Z1919⟩,(R u62 Z2792 62)⟩,⟨⟨Z287,(R Z4439 u96 96),Z287,Z287⟩,⟨(R u71 Z1158 71),Z5259,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z6955,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3116⟩,⟨⟨Z440,(R (R Z4816 u76 76) u93 93),Z440,Z440⟩,⟨Z1391,(R Z5527 u93 93),Z1391,Z1391⟩,⟨Z2282,Z7244,Z2282,Z2282⟩,Z3471⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4955,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1749,Z5708,Z1749,Z1749⟩,⟨(R u48 (R u16 Z2467 16) 48),(R Z7596 u28 28),(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4100,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z977,(R Z5140 u84 84),Z977,Z977⟩,⟨Z1963,(R (R Z6846 u28 28) u116 116),Z1963,Z1963⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨⟨(R u7 Z314 7),Z4676,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1203,(R Z5425 u93 93),Z1203,Z1203⟩,⟨Z2173,Z7003,Z2173,Z2173⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z515,(R Z4840 u76 76),Z515,Z515⟩,⟨(R u62 Z1516 62),(R Z5561 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2326,Z7334,Z2326,Z2326⟩,Z3528⟩,⟨⟨(R u71 Z745 71),(R Z4980 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 Z1794 99),Z5763,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2576,(R Z7692 u28 28),Z2576,Z2576⟩,Z3776⟩⟩,⟨⟨⟨Z87,Z4221,Z87,Z87⟩,⟨(R Z1070 u93 93),(R Z5185 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6885,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z4753 u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1316 90),Z5452,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2221,Z7060,Z2221,Z2221⟩,Z3359⟩,⟨⟨Z555,(R Z4871 u76 76),Z555,Z555⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5608 u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7499 u116 116),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3609⟩,⟨⟨(R u1 Z817 1),Z5012,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,Z6719,Z1832,Z1832⟩,⟨Z2635,(R Z7744 u28 28),Z2635,Z2635⟩,Z3837⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4383 u93 93),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z5230 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u120 Z2062 120),Z6905,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z386 u80 80),(R Z4774 u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1368,Z5483,Z1368,Z1368⟩,⟨(R u48 Z2248 48),(R Z7143 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3420⟩,⟨⟨(R Z649 u93 93),(R Z4913 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1718,Z5654,Z1718,Z1718⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7563,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3658⟩,⟨⟨Z880,(R (R Z5088 u84 84) u93 93),Z880,Z880⟩,⟨Z1857,(R Z6762 u116 116),Z1857,Z1857⟩,⟨Z2680,Z7812,Z2680,Z2680⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4031 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R (R Z5119 u84 84) u96 96),Z943,Z943⟩,⟨Z1930,Z6818,Z1930,Z1930⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨Z291,(R Z4464 u96 96),Z291,Z291⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),(R Z6972 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R Z466 u26 26),(R (R Z4821 u76 76) u93 93),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5534 u93 93),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7257,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3500⟩,⟨⟨Z705,Z4961,Z705,Z705⟩,⟨Z1753,Z5715,Z1753,Z1753⟩,⟨(R u57 Z2509 57),(R Z7625 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4135 u84 84) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R Z5148 u84 84),Z986,Z986⟩,⟨(R Z1973 u118 118),(R Z6854 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨⟨(R u71 Z318 71),(R Z4736 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),(R Z5432 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2183 u122 122),Z7023,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3322⟩,⟨⟨Z535,(R Z4847 u76 76),Z535,Z535⟩,⟨(R u63 Z1557 63),(R Z5588 u96 96),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2336,(R Z7341 u116 116),Z2336,Z2336⟩,Z3547⟩,⟨⟨(R u71 Z751 71),(R Z4985 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1803 99),Z5781,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2584,Z7701,Z2584,Z2584⟩,Z3783⟩⟩,⟨⟨⟨Z141,(R Z4315 u93 93),Z141,Z141⟩,⟨Z1082,Z5211,Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6890,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4757 u76 76) u84 84),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5458,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u99 Z2226 99),Z7086,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3376⟩,⟨⟨(R u16 Z564 16),(R Z4881 u76 76),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1659,(R Z5615 u96 96),Z1659,Z1659⟩,⟨(R u62 Z2367 62),(R Z7512 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3614⟩,⟨⟨(R u65 Z843 65),Z5021,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z6732,Z1836,Z1836⟩,⟨(R u99 Z2655 99),(R (R Z7764 u28 28) u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4391 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5237 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u120 Z2075 120),Z6912,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4799 u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R Z5509 u93 93) u96 96),Z1373,Z1373⟩,⟨(R u48 Z2254 48),(R Z7170 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3427⟩,⟨⟨(R u16 Z653 16),Z4922,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1729,Z5663,Z1729,Z1729⟩,⟨Z2440,(R Z7578 u28 28),Z2440,Z2440⟩,Z3672⟩,⟨⟨(R u90 Z895 90),(R Z5093 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1871,Z6794,Z1871,Z1871⟩,⟨(R Z2689 u56 56),Z7843,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3975 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z913 u84 84),(R (R Z5104 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,Z6802,Z1899,Z1899⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4427 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5245 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z6924,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u65 Z422 65),(R Z4805 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,(R (R Z5515 u93 93) u96 96),Z1381,Z1381⟩,⟨(R u48 Z2259 48),Z7211,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3443⟩,⟨⟨(R u16 Z667 16),Z4929,(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1738,Z5674,Z1738,Z1738⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7588 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4067 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5128 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1949,(R Z6837 u116 116),Z1949,Z1949⟩,(R u120 Z2858 120)⟩,⟨⟨Z296,Z4548,Z296,Z296⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,(R Z6980 u116 116),Z2151,Z2151⟩,(R u62 Z3193 62)⟩,⟨⟨Z484,(R (R Z4829 u76 76) u96 96),Z484,Z484⟩,⟨(R Z1470 u61 61),(R Z5543 u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2316 u61 61),Z7267,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3512⟩,⟨⟨(R u7 Z716 7),(R Z4969 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,Z5738,Z1759,Z1759⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7639,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4172 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5157 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z6876 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z325 71),(R Z4741 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1253 57),(R Z5438 u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2189,Z7037,Z2189,Z2189⟩,Z3339⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4857 u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u63 Z1569 63),(R Z5596 u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2346 u125 125),(R Z7393 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3575⟩,⟨⟨(R u48 (R u16 Z771 16) 48),Z4996,(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5823,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7733 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3799⟩⟩,⟨⟨⟨Z165,Z4327,Z165,Z165⟩,⟨Z1100,(R (R Z5222 u93 93) u96 96),Z1100,Z1100⟩,⟨Z2030,Z6896,Z2030,Z2030⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z344 7),(R (R Z4763 u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,Z5467,Z1341,Z1341⟩,⟨Z2238,Z7119,Z2238,Z2238⟩,Z3386⟩,⟨⟨Z621,(R Z4906 u84 84),Z621,Z621⟩,⟨(R u65 Z1695 65),(R Z5626 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2391 126),(R Z7522 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3632⟩,⟨⟨(R u65 Z853 65),Z5049,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1845 99),(R Z6746 u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2661 u116 116),Z7788,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3996 u76 76) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,(R (R Z5109 u84 84) u93 93),Z924,Z924⟩,⟨(R u117 Z1905 117),Z6807,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨Z268,(R Z4432 u96 96),Z268,Z268⟩,⟨(R u7 Z1146 7),Z5252,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z6929,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z5523 u93 93),Z1388,Z1388⟩,⟨Z2270,(R Z7225 u116 116),Z2270,Z2270⟩,Z3449⟩,⟨⟨Z687,(R Z4952 u93 93),Z687,Z687⟩,⟨Z1743,Z5693,Z1743,Z1743⟩,⟨(R u48 Z2459 48),(R Z7593 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4076,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5136 u84 84),Z973,Z973⟩,⟨Z1955,(R Z6843 u28 28),Z1955,Z1955⟩,(R u120 Z2913 120)⟩,⟨⟨(R u7 Z308 7),Z4627,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1187,(R Z5421 u93 93),Z1187,Z1187⟩,⟨Z2162,(R Z6990 u116 116),Z2162,Z2162⟩,(R u63 Z3231 63)⟩,⟨⟨Z493,(R (R Z4836 u76 76) u96 96),Z493,Z493⟩,⟨(R u62 Z1509 62),(R Z5553 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2321 u61 61),Z7320,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3521⟩,⟨⟨(R u7 Z723 7),(R Z4974 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,Z5755,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7657,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4203 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1053 117),(R Z5167 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1993 7),(R Z6881 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z332 71),(R Z4746 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5445,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2214 u35 35),Z7055,(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3353⟩,⟨⟨Z550,(R Z4866 u76 76),Z550,Z550⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5602 u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2354 62),Z7496,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3593⟩,⟨⟨(R u16 Z779 16),Z5006,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1829,Z6713,Z1829,Z1829⟩,⟨Z2613,(R Z7738 u28 28),Z2613,Z2613⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4371 u93 93) u96 96),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1105,(R Z5226 u93 93),Z1105,Z1105⟩,⟨(R Z2053 u56 56),Z6900,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z366 71),(R (R Z4771 u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),Z5475,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,Z7140,Z2245,Z2245⟩,Z3413⟩,⟨⟨Z638,(R Z4910 u84 84),Z638,Z638⟩,⟨(R u65 Z1703 65),(R Z5641 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2402 48),(R Z7559 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3641⟩,⟨⟨Z864,(R Z5065 u84 84),Z864,Z864⟩,⟨(R u99 Z1851 99),(R Z6754 u28 28),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2674,(R Z7794 u116 116),Z2674,Z2674⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4004 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R Z5116 u84 84) u96 96),Z938,Z938⟩,⟨Z1924,Z6814,Z1924,Z1924⟩,Z2825⟩,⟨⟨Z288,(R Z4447 u96 96),Z288,Z288⟩,⟨(R u71 Z1161 71),Z5263,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),(R Z6957 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z453,(R (R Z4817 u76 76) u93 93),Z453,Z453⟩,⟨Z1392,(R Z5530 u93 93),Z1392,Z1392⟩,⟨(R Z2289 u112 112),(R Z7248 u28 28),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3472⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4956,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1750,Z5709,Z1750,Z1750⟩,⟨(R u48 (R u16 Z2472 16) 48),Z7597,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R Z5142 u84 84),Z980,Z980⟩,⟨Z1965,Z6848,Z1965,Z1965⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨⟨(R u7 Z315 7),Z4688,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u56 56),(R Z5426 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2175,(R Z7007 u116 116),Z2175,Z2175⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z517,(R Z4841 u76 76),Z517,Z517⟩,⟨(R u62 Z1520 62),(R Z5572 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2330,Z7335,Z2330,Z2330⟩,Z3531⟩,⟨⟨(R u71 Z746 71),(R Z4981 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1796 99),Z5766,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2579,(R Z7694 u28 28),Z2579,Z2579⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4223,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5208 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z6887,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u90 Z1317 90),Z5454,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2222,Z7064,Z2222,Z2222⟩,Z3372⟩,⟨⟨(R u16 Z557 16),(R Z4874 u76 76),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u16 Z1609 16),(R Z5609 u96 96),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z7503,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3610⟩,⟨⟨(R u1 Z823 1),Z5013,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z6720,Z1833,Z1833⟩,⟨(R Z2637 u35 35),(R (R Z7746 u28 28) u116 116),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4384 u93 93),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5233 u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u120 Z2068 120),Z6906,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3033 57)⟩,⟨⟨Z387,(R Z4776 u76 76),Z387,Z387⟩,⟨Z1369,Z5486,Z1369,Z1369⟩,⟨(R u48 Z2249 48),Z7148,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3422⟩,⟨⟨(R Z650 u93 93),(R Z4915 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1723,Z5657,Z1723,Z1723⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7564 u116 116),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3661⟩,⟨⟨(R Z885 u26 26),(R (R Z5089 u84 84) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1859,Z6767,Z1859,Z1859⟩,⟨Z2681,(R Z7813 u116 116),Z2681,Z2681⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4043 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R Z5121 u84 84) u96 96),Z958,Z958⟩,⟨Z1931,(R Z6829 u28 28),Z1931,Z1931⟩,(R u120 (R u117 Z2852 117) 120)⟩,⟨⟨Z292,Z4473,Z292,Z292⟩,⟨(R u71 Z1169 71),Z5286,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z6973,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u90 Z472 90),(R (R Z4824 u76 76) u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1449,(R Z5536 u93 93),Z1449,Z1449⟩,⟨(R (R Z2294 u76 76) u112 112),Z7260,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3501⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4964,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1754,Z5717,Z1754,Z1754⟩,⟨(R u121 Z2535 121),Z7627,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4136 u84 84) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,(R Z5149 u84 84),Z989,Z989⟩,⟨(R Z1974 u118 118),Z6858,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z4737 u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1224 120),(R Z5433 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2185 u122 122),Z7024,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3325⟩,⟨⟨Z538,(R Z4849 u76 76),Z538,Z538⟩,⟨(R u63 Z1560 63),(R Z5589 u96 96),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2339,(R Z7353 u28 28),Z2339,Z2339⟩,Z3548⟩,⟨⟨(R Z754 u80 80),(R Z4986 u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u99 Z1805 99),Z5790,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2585,(R Z7703 u116 116),Z2585,Z2585⟩,Z3784⟩⟩,⟨⟨⟨Z161,(R Z4316 u93 93),Z161,Z161⟩,⟨Z1088,Z5212,Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z6891 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z340 7),(R (R Z4758 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5459,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u99 Z2230 99),(R Z7097 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3378⟩,⟨⟨(R Z570 u28 28),(R Z4889 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1666 1),(R Z5617 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2368 62),Z7513,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3615⟩,⟨⟨(R u65 Z845 65),Z5023,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,Z6739,Z1837,Z1837⟩,⟨(R u99 Z2656 99),(R (R Z7766 u28 28) u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5238 u96 96),Z1129,Z1129⟩,⟨(R Z2078 u112 112),Z6919,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z401 1),(R (R Z4800 u76 76) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1375,(R (R Z5510 u93 93) u96 96),Z1375,Z1375⟩,⟨(R u48 Z2255 48),Z7176,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3428⟩,⟨⟨(R u16 Z654 16),(R Z4923 u93 93),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1731,Z5666,Z1731,Z1731⟩,⟨(R (R Z2448 u112 112) u127 127),Z7579,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3675⟩,⟨⟨(R u90 Z899 90),(R Z5094 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1873,Z6795,Z1873,Z1873⟩,⟨(R Z2691 u56 56),(R Z7844 u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31409 ok31409)
