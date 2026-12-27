import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412471985918548705304) (lf 90117) (lf 90117)) (node (lf 819750800968704134) (lf 94566053888044) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912724033677) (lf 1044919785072312328) (lf 114912724033677) (lf 114912724033677)) (node (lf 3211535) (lf 972881984257245222) (lf 3211535) (lf 3211535))) (node (node (lf 385041) (lf 1026904284770107416) (lf 385041) (lf 385041)) (node (lf 96768634421388) (lf 837769594302578742) (lf 96768634421388) (lf 96768634421388)) (node (lf 118761551708308) (lf 7010429357724455305228) (lf 118761551708308) (lf 118761551708308)) (node (lf 3350935) (lf 972886384317087812) (lf 3350935) (lf 3350935))) (node (node (lf 99516339658901) (lf 8412670146501176623132) (lf 99516339658901) (lf 99516339658901)) (node (lf 104465887019174) (lf 981901273039798344) (lf 104465887019174) (lf 104465887019174)) (node (lf 122610245099679) (lf 1071975468502990868) (lf 122610245099679) (lf 122610245099679)) (lf 3416479)) (node (node (lf 87971467575444) (lf 918826691014000680) (lf 87971467575444) (lf 87971467575444)) (node (lf 55531042086981) (lf 981902372954128470) (lf 55531042086981) (lf 55531042086981)) (node (lf 909415) (lf 7453367395972985421850) (lf 909415) (lf 909415)) (lf 954865384644313146))) (node (node (node (lf 1409359877) (lf 810731502253277208) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824421) (lf 837768494790950964) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449862223) (lf 1044925282630533128) (lf 7449862223) (lf 7449862223)) (node (lf 3277083) (lf 1044949473899970598) (lf 3277083) (lf 3277083))) (node (node (lf 1695903) (lf 6641602571436743295004) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 918834387595395126) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571270) (lf 972867688861040652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3375445) (lf 999917877820375110) (lf 3375445) (lf 3375445))) (node (node (lf 1253401) (lf 1026906483793362972) (lf 1253401) (lf 1253401)) (node (lf 1405189058061467672) (lf 8053850184) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6913024067) (lf 891802890870751254) (lf 6913024067) (lf 6913024067)) (lf 963853892201398296)) (node (node (lf 12819112095) (lf 92365822623784) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 1026940568653824090) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 7453232291282698944544) (lf 811091) (lf 811091)) (lf 981901273039798283))) (node (node (node (lf 40134926082057) (lf 918817891968155672) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747504683) (lf 918833288083767348) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465225) (lf 7231979435594699227144) (lf 5436465225) (lf 5436465225)) (node (lf 3326247) (lf 8781559999676346351658) (lf 3326247) (lf 3326247))) (node (node (lf 14026940557) (lf 8633886960198017777692) (lf 14026940557) (lf 14026940557)) (node (lf 97318390276241) (lf 1053942375477149750) (lf 97318390276241) (lf 97318390276241)) (node (lf 6376087579) (lf 972891878117212172) (lf 6376087579) (lf 6376087579)) (node (lf 3539301) (lf 1071978771601277022) (lf 3539301) (lf 3539301))) (node (node (lf 118757994471572) (lf 7896017203845363302440) (lf 118757994471572) (lf 118757994471572)) (node (lf 4228341807) (lf 981896875395989580) (lf 4228341807) (lf 4228341807)) (node (lf 1044961022799544484) (lf 999903577189629974) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 85770967498780)) (node (node (lf 10805813393) (lf 8633895976193365557292) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 5460866824533992112136) (lf 1663051) (lf 1663051)) (node (lf 974935) (lf 972891879459389472) (lf 974935) (lf 974935)) (lf 119853613269003))) (node (node (node (lf 42334217805837) (lf 8412670144302153367576) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 8634058110177997701172) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 972891877848776712) (lf 14430150867) (lf 14430150867)) (node (lf 3473717) (lf 1071975470382039088) (lf 3473717) (lf 3473717))) (node (node (lf 14161240211) (lf 981870486714122268) (lf 14161240211) (lf 14161240211)) (node (lf 3557187621) (lf 954865383637680186) (lf 3557187621) (lf 3557187621)) (node (lf 794701) (lf 6272631656766815633428) (lf 794701) (lf 794701)) (lf 3482023)) (node (node (lf 120409073868947) (lf 8633895973994342301736) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 8634040113371674230868) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 118761215098902) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 98965106786356)) (node (node (lf 125906229502117) (lf 8634031084182186917932) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053955576194228418) (lf 738665108095549448) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 3252619) (lf 1044939578160955428) (lf 3252619) (lf 3252619)) (lf 6641530511643681980440)))) (node (node (node (node (lf 155659) (lf 6715389545532692463640) (lf 155659) (lf 155659)) (node (lf 100067236438150) (lf 7822239241346715402292) (lf 100067236438150) (lf 100067236438150)) (node (lf 112713499443340) (lf 7010483398720960593928) (lf 112713499443340) (lf 112713499443340)) (node (lf 3326223) (lf 7674728331454972461094) (lf 3326223) (lf 3326223))) (node (node (lf 385055) (lf 1053925883742339096) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 981884780365283382) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 7674512144379207122956) (lf 1761367) (lf 1761367)) (node (lf 3227975) (lf 8781560013969997512772) (lf 3227975) (lf 3227975))) (node (node (lf 810733705035423890) (lf 963856088607408156) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135252682399910) (lf 116556286296136) (lf 135252682399910) (lf 135252682399910)) (node (lf 122610177917086) (lf 765696601867108374) (lf 122610177917086) (lf 122610177917086)) (lf 3441023)) (node (node (lf 1302559) (lf 8412670153098246389800) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1026938369496318038) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960551) (lf 8191264180520473935898) (lf 7449960551) (lf 7449960551)) (lf 116557292929096))) (node (node (node (lf 2483134469) (lf 810731503863889944) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289447) (lf 981883680853655604) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040730831) (lf 7453232278088559411208) (lf 16040730831) (lf 16040730831)) (node (lf 3211553) (lf 1071984265803972646) (lf 3211553) (lf 3211553))) (node (node (lf 1140957193) (lf 8043555121041219354652) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 954863183406465078) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621101254) (lf 7674593209172499939340) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3391835) (lf 1071984267951456326) (lf 3391835) (lf 3391835))) (node (node (lf 18143619768329) (lf 1053928082765594652) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371814629402) (lf 8053899336) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772442819) (lf 936839987327189014) (lf 15772442819) (lf 15772442819)) (lf 83571944243224)) (node (node (lf 14966841503) (lf 92367030632488) (lf 14966841503) (lf 14966841503)) (node (lf 118211393151171) (lf 119854821326938) (lf 118211393151171) (lf 118211393151171)) (node (lf 2023635) (lf 7453340377673756033056) (lf 2023635) (lf 2023635)) (lf 116555078336523))) (node (node (node (lf 79791760605869319544422404) (lf 83569326751768) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884532267570048622602) (lf 8412670159695316156468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6510223433) (lf 972881982243979272) (lf 6510223433) (lf 6510223433)) (node (lf 3260715) (lf 127557845729322) (lf 3260715) (lf 3260715))) (node (node (lf 11879587985) (lf 7822239228152575868956) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 100063612026934) (lf 1466419) (lf 1466419)) (node (lf 12765570287405265141786) (lf 127557845483532) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3457383)) (node (node (lf 1269787) (lf 810740298748952616) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 1026932871938179148) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012121219142) (lf 936856480001851414) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 819747500218302504)) (node (node (lf 2885984291) (lf 954857684640268332) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 7453115184498247565320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577650871) (lf 1071975469308297248) (lf 16577650871) (lf 16577650871)) (lf 9060532320))) (node (node (node (lf 81000834017453136398098442) (lf 8043744270026546003992) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351106279510458404) (lf 1053941275965521972) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698602707) (lf 999917873659625480) (lf 14698602707) (lf 14698602707)) (node (lf 3227961) (lf 7674728344649111994430) (lf 3227961) (lf 3227961))) (node (node (lf 46731190542357) (lf 1053928081825792028) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148162724) (lf 102261427273786) (lf 12148162724) (lf 12148162724)) (node (lf 630813) (lf 7453250299084138692628) (lf 630813) (lf 630813)) (lf 3473779)) (node (node (lf 981886983818403986) (lf 963862685005971496) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161584323) (lf 981901273845153876) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962027) (lf 122060286967830) (lf 131407411962027) (lf 131407411962027)) (lf 98965106982964)) (node (node (lf 125356406571173) (lf 8634040091381441675308) (lf 125356406571173) (lf 125356406571173)) (node (lf 44535388921925) (lf 891787497707847688) (lf 44535388921925) (lf 44535388921925)) (node (lf 3482023) (lf 127557845680164) (lf 3482023) (lf 3482023)) (lf 702645111196188696)))) (node (node (node (node (lf 548883) (lf 774702705234247704) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 8412535051706494795828) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 7674566185375712411656) (lf 5436465223) (lf 5436465223)) (node (lf 3211543) (lf 1044943976341749798) (lf 3211543) (lf 3211543))) (node (node (lf 1187975) (lf 7527028272577902870556) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1053942375476953142) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248672278) (lf 8781316788803793485836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3457353) (lf 1071984267817238596) (lf 3457353) (lf 3457353))) (node (node (lf 954862087519273109) (lf 8412697168098940895260) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3691323417) (lf 117655797940296) (lf 3691323417) (lf 3691323417)) (node (lf 6510338081) (lf 999883785980035094) (lf 6510338081) (lf 6510338081)) (lf 9060286475)) (node (node (lf 6375612447) (lf 963862685677174824) (lf 6375612447) (lf 6375612447)) (node (lf 125358554316997) (lf 8634103164865969160278) (lf 125358554316997) (lf 125358554316997)) (node (lf 131407344681134) (lf 1044949473094664218) (lf 131407344681134) (lf 131407344681134)) (lf 6845693963))) (node (node (node (lf 188423) (lf 8043600154838469885976) (lf 188423) (lf 188423)) (node (lf 128104447385737) (lf 1053941275965325364) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972615) (lf 8781397851398063046664) (lf 14966972615) (lf 14966972615)) (node (lf 3195173) (lf 7453340383171314171946) (lf 3195173) (lf 3195173))) (node (node (lf 3288473609) (lf 6715425576528734748700) (lf 3288473609) (lf 3288473609)) (node (lf 3288719405) (lf 963870382258569270) (lf 3288719405) (lf 3288719405)) (node (lf 119311374647448) (lf 7453277316283856453644) (lf 119311374647448) (lf 119311374647448)) (node (lf 3318163) (lf 8781650089261079969866) (lf 3318163) (lf 3318163))) (node (node (lf 2214797333) (lf 774711501327269928) (lf 2214797333) (lf 2214797333)) (node (lf 102816351084699) (lf 8412670172889455689804) (lf 102816351084699) (lf 102816351084699)) (node (lf 195719848542244) (lf 891806189405683734) (lf 195719848542244) (lf 195719848542244)) (lf 810733703893778460)) (node (node (lf 10625756950164884652056) (lf 8043591158634331406380) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 117661570228358) (lf 125352379449440) (lf 117661570228358) (lf 117661570228358)) (node (lf 1728691) (lf 972885282389524512) (lf 1728691) (lf 1728691)) (lf 117656804655190))) (node (node (node (lf 83572548509830) (lf 83570937364504) (lf 83572548509830) (lf 83572548509830)) (node (lf 129205167038635) (lf 8043744285419708792884) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912791199888) (lf 7674728314962298044424) (lf 114912791199888) (lf 114912791199888)) (node (lf 3522861) (lf 972886382974910512) (lf 3522861) (lf 3522861))) (node (node (lf 1204243) (lf 8412535038512355262492) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 102261024423994) (lf 12282405043) (lf 12282405043)) (node (lf 122060489179290) (lf 891794094777614356) (lf 122060489179290) (lf 122060489179290)) (lf 3457387)) (node (node (lf 85232590957989897410068490) (lf 819747495990444072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 1026932872072429644) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1908964) (lf 118760543928342) (lf 1908964) (lf 1908964)) (lf 1026913080728420359)) (node (node (lf 55528357437477) (lf 94566053642284) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410282221763) (lf 666607513118081032) (lf 120410282221763) (lf 120410282221763)) (node (lf 210014640652382) (lf 1044926384021225508) (lf 210014640652382) (lf 210014640652382)) (lf 125351171489803))) (node (node (node (lf 112711552966797) (lf 981868288093667352) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 1026919679140855860) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 1071984263790706696) (lf 14698569875) (lf 14698569875)) (node (lf 3391803) (lf 1044943977952362558) (lf 3391803) (lf 3391803))) (node (node (lf 83418980732527781374738436) (lf 918820092333621276) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 954875276826345544) (lf 1499191) (lf 1499191)) (node (lf 6510338135) (lf 7674728321559367811092) (lf 6510338135) (lf 6510338135)) (lf 3408249)) (node (node (lf 18143888236557) (lf 92365822427176) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 116555078434900) (lf 15235342531) (lf 15235342531)) (node (lf 130857656139946) (lf 7453205266386399789082) (lf 130857656139946) (lf 130857656139946)) (lf 100064618414134)) (node (node (lf 56628540153895) (lf 8634058105779951190060) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 127552475807752) (lf 42336231399437) (lf 42336231399437)) (node (lf 3293449) (lf 7453250308979743342630) (lf 3293449) (lf 3293449)) (lf 6346436649659320827928)))) (node (node (node (node (lf 1597575) (lf 810731500642664472) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 837768491569725492) (lf 3288670245) (lf 3288670245)) (node (lf 6375989323) (lf 7010501413119470108680) (lf 6375989323) (lf 6375989323)) (node (lf 3326231) (lf 1044946175365038118) (lf 3326231) (lf 3326231))) (node (node (lf 1302663) (lf 8412471988117571960860) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 8043699250522946633782) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881991) (lf 936825693675896844) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244363) (lf 972891882009526342) (lf 3244363) (lf 3244363))) (node (node (lf 84022336846697872777953286) (lf 1026906483659112476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120606761) (lf 119854821228616) (lf 8120606761) (lf 8120606761)) (node (lf 1859683) (lf 936836688792256534) (lf 1859683) (lf 1859683)) (lf 774702707851493400)) (node (node (lf 4228112407) (lf 8412697174696010661928) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 1026940568519573594) (lf 56630687899719) (lf 56630687899719)) (node (lf 24696963152) (lf 1044957169676173338) (lf 24696963152) (lf 24696963152)) (lf 112156629106699))) (node (node (node (lf 1368199) (lf 8633895965198249279512) (lf 1368199) (lf 1368199)) (node (lf 1044928033423917192) (lf 918833286473154612) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523156041) (lf 7453277314084833198088) (lf 44535523156041) (lf 44535523156041)) (node (lf 3211559) (lf 7674755355251759988778) (lf 3211559) (lf 3211559))) (node (node (lf 5436219409) (lf 8043591149838238384156) (lf 5436219409) (lf 5436219409)) (node (lf 97318524526761) (lf 8634058111277509328950) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564360344) (lf 7453340366678639755276) (lf 14564360344) (lf 14564360344)) (node (lf 3375461) (lf 1071975472529522768) (lf 3375461) (lf 3375461))) (node (node (lf 119307817394325) (lf 6862999535715749363752) (lf 119307817394325) (lf 119307817394325)) (node (lf 102816283967642) (lf 8043744298613848326220) (lf 102816283967642) (lf 102816283967642)) (node (lf 128108474425541) (lf 891817184522125334) (lf 128108474425541) (lf 128108474425541)) (lf 85768349646855)) (node (node (lf 10805829789) (lf 819749695013699628) (lf 10805829789) (lf 10805829789)) (node (lf 44535120453641) (lf 1053967664244637796) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147495) (lf 972886381901168672) (lf 8121147495) (lf 8121147495)) (lf 117654589980683))) (node (node (node (lf 221195) (lf 8412634115505134338072) (lf 221195) (lf 221195)) (node (lf 1053944579064430763) (lf 963869284357554228) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1728595) (lf 8191246156226359771144) (lf 1728595) (lf 1728595)) (node (lf 3309873) (lf 972891880533131312) (lf 3309873) (lf 3309873))) (node (node (lf 10403094675) (lf 837755299040804892) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 918836586618650682) (lf 12282388627) (lf 12282388627)) (node (lf 745557) (lf 127553281114132) (lf 745557) (lf 745557)) (lf 3375473)) (node (node (lf 102814874558611) (lf 8043600163634562908200) (lf 102814874558611) (lf 102814874558611)) (node (lf 1450145) (lf 8043744303011894837332) (lf 1450145) (lf 1450145)) (node (lf 1908904) (lf 936859778536783894) (lf 1908904) (lf 1908904)) (lf 954857684640038923)) (node (node (lf 88255274378863047984037892) (lf 7896161321232462676012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206509461699) (lf 972858892499451912) (lf 129206509461699) (lf 129206509461699)) (node (lf 3162371) (lf 7453277329477995986980) (lf 3162371) (lf 3162371)) (lf 8053899275))) (node (node (node (lf 918828892453732493) (lf 1026904284635856920) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 792728653582860428) (lf 837769591081353270) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 6051198665889813790732) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211583) (lf 8781587032269226901566) (lf 3211583) (lf 3211583))) (node (node (lf 117108257235091) (lf 918820093944234012) (lf 117108257235091) (lf 117108257235091)) (node (lf 7986405415) (lf 112157031759944) (lf 7986405415) (lf 7986405415)) (node (lf 6376054863) (lf 972891878654083092) (lf 6376054863) (lf 6376054863)) (lf 3506553)) (node (node (lf 88521223397525) (lf 8043699242826365239336) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 1026937271326900308) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 7453250302382673575962) (lf 1957999) (lf 1957999)) (lf 100062001020939)) (node (node (lf 88859811120682653817520134) (lf 1053936877919010860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167947789) (lf 6125012661583527231496) (lf 5167947789) (lf 5167947789)) (node (lf 3244301) (lf 972874287675736102) (lf 3244301) (lf 3244301)) (lf 756688305114120216))))) (node (node (node (node (node (lf 155653) (lf 756688307127386136) (lf 155653) (lf 155653)) (node (lf 95668787273862) (lf 6863008549512073887796) (lf 95668787273862) (lf 95668787273862)) (node (lf 114362968260804) (lf 8781343808202534502408) (lf 114362968260804) (lf 114362968260804)) (node (lf 3244303) (lf 1044939578295173158) (lf 3244303) (lf 3244303))) (node (node (lf 647185) (lf 8634103130781108699160) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 918834384642572342) (lf 1433647) (lf 1433647)) (node (lf 972894631594852500) (lf 7231790286609372577804) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3547567) (lf 1044943978355015748) (lf 3547567) (lf 3547567))) (node (node (lf 117108525703317) (lf 954848889755303964) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161190) (lf 116554675683400) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610177982670) (lf 1044957169273520148) (lf 122610177982670) (lf 122610177982670)) (lf 3359103)) (node (node (lf 87971467575436) (lf 7896161319033439420456) (lf 87971467575436) (lf 87971467575436)) (node (lf 117111747289283) (lf 8412697199984778100822) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927759) (lf 7453376403172240179226) (lf 7449927759) (lf 7449927759)) (lf 102263641866298))) (node (node (node (lf 2483101701) (lf 8412526029114077249560) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 918833285130944564) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448523) (lf 7010510420318724866056) (lf 14027448523) (lf 14027448523)) (node (lf 3293467) (lf 8781587019075087368230) (lf 3293467) (lf 3293467))) (node (node (lf 1695919) (lf 6715389547731715719196) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 8043735279319965663286) (lf 12819226795) (lf 12819226795)) (node (lf 999917878962176198) (lf 1044925282898968588) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3391829) (lf 127557845958726) (lf 3391829) (lf 3391829))) (node (node (lf 18143619768341) (lf 1026906485001322524) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 125351171489864) (lf 1531963) (lf 1531963)) (node (lf 6913024035) (lf 909817289648668694) (lf 6913024035) (lf 6913024035)) (lf 981868290710913048)) (node (node (lf 14966595743) (lf 1053934678895755304) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 8634103167064992415834) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 1044926383752790048) (lf 811059) (lf 811059)) (lf 116554675683335))) (node (node (node (lf 79790579942186610048679940) (lf 954846689523990552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 7896161325630509187124) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223439) (lf 7305766411889671651336) (lf 6510223439) (lf 6510223439)) (node (lf 3162411) (lf 972891880130478122) (lf 3162411) (lf 3162411))) (node (node (lf 10805715081) (lf 810733702887145500) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 100063611977782) (lf 11879686289) (lf 11879686289)) (node (lf 6107586635) (lf 8191291194421656813580) (lf 6107586635) (lf 6107586635)) (node (lf 3359079) (lf 130857454731374) (lf 3359079) (lf 3359079))) (node (node (lf 118757524668552) (lf 8043591156435308150824) (lf 118757524668552) (lf 118757524668552)) (node (lf 4228341791) (lf 981896875798642764) (lf 4228341791) (lf 4228341791)) (node (lf 125909249589412) (lf 127556100014102) (lf 125909249589412) (lf 125909249589412)) (lf 85768752300043)) (node (node (lf 10805780625) (lf 819749698234925100) (lf 10805780625) (lf 10805780625)) (node (lf 99739700883462732043010058) (lf 5682227753418909384712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974903) (lf 1044949473497317408) (lf 974903) (lf 974903)) (lf 1053962168632688730))) (node (node (node (lf 80999653353768227677749252) (lf 954846690732048408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 981883682867068980) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 8191291192222633558024) (lf 14698586323) (lf 14698586323)) (node (lf 3522869) (lf 1044957171152568368) (lf 3522869) (lf 3522869))) (node (node (lf 945853788618653843) (lf 85768350007324) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 3557072917) (lf 981886979791339578) (lf 3557072917) (lf 3557072917)) (node (lf 794653) (lf 1044925283435839508) (lf 794653) (lf 794653)) (lf 3359091)) (node (node (lf 837756402579759250) (lf 819747499211669544) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 5033746499) (lf 963886876543598676) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 999913472794427414) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 954862086109429812)) (node (node (lf 98967590600869) (lf 954857687056285740) (lf 98967590600869) (lf 98967590600869)) (node (lf 1053962173398221003) (lf 747672307484508168) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 3293443) (lf 972886382169604132) (lf 3293443) (lf 3293443)) (lf 6715317487938654404632)))) (node (node (node (node (lf 286731) (lf 7527046284777389129752) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 7896026217641687826484) (lf 1384489) (lf 1384489)) (node (lf 114362968211596) (lf 7231844327605877866504) (lf 114362968211596) (lf 114362968211596)) (node (lf 3178773) (lf 7453376409769309945894) (lf 3178773) (lf 3178773))) (node (node (lf 647199) (lf 6346436651858344083484) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 100062001168438) (lf 7449485359) (lf 7449485359)) (node (lf 47834326425623) (lf 972858892767887372) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260743) (lf 972891881875308612) (lf 3260743) (lf 3260743))) (node (node (lf 954848893111279762) (lf 8412679153700431380508) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3691421737) (lf 981902372551442504) (lf 3691421737) (lf 3691421737)) (node (lf 122609909481630) (lf 855768595756695574) (lf 122609909481630) (lf 122609909481630)) (lf 3473791)) (node (node (lf 2214846491) (lf 954855486825070632) (lf 2214846491) (lf 2214846491)) (node (lf 116561924366530) (lf 117654590062678) (lf 116561924366530) (lf 116561924366530)) (node (lf 16040935630) (lf 1044946174559731738) (lf 16040935630) (lf 16040935630)) (lf 119855827861576))) (node (node (node (lf 2483200005) (lf 6863008534118911098904) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 98962489540660) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893198023) (lf 7674593206973476683784) (lf 13893198023) (lf 13893198023)) (node (lf 3244321) (lf 7453277332776530870314) (lf 3244321) (lf 3244321))) (node (node (lf 2214731789) (lf 774704904257503260) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 8634031089679745056822) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951430) (lf 7453250294686092181516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3490139) (lf 8191291228506517274698) (lf 3490139) (lf 3490139))) (node (node (lf 2214797335) (lf 6715389554328785485864) (lf 2214797335) (lf 2214797335)) (node (lf 1414162721943142426) (lf 128650914381896) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128658163130562) (lf 118758396182550) (lf 128658163130562) (lf 128658163130562)) (lf 83569729011723)) (node (node (lf 1318945) (lf 1053934679835361320) (lf 1318945) (lf 1318945)) (node (lf 963883583311200390) (lf 1053962167626055770) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2023603) (lf 1044939577892519968) (lf 2023603) (lf 2023603)) (lf 116557293224020))) (node (node (node (lf 79791760605869320014209030) (lf 1026904284635660312) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884532267569981440010) (lf 954862083894837300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436416017) (lf 1044939576281907208) (lf 5436416017) (lf 5436416017)) (node (lf 3309867) (lf 1071984266072408106) (lf 3309867) (lf 3309867))) (node (node (lf 14027071633) (lf 7896026204447548293148) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 1053942376416755766) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 1044957168736649228) (lf 122610245001371) (lf 122610245001371)) (lf 3359083)) (node (node (lf 50031738724379) (lf 8633886966795087544360) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 112157031923788) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012121219110) (lf 127556502716438) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 92368037019688)) (node (node (lf 2886000675) (lf 981879282807144492) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 7674476113383164837896) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577642678) (lf 1044957170078826528) (lf 16577642678) (lf 16577642678)) (lf 6845890571))) (node (node (node (lf 95118293082253) (lf 963853889584152600) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 98964100350004) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430134467) (lf 127557845450760) (lf 14430134467) (lf 14430134467)) (node (lf 3277113) (lf 7453376422963449479230) (lf 3277113) (lf 3277113))) (node (node (lf 46732801155093) (lf 85769960620060) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148162708) (lf 102262635233338) (lf 12148162708) (lf 12148162708)) (node (lf 12839366270349736509468) (lf 7453340371076686266388) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3539315)) (node (node (lf 981886983952621714) (lf 981877083783888936) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15235326147) (lf 8634058127770183745620) (lf 15235326147) (lf 15235326147)) (node (lf 131407411765419) (lf 15571025942) (lf 131407411765419) (lf 131407411765419)) (lf 98962892029963)) (node (node (lf 1026919682631073957) (lf 963864886311043116) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5436448843) (lf 909801896485765128) (lf 5436448843) (lf 5436448843)) (node (lf 3178761) (lf 1071975469576732708) (lf 3178761) (lf 3178761)) (lf 8412417942723020161048)))) (node (node (node (node (lf 548899) (lf 8633850929201975492632) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 819754095073476660) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 972865489569316872) (lf 6376005711) (lf 6376005711)) (node (lf 3227927) (lf 7674755353052736733222) (lf 3227927) (lf 3227927))) (node (node (lf 1302673) (lf 7822176177757792567324) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 100063611781174) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419007622332438) (lf 882782497342144524) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3490121) (lf 7674755370644922777670) (lf 3490121) (lf 3490121))) (node (node (lf 30238650343447) (lf 981870487519576092) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120623145) (lf 119853210615880) (lf 8120623145) (lf 8120623145)) (node (lf 53332689952801) (lf 882793492458504214) (lf 53332689952801) (lf 53332689952801)) (lf 9060483083)) (node (node (lf 2080595991) (lf 8412679160297501147176) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1026938370838528086) (lf 1630279) (lf 1630279)) (node (lf 16040706222) (lf 8781587012478017601562) (lf 16040706222) (lf 16040706222)) (lf 128651921014856))) (node (node (node (lf 319495) (lf 819738701508034584) (lf 319495) (lf 319495)) (node (lf 128104984289417) (lf 98964100153396) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040714439) (lf 7453250292487068925960) (lf 16040714439) (lf 16040714439)) (node (lf 3227941) (lf 1044942877098541098) (lf 3227941) (lf 3227941))) (node (node (lf 5435957257) (lf 810733699665920028) (lf 5435957257) (lf 5435957257)) (node (lf 3288703017) (lf 963870383869182006) (lf 3288703017) (lf 3288703017)) (node (lf 119311374647448) (lf 7674638245168773726220) (lf 119311374647448) (lf 119311374647448)) (node (lf 3342687) (lf 1071984268219891786) (lf 3342687) (lf 3342687))) (node (node (lf 1677893641) (lf 8633850937998068514856) (lf 1677893641) (lf 1677893641)) (node (lf 104466155454634) (lf 954875278034370636) (lf 104466155454634) (lf 104466155454634)) (node (lf 1603336999258325028) (lf 909820588183601174) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 819740903148535836)) (node (node (lf 10625756950164884619280) (lf 810742497369554988) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 963883583311200390) (lf 128649974825056) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135255098540210) (lf 1044942876427452448) (lf 135255098540210) (lf 135255098540210)) (lf 117654187327499))) (node (node (node (lf 92368641532038) (lf 7822338305145354944536) (lf 92368641532038) (lf 92368641532038)) (node (lf 129205167055019) (lf 963869282746941492) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912791199888) (lf 972885280778911752) (lf 114912791199888) (lf 114912791199888)) (node (lf 3178801) (lf 7674755358550294872112) (lf 3178801) (lf 3178801))) (node (node (lf 1543675923) (lf 8633895967397272535068) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 102262635036730) (lf 12550840499) (lf 12550840499)) (node (lf 120410617757850) (lf 909808493555531796) (lf 120410617757850) (lf 120410617757850)) (lf 3506539)) (node (node (lf 87421711769747) (lf 7527091329569755938856) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819243169) (lf 1026932873280389196) (lf 12819243169) (lf 12819243169)) (node (lf 15638233256) (lf 999907975236206614) (lf 15638233256) (lf 15638233256)) (lf 1026913080728420363)) (node (node (lf 55528894308389) (lf 8043699245025388494892) (lf 55528894308389) (lf 55528894308389)) (node (lf 129206375243971) (lf 5682263782215928414216) (lf 129206375243971) (lf 129206375243971)) (node (lf 210014640652350) (lf 7453250307880231714852) (lf 210014640652350) (lf 210014640652350)) (lf 125353386246244))) (node (node (node (lf 94568470151309) (lf 981868288496320536) (lf 94568470151309) (lf 94568470151309)) (node (lf 97318390292621) (lf 1053941275965571124) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 666609712141336588) (lf 1744981) (lf 1744981)) (node (lf 3473723) (lf 8781541996272953114686) (lf 3473723) (lf 3473723))) (node (node (lf 83418980840614172431630340) (lf 8412634117704157593628) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228309031) (lf 963882476215304264) (lf 4228309031) (lf 4228309031)) (node (lf 6510338127) (lf 972886381095862292) (lf 6510338127) (lf 6510338127)) (lf 3424633)) (node (node (lf 15944730714125) (lf 1053934678895558696) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 1053958868151566420) (lf 14161633475) (lf 14161633475)) (node (lf 130857655943338) (lf 1044923084815204378) (lf 130857655943338) (lf 130857655943338)) (lf 954863185621057590)) (node (node (lf 56628540203047) (lf 981879284820557868) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167996941) (lf 1071931485487022088) (lf 5167996941) (lf 5167996941)) (node (lf 3326217) (lf 1044928583178731558) (lf 3326217) (lf 3326217)) (lf 6641584554839210524696)))) (node (node (node (node (lf 1597587) (lf 7527082313574408159256) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 7527109350565335220276) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 7453223270889304653832) (lf 7449731147) (lf 7449731147)) (node (lf 3162395) (lf 8781559997477323096102) (lf 3162395) (lf 3162395))) (node (node (lf 1433735) (lf 756690506150641692) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 918834385984782390) (lf 11879702695) (lf 11879702695)) (node (lf 135804653084887) (lf 127552744243212) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293515) (lf 8191291226307494019142) (lf 3293515) (lf 3293515))) (node (node (lf 84023517438318590189256710) (lf 85768752857116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120606745) (lf 125351037239368) (lf 8120606745) (lf 8120606745)) (node (lf 6913040483) (lf 118757993480214) (lf 6913040483) (lf 6913040483)) (lf 810731504870522904)) (node (node (lf 6375596055) (lf 8634058103580927934504) (lf 6375596055) (lf 6375596055)) (node (lf 47834057990211) (lf 119853613318234) (lf 47834057990211) (lf 47834057990211)) (node (lf 24696963120) (lf 8781650062872800903194) (lf 24696963120) (lf 24696963120)) (lf 112157031759883))) (node (node (node (lf 1630343) (lf 819738703118647320) (lf 1630343) (lf 1630343)) (node (lf 1044931881915957384) (lf 8412634130898297126964) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 53331750412365) (lf 7674638242969750470664) (lf 53331750412365) (lf 53331750412365)) (node (lf 3227943) (lf 972888581595545642) (lf 3227943) (lf 3227943))) (node (node (lf 9731940489) (lf 810733701276532764) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 981884782378696758) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 8781532961585907662860) (lf 1794139) (lf 1794139)) (node (lf 3391845) (lf 1044957173300052048) (lf 3391845) (lf 3391845))) (node (node (lf 119307280490633) (lf 810740296735686696) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 963882476886474828) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 909831583300042774) (lf 128108474179749) (lf 128108474179749)) (lf 85770967449628)) (node (node (lf 10805829785) (lf 7822239236948668891180) (lf 10805829785) (lf 10805829785)) (node (lf 44535120437257) (lf 125352379465828) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147479) (lf 1044943975939096608) (lf 8121147479) (lf 8121147479)) (lf 117656804851798))) (node (node (node (lf 352267) (lf 918817894920978456) (lf 352267) (lf 352267)) (node (lf 128655344107691) (lf 981883681256456244) (lf 128655344107691) (lf 128655344107691)) (node (lf 5839167571) (lf 1044943974328483848) (lf 5839167571) (lf 5839167571)) (node (lf 3375413) (lf 1044949474571059248) (lf 3375413) (lf 3375413))) (node (node (lf 12013707411) (lf 837755300651417628) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 8043735281518988918842) (lf 12550824083) (lf 12550824083)) (node (lf 745549) (lf 7453178241490100633620) (lf 745549) (lf 745549)) (lf 3408241)) (node (node (lf 120407060603027) (lf 819747497601056808) (lf 120407060603027) (lf 120407060603027)) (node (lf 12752126112) (lf 963886874932985940) (lf 12752126112) (lf 12752126112)) (node (lf 15638233256) (lf 118760812396566) (lf 15638233256) (lf 15638233256)) (lf 94567060668460)) (node (node (lf 99517413531813) (lf 8043735273822407524396) (lf 99517413531813) (lf 99517413531813)) (node (lf 129207314800843) (lf 1044916486537379848) (lf 129207314800843) (lf 129207314800843)) (node (lf 3187075) (lf 972874287541518372) (lf 3187075) (lf 3187075)) (lf 128651921129578))) (node (node (node (lf 112161730035853) (lf 83569729601560) (lf 112161730035853) (lf 112161730035853)) (node (lf 96768634470564) (lf 7822257256844736544822) (lf 96768634470564) (lf 96768634470564)) (node (lf 117112149942421) (lf 6124985642184786214924) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244351) (lf 999917877283504190) (lf 3244351) (lf 3244351))) (node (node (lf 99516339626131) (lf 7896161312436369653788) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 1053954470104891464) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376054815) (lf 1044949472692011028) (lf 6376054815) (lf 6376054815)) (lf 3539321)) (node (node (lf 88521223397517) (lf 918826689403387944) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 1053958868151615572) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960551) (lf 7453277323980437848090) (lf 7449960551) (lf 7449960551)) (lf 1026920779659116598)) (node (node (lf 88859811120685952419553286) (lf 94566053838892) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 7010456377123196321800) (lf 114912724082885) (lf 114912724082885)) (node (lf 3260685) (lf 1044931881713664038) (lf 3260685) (lf 3260685)) (lf 7822176175558769311768))))) (node (node (node (node (node (lf 286725) (lf 8633832914803465977880) (lf 286725) (lf 286725)) (node (lf 100066833784966) (lf 819754093060210740) (lf 100066833784966) (lf 100066833784966)) (node (lf 936861435992506508) (lf 6051252706886319079432) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3260687) (lf 7305793449980110340134) (lf 3260687) (lf 3260687))) (node (node (lf 385035) (lf 1026904285978066968) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 954863182198407222) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 7305577262904345001996) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162439) (lf 7674755369545411149892) (lf 3162439) (lf 3162439))) (node (node (lf 117110136316053) (lf 8634031075386093895708) (lf 117110136316053) (lf 117110136316053)) (node (lf 135252682399922) (lf 1026937269984591944) (lf 135252682399922) (lf 135252682399922)) (node (lf 1004422578034032798) (lf 1071984264596013076) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3383707)) (node (node (lf 86321998758028) (lf 8043735271623384268840) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840311491) (lf 981902373356781654) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927727) (lf 7674755346455666966554) (lf 7449927727) (lf 7449927727)) (lf 102263642062906))) (node (node (node (lf 4630585349) (lf 810731502655930392) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402149) (lf 954862082686779444) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027448519) (lf 7231871349203642138632) (lf 14027448519) (lf 14027448519)) (node (lf 3326235) (lf 999917875672891430) (lf 3326235) (lf 3326235))) (node (node (lf 927837191354318982) (lf 7527046286976412385308) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 954863183003811894) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621101266) (lf 7231871351402665394188) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3359063) (lf 1071975471858434118) (lf 3359063) (lf 3359063))) (node (node (lf 13745439023113) (lf 1053928081826037788) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 125352379449416) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772459235) (lf 891803990382395414) (lf 15772459235) (lf 15772459235)) (lf 83571944194072)) (node (node (lf 12819095707) (lf 92367030583336) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 1026940569861783642) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1666396739890462770) (lf 7453250305681208459296) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 116557293027412))) (node (node (node (lf 79791760533807327459983364) (lf 963853888912949272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 8043735278220454035508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448841) (lf 7453340364479616499720) (lf 5436448841) (lf 5436448841)) (node (lf 3195179) (lf 1044949474168406058) (lf 3195179) (lf 3195179))) (node (node (lf 11879456905) (lf 819740898920677404) (lf 11879456905) (lf 11879456905)) (node (lf 11879653521) (lf 1026920778652483638) (lf 11879653521) (lf 11879653521)) (node (lf 6107521051) (lf 1044949472155140108) (lf 6107521051) (lf 6107521051)) (node (lf 3408231) (lf 1071984269562069086) (lf 3408231) (lf 3408231))) (node (node (lf 118757994471560) (lf 810740298346299432) (lf 118757994471560) (lf 118757994471560)) (node (lf 11732412989545260630046) (lf 8634058123372137234508) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 127558718357668) (lf 891820483057057814) (lf 127558718357668) (lf 127558718357668)) (lf 85770967646236)) (node (node (lf 725166411895472272) (lf 7822257251347178405932) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 99740291179273090748661770) (lf 5903588682303826657288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798679) (lf 999917875270238240) (lf 7986798679) (lf 7986798679)) (lf 119855828107354))) (node (node (node (lf 81000833945388945089052676) (lf 8634031073187070640152) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1026919677798645812) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 1044949471886704648) (lf 14295916739) (lf 14295916739)) (node (lf 3178809) (lf 1071984266475061296) (lf 3178809) (lf 3178809))) (node (node (lf 1220629) (lf 1026906483658915868) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 981886981401952314) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 696397) (lf 7453232284685629177876) (lf 696397) (lf 696397)) (lf 3391859)) (node (node (lf 981871590655615122) (lf 918826688061177896) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 13356277955) (lf 981901273442500692) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545428901930) (lf 127557308121110) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 963869285364187188)) (node (node (lf 125355869667493) (lf 8043744281021662281772) (lf 125355869667493) (lf 125355869667493)) (node (lf 1053962173398212802) (lf 855758700152012808) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 3318163) (lf 972891879727824932) (lf 3318163) (lf 3318163)) (lf 702645109585575960)))) (node (node (node (node (lf 548875) (lf 7822194189957278826520) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 8043600170231632674868) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 7305631303900850290696) (lf 1695823) (lf 1695823)) (node (lf 3195157) (lf 7674737338654227218470) (lf 3195157) (lf 3195157))) (node (node (lf 647215) (lf 6641584557038233780252) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 1026920777310076982) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 8191020978444014092300) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293511) (lf 1044949475913236548) (lf 3293511) (lf 3293511))) (node (node (lf 954862087250813074) (lf 963856090218020892) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3691421721) (lf 117654187327560) (lf 3691421721) (lf 3691421721)) (node (lf 1004422578034032798) (lf 891797393312530454) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3506559)) (node (node (lf 2214846487) (lf 8634031081983163662376) (lf 2214846487) (lf 2214846487)) (node (lf 125358017388738) (lf 117655798022230) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040935598) (lf 8781559990880253329434) (lf 16040935598) (lf 16040935598)) (lf 9060483144))) (node (node (node (lf 1105927) (lf 819738699897421848) (lf 1105927) (lf 1105927)) (node (lf 97318121808009) (lf 1026919677798449204) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966972619) (lf 972868788104249352) (lf 14966972619) (lf 14966972619)) (node (lf 3277089) (lf 972874287944171562) (lf 3277089) (lf 3277089))) (node (node (lf 3288473613) (lf 8633850931400998748188) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 954863184614424630) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441764505) (lf 972870987395973132) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178845) (lf 1044949476315889738) (lf 3178845) (lf 3178845))) (node (node (lf 1677910025) (lf 7822194198753371848744) (lf 1677910025) (lf 1677910025)) (node (lf 105015911276699) (lf 8043735291414593568844) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 999890383049900054) (lf 1876069) (lf 1876069)) (lf 83571944390680)) (node (node (lf 10625473221738958618640) (lf 7527082324569524437036) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 113263053914246) (lf 125351171489888) (lf 113263053914246) (lf 113263053914246)) (node (lf 1859795) (lf 7305793446681575456800) (lf 1859795) (lf 1859795)) (lf 981902375571374166))) (node (node (node (lf 92919001391241) (lf 83569729404952) (lf 92919001391241) (lf 92919001391241)) (node (lf 102816082665643) (lf 8634031088580233429044) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553310987325458780586000) (lf 8781505937789120135176) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3391789) (lf 7453340386469849055280) (lf 3391789) (lf 3391789))) (node (node (lf 14027202705) (lf 8043600157037493141532) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 954865381221662778) (lf 3959857203) (lf 3959857203)) (node (lf 122060489244874) (lf 1071984264059142156) (lf 122060489244874) (lf 122060489244874)) (lf 3391851)) (node (node (lf 85231410240267290920763402) (lf 810740299956912168) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292335) (lf 1053954470105055308) (lf 12819292335) (lf 12819292335)) (node (lf 13208400238163494748198) (lf 909835981346619414) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 954855489039663144)) (node (node (lf 1351717) (lf 94564443029548) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 972854494452875272) (lf 120410416455883) (lf 120410416455883)) (node (lf 25233924214) (lf 1071984265401319456) (lf 25233924214) (lf 25233924214)) (lf 128651921014880))) (node (node (node (lf 112710479126669) (lf 8412679151501408124952) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 1026919677932896308) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134419) (lf 1071975467697684488) (lf 14430134419) (lf 14430134419)) (node (lf 3309881) (lf 7674737351848366751806) (lf 3309881) (lf 3309881))) (node (node (lf 46732801187861) (lf 7822338307344378200092) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517749035156) (lf 1026922977675739194) (lf 99517749035156) (lf 99517749035156)) (node (lf 1826911) (lf 1044939577087213588) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 1286173) (lf 92365419773992) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 981901275053113428) (lf 13624729795) (lf 13624729795)) (node (lf 129207851638955) (lf 127558247759894) (lf 129207851638955) (lf 129207851638955)) (lf 1053941277911760948)) (node (node (lf 1368103) (lf 981879283209945132) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 936823494652641288) (lf 44535388921869) (lf 44535388921869)) (node (lf 3227913) (lf 1044957170347261988) (lf 3227913) (lf 3227913)) (lf 702645111598841880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774702706844860440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 8633895980591412068404) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 1044923083607244808) (lf 7449747535) (lf 7449747535)) (node (lf 3277079) (lf 972888581327110182) (lf 3277079) (lf 3277079))) (node (node (lf 1433745) (lf 8043537106642709839900) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 7822338321638029361206) (lf 7449468967) (lf 7449468967)) (node (lf 122610110882003) (lf 891789696731103244) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162443) (lf 8191264204709729747014) (lf 3162443) (lf 3162443))) (node (node (lf 47830836387863) (lf 8634058096983858167836) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120623129) (lf 119853613269064) (lf 8120623129) (lf 8120623129)) (node (lf 6510223393) (lf 891800691847462934) (lf 6510223393) (lf 6510223393)) (lf 702645113813434392)) (node (node (lf 4228112411) (lf 963862687287787560) (lf 4228112411) (lf 4228112411)) (node (lf 56629748359235) (lf 1053959967663243350) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407344681134) (lf 999917874867585050) (lf 131407344681134) (lf 131407344681134)) (lf 9060679752))) (node (node (node (lf 581639) (lf 8412535036313332006936) (lf 581639) (lf 581639)) (node (lf 792726454291169416) (lf 7822338320538517733428) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 7674611221371986198536) (lf 16040845519) (lf 16040845519)) (node (lf 3309861) (lf 7453376411968333201450) (lf 3309861) (lf 3309861))) (node (node (lf 3288604689) (lf 7527082315773431414812) (lf 3288604689) (lf 3288604689)) (node (lf 3288702993) (lf 981884780768084022) (lf 3288702993) (lf 3288702993)) (node (lf 119311374647448) (lf 972874285930905612) (lf 119311374647448) (lf 119311374647448)) (node (lf 3490145) (lf 999917878491463760) (lf 3490145) (lf 3490145))) (node (node (lf 2214797321) (lf 774711502937882664) (lf 2214797321) (lf 2214797321)) (node (lf 104466155454618) (lf 8634031101774372962380) (lf 104466155454618) (lf 104466155454618)) (node (lf 1603336999258325028) (lf 891809487940616214) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 954848891969896476)) (node (node (lf 10625756950164750401552) (lf 8412526040109193527340) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 44535120453701) (lf 8053899360) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023543) (lf 7453376406470775062560) (lf 2023543) (lf 2023543)) (lf 117654589980679))) (node (node (node (lf 92369178402950) (lf 8043699234030272217112) (lf 92369178402950) (lf 92369178402950)) (node (lf 102266259734699) (lf 8412679166894570913844) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027440272) (lf 1044942874816839688) (lf 14027440272) (lf 14027440272)) (node (lf 3211569) (lf 1044946176036126768) (lf 3211569) (lf 3211569))) (node (node (lf 1812111379) (lf 819740902141902876) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 8043699252721969889338) (lf 12148170899) (lf 12148170899)) (node (lf 999919527894007962) (lf 936830091722407956) (lf 999919527894007962) (lf 999919527894007962)) (lf 3539307)) (node (node (lf 102815008792731) (lf 7822239234749645635624) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564849) (lf 112158239932492) (lf 1564849) (lf 1564849)) (node (lf 15638233256) (lf 127556636950550) (lf 15638233256) (lf 15638233256)) (lf 92368037412904)) (node (node (lf 55528894341157) (lf 918828888426643500) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 5903624711100845686792) (lf 129207314784459) (lf 129207314784459)) (node (lf 210014640521278) (lf 972870989006585892) (lf 210014640521278) (lf 210014640521278)) (lf 128649974824971))) (node (node (node (lf 112160656195725) (lf 8634058094784834912280) (lf 112160656195725) (lf 112160656195725)) (node (lf 95119232770189) (lf 98964100399156) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704818709) (lf 5682263784414951669772) (lf 5704818709) (lf 5704818709)) (node (lf 3522875) (lf 972891881472655422) (lf 3522875) (lf 3522875))) (node (node (lf 86321931657363) (lf 918820092736274460) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228309015) (lf 981896874993221704) (lf 4228309015) (lf 4228309015)) (node (lf 6376087639) (lf 1044943975133790228) (lf 6376087639) (lf 6376087639)) (lf 3449251)) (node (node (lf 18143888187405) (lf 92367030386728) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 116556286394452) (lf 15235375299) (lf 15235375299)) (node (lf 129207784521898) (lf 7453223280784909303834) (lf 129207784521898) (lf 129207784521898)) (lf 963870384875814966)) (node (node (lf 88858040197222780681601030) (lf 1026915279752134700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436448837) (lf 5903651732698609958920) (lf 5436448837) (lf 5436448837)) (node (lf 3178765) (lf 7453277330577507614758) (lf 3178765) (lf 3178765)) (lf 6715371531134182948888)))) (node (node (node (node (lf 13020315782) (lf 7822230218754297856024) (lf 13020315782) (lf 13020315782)) (node (lf 2751766537) (lf 7822257255745224917044) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 7674584199774221926408) (lf 6375989319) (lf 6375989319)) (node (lf 3195163) (lf 972891879862042662) (lf 3195163) (lf 3195163))) (node (node (lf 1695879) (lf 8633832917002489233436) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 8412634131997808754742) (lf 12819243183) (lf 12819243183)) (node (lf 135804250415303) (lf 7453178237092054122508) (lf 135804250415303) (lf 135804250415303)) (node (lf 3342667) (lf 1044949476047454278) (lf 3342667) (lf 3342667))) (node (node (lf 84023517546408279848181766) (lf 1053928081825988636) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120508441) (lf 6845890632) (lf 8120508441) (lf 8120508441)) (node (lf 7181475939) (lf 127554086502422) (lf 7181475939) (lf 7181475939)) (lf 819738704125280280)) (node (node (lf 6375858207) (lf 981877085797302312) (lf 6375858207) (lf 6375858207)) (node (lf 56630151012419) (lf 1053962166686449754) (lf 56630151012419) (lf 56630151012419)) (node (lf 24696717360) (lf 7453223284083444187168) (lf 24696717360) (lf 24696717360)) (lf 112159246712908))) (node (node (node (lf 1122313) (lf 837753098406936600) (lf 1122313) (lf 1122313)) (node (lf 1044931881915941000) (lf 918833286875807796) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436465229) (lf 972874285662470152) (lf 5436465229) (lf 5436465229)) (node (lf 3260711) (lf 8191264189316566958122) (lf 3260711) (lf 3260711))) (node (node (lf 10805715085) (lf 8412526031313100505116) (lf 10805715085) (lf 10805715085)) (node (lf 11879702697) (lf 1026920777310273590) (lf 11879702697) (lf 11879702697)) (node (lf 6376087635) (lf 972886380558991372) (lf 6376087635) (lf 6376087635)) (node (lf 3424613) (lf 1071984268622544976) (lf 3424613) (lf 3424613))) (node (node (lf 119307817394313) (lf 7527082322370501181480) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576148511) (lf 963882477289128012) (lf 34638576148511) (lf 34638576148511)) (node (lf 127558718603460) (lf 936853181466918934) (lf 127558718603460) (lf 127558718603460)) (lf 85768349646859)) (node (node (lf 88521223381137) (lf 8043600165833586163756) (lf 88521223381137) (lf 88521223381137)) (node (lf 1477224663142154308) (lf 1053967665184194660) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8121147447) (lf 7674755349754201849888) (lf 8121147447) (lf 8121147447)) (lf 119855827910746))) (node (node (node (lf 614411) (lf 8043735262827291246616) (lf 614411) (lf 614411)) (node (lf 128655344124075) (lf 8412697181293080428596) (lf 128655344124075) (lf 128655344124075)) (node (lf 6107619411) (lf 7674755336560062316552) (lf 6107619411) (lf 6107619411)) (node (lf 3391797) (lf 999917876343980080) (lf 3391797) (lf 3391797))) (node (node (lf 14161191059) (lf 918820090991411228) (lf 14161191059) (lf 14161191059)) (node (lf 837769598330101906) (lf 954865382027067450) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 745501) (lf 7453205263087864905748) (lf 745501) (lf 745501)) (lf 3441009)) (node (node (lf 120409073885339) (lf 8412535045109425029160) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 8412679184486756958292) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 127556905418774) (lf 1925227) (lf 1925227)) (lf 819754097288069172)) (node (node (lf 125905692598437) (lf 954857685445673004) (lf 125905692598437) (lf 125905692598437)) (node (lf 129207314768067) (lf 693629111150755848) (lf 129207314768067) (lf 129207314768067)) (node (lf 3195139) (lf 1044931881579446308) (lf 3195139) (lf 3195139)) (lf 6198808653873847435288))) (node (node (node (lf 139275) (lf 1053925882802733080) (lf 139275) (lf 139275)) (node (lf 96768634470540) (lf 837769592691966006) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311307415701) (lf 6272559594774731063308) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277119) (lf 127557845893182) (lf 3277119) (lf 3277119))) (node (node (lf 117108525670547) (lf 8043735265026314502172) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841255) (lf 112158239719496) (lf 105015642841255) (lf 105015642841255)) (node (lf 105784551419033653416149022) (lf 999917874464931860) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3187075)) (node (node (lf 86322065875085) (lf 8412634124301227360296) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 116556286443604) (lf 55530505183301) (lf 55530505183301)) (node (lf 909419) (lf 7453340374375221149722) (lf 909419) (lf 909419)) (lf 100064618659894)) (node (node (lf 88859811120685952352403462) (lf 1026915281094344748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 7453178234893030866952) (lf 114912724082829) (lf 114912724082829)) (node (lf 3293453) (lf 7453340380972290916390) (lf 3293453) (lf 3293453)) (lf 8043537104443686584344))))) (node (node (node (node (node (lf 548869) (lf 756688308335345688) (lf 548869) (lf 548869)) (node (lf 819750800968704134) (lf 7527091336166825705524) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114362968260748) (lf 6125039683181291503624) (lf 114362968260748) (lf 114362968260748)) (node (lf 3293455) (lf 7453367402570055188518) (lf 3293455) (lf 3293455))) (node (node (lf 385031) (lf 83570937610264) (lf 385031) (lf 385031)) (node (lf 3288719399) (lf 963870381587365942) (lf 3288719399) (lf 3288719399)) (node (lf 118761551593620) (lf 7453151215494289850380) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211591) (lf 1044946177378304068) (lf 3211591) (lf 3211591))) (node (node (lf 117110136348821) (lf 954848890963263516) (lf 117110136348821) (lf 117110136348821)) (node (lf 135252212596902) (lf 116555078336584) (lf 135252212596902) (lf 135252212596902)) (node (lf 122610177982622) (lf 720660604922314774) (lf 122610177982622) (lf 122610177982622)) (lf 3408255)) (node (node (lf 87971467526284) (lf 954855486422417448) (lf 87971467526284) (lf 87971467526284)) (node (lf 125908377182403) (lf 981902374564741206) (lf 125908377182403) (lf 125908377182403)) (node (lf 909391) (lf 972888580521803802) (lf 909391) (lf 909391)) (lf 112159246352456))) (node (node (node (lf 1409392645) (lf 8633886957998994522136) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824393) (lf 963869282075738164) (lf 97318121824393) (lf 97318121824393)) (node (lf 14966989007) (lf 7305658325498614562824) (lf 14966989007) (lf 14966989007)) (node (lf 3178785) (lf 127557845696550) (lf 3178785) (lf 3178785))) (node (node (lf 1187857) (lf 7822194192156302082076) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 8412670160794827784246) (lf 12819226791) (lf 12819226791)) (node (lf 1108004270019068102) (lf 7453232280287582666764) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3490135) (lf 1044957172628963398) (lf 3490135) (lf 3490135))) (node (node (lf 1677910037) (lf 85769960865820) (lf 1677910037) (lf 1677910037)) (node (lf 1414164371814629418) (lf 128649974825032) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789635) (lf 909818389160312854) (lf 15369789635) (lf 15369789635)) (lf 1026904286984699928)) (node (node (lf 14966579355) (lf 1026913082071089192) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 1053962166686498906) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023651) (lf 7453277327278972731424) (lf 2023651) (lf 2023651)) (lf 116554675683339))) (node (node (node (lf 79791760605864921497911300) (lf 981868287690866712) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 954862083492184116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223437) (lf 7674701293364533772296) (lf 6510223437) (lf 6510223437)) (node (lf 3244331) (lf 999917875941326890) (lf 3244331) (lf 3244331))) (node (node (lf 14026940553) (lf 7527091322972686172188) (lf 14026940553) (lf 14026940553)) (node (lf 797232803100295312) (lf 1053942375477198902) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232909840411) (lf 999917873928060940) (lf 52232909840411) (lf 52232909840411)) (lf 3424615)) (node (node (lf 972865490711117960) (lf 8412526037910170271784) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325111) (lf 981896877006602316) (lf 12819325111) (lf 12819325111)) (node (lf 61029808136231) (lf 909834881834975254) (lf 61029808136231) (lf 61029808136231)) (lf 810740300963545128)) (node (node (lf 2617548835) (lf 837764095133827116) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 7231754255613330292744) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7986667575) (lf 127557845647392) (lf 7986667575) (lf 7986667575)) (lf 125353386082400))) (node (node (node (lf 81000834017446539126980612) (lf 954846691940007960) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 98962892390452) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 8781587002582412951560) (lf 14295916691) (lf 14295916691)) (node (lf 3211577) (lf 7305793463174249873470) (lf 3211577) (lf 3211577))) (node (node (lf 29139004497941) (lf 85768752660508) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 1026922976333529146) (lf 99517816152213) (lf 99517816152213)) (node (lf 696349) (lf 1044926382947483668) (lf 696349) (lf 696349)) (lf 3424627)) (node (node (lf 981886983952629915) (lf 954855485617012776) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 13624713411) (lf 8412697198885266473044) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 1071971067906097174) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981883683873701940)) (node (node (lf 125356406538405) (lf 963864884700430380) (lf 125356406538405) (lf 125356406538405)) (node (lf 1679437) (lf 882780298318888968) (lf 1679437) (lf 1679437)) (node (lf 3350935) (lf 1044949473765752868) (lf 3350935) (lf 3350935)) (lf 7822122132363240767512)))) (node (node (node (node (lf 286739) (lf 8043555118842196099096) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 819754094670823476) (lf 2751782949) (lf 2751782949)) (node (lf 5436465227) (lf 7453205256490795139080) (lf 5436465227) (lf 5436465227)) (node (lf 3162391) (lf 8191246172719034187814) (lf 3162391) (lf 3162391))) (node (node (lf 81605370723245044590002182) (lf 6715371533333206204444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 100062403821622) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672326) (lf 1044916486805815308) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3342663) (lf 127557845942340) (lf 3342663) (lf 3342663))) (node (node (lf 954862087519248530) (lf 981870487116922908) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120623157) (lf 1026938369496236104) (lf 8120623157) (lf 8120623157)) (node (lf 6510338129) (lf 909811792090447894) (lf 6510338129) (lf 6510338129)) (lf 3539327)) (node (node (lf 4228128799) (lf 954855488033030184) (lf 4228128799) (lf 4228128799)) (node (lf 125358554259650) (lf 1026938369630568534) (lf 125358554259650) (lf 125358554259650)) (node (lf 131407344681134) (lf 972891879056736282) (lf 131407344681134) (lf 131407344681134)) (lf 125353386082376))) (node (node (node (lf 73735) (lf 7527091320773662916632) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 98962892193844) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040714443) (lf 1044926382142177288) (lf 16040714443) (lf 16040714443)) (node (lf 3293473) (lf 1044931881982099498) (lf 3293473) (lf 3293473))) (node (node (lf 2214731785) (lf 774704905868115996) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 8043744286519220420662) (lf 1450033) (lf 1450033)) (node (lf 14564376788) (lf 1044928581433901068) (lf 14564376788) (lf 14564376788)) (node (lf 3277151) (lf 127557845991498) (lf 3277151) (lf 3277151))) (node (node (lf 18143619751945) (lf 7895981175048344272936) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911211163) (lf 954875277631717452) (lf 105015911211163) (lf 105015911211163)) (node (lf 195719848542276) (lf 127554489204758) (lf 195719848542276) (lf 195719848542276)) (lf 756690508365234204)) (node (node (lf 87046200935750735069642768) (lf 7822230229749414133804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117661100425350) (lf 1053967664244621408) (lf 117661100425350) (lf 117661100425350)) (node (lf 1859763) (lf 7674728328156437577760) (lf 1859763) (lf 1859763)) (lf 117654187327495))) (node (node (node (lf 756688309946753158) (lf 1053925882802536472) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 129204361732267) (lf 954862085102796852) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027440332) (lf 7453367386077380771848) (lf 14027440332) (lf 14027440332)) (node (lf 3440941) (lf 7453376415266868084784) (lf 3440941) (lf 3440941))) (node (node (lf 7674638256168252833928) (lf 819740900531290140) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 981886979388538938) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244826) (lf 720657306387398676) (lf 122060489244826) (lf 122060489244826)) (lf 3441003)) (node (node (lf 85232590831888008332066826) (lf 6863008542915004121128) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292319) (lf 112158239883340) (lf 12819292319) (lf 12819292319)) (node (lf 13208400242012120989734) (lf 936857579513495574) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 92368037216296)) (node (node (lf 29140078370853) (lf 1053936877918814252) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206509478091) (lf 1044912088490803208) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449862207) (lf 7453232293481722200100) (lf 7449862207) (lf 7449862207)) (lf 9060679776))) (node (node (node (lf 112711552868493) (lf 963853891194765336) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 8634103146174271488052) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569923) (lf 1044957168468213768) (lf 14698569923) (lf 14698569923)) (node (lf 3359035) (lf 972886383914434622) (lf 3359035) (lf 3359035))) (node (node (lf 83417800140907063963435012) (lf 8043699236229295472668) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148048020) (lf 102262635282490) (lf 12148048020) (lf 12148048020)) (node (lf 6510338139) (lf 7453367392674450538516) (lf 6510338139) (lf 6510338139)) (lf 3375481)) (node (node (lf 18143888236565) (lf 1026913080728682536) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 1026937269984690260) (lf 14161600707) (lf 14161600707)) (node (lf 130857656139978) (lf 130857453862934) (lf 130857656139978) (lf 130857656139978)) (lf 98965107179572)) (node (node (lf 56628003282983) (lf 981879283612598316) (lf 56628003282983) (lf 56628003282983)) (node (lf 5167996997) (lf 118756382785544) (lf 5167996997) (lf 5167996997)) (node (lf 3260681) (lf 1071984265669754916) (lf 3260681) (lf 3260681)) (lf 702645112806801432)))) (node (node (node (node (lf 1204359) (lf 6715425574329711493144) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 819754096281436212) (lf 2751782921) (lf 2751782921)) (node (lf 5302214727) (lf 6125057697579801018376) (lf 5302214727) (lf 5302214727)) (node (lf 3293463) (lf 8191264187117543702566) (lf 3293463) (lf 3293463))) (node (node (lf 1695889) (lf 756690505747988508) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 7896125297933001785398) (lf 7449600047) (lf 7449600047)) (node (lf 119311441748167) (lf 909804095509020684) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195211) (lf 1044946177512521798) (lf 3195211) (lf 3195211))) (node (node (lf 47832447000599) (lf 981870488727535644) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557105689) (lf 1053962166686400584) (lf 3557105689) (lf 3557105689)) (node (lf 1585320401457250336) (lf 909815090625380374) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 756688309341978648)) (node (node (lf 6375596059) (lf 981877084186689576) (lf 6375596059) (lf 6375596059)) (node (lf 56630151028807) (lf 117655798071382) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449747505) (lf 127557845598234) (lf 7449747505) (lf 7449747505)) (lf 112156629106695))) (node (node (node (lf 1122439) (lf 819738701910687768) (lf 1122439) (lf 1122439)) (node (lf 1044931881915957412) (lf 8043699249423435006004) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1712209) (lf 1044928581165465608) (lf 1712209) (lf 1712209)) (node (lf 3162407) (lf 1044943976610185258) (lf 3162407) (lf 3162407))) (node (node (lf 5436088337) (lf 7822230220953321111580) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 8412697182392592056374) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564376728) (lf 1044931879968833548) (lf 14564376728) (lf 14564376728)) (node (lf 3514795) (lf 127557846040656) (lf 3514795) (lf 3514795))) (node (node (lf 88520954912905) (lf 6715425583125804515368) (lf 88520954912905) (lf 88520954912905)) (node (lf 104466155389082) (lf 954875279242330188) (lf 104466155389082) (lf 104466155389082)) (node (lf 195719848296484) (lf 909823886718533654) (lf 195719848296484) (lf 195719848296484)) (lf 963856091224653852)) (node (node (lf 88521357631641) (lf 810742498980167724) (lf 88521357631641) (lf 88521357631641)) (node (lf 40136939708425) (lf 128650914381920) (lf 40136939708425) (lf 40136939708425)) (node (lf 991351) (lf 7674737335355692335136) (lf 991351) (lf 991351)) (lf 117656804704342))) (node (node (node (lf 106507) (lf 918817893310365720) (lf 106507) (lf 106507)) (node (lf 128654538801323) (lf 8634040095779488186420) (lf 128654538801323) (lf 128654538801323)) (node (lf 14027423888) (lf 972886380290555912) (lf 14027423888) (lf 14027423888)) (node (lf 3244337) (lf 8781560002974881234992) (lf 3244337) (lf 3244337))) (node (node (lf 1812127763) (lf 837755297430192156) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 918836585008037946) (lf 12550856883) (lf 12550856883)) (node (lf 794715) (lf 118757188091924) (lf 794715) (lf 794715)) (lf 3285391)) (node (node (lf 120407194837147) (lf 7896026211044618059816) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564833) (lf 1053954471044661324) (lf 1564833) (lf 1564833)) (node (lf 15638233256) (lf 1071965570347876374) (lf 15638233256) (lf 15638233256)) (lf 954857684640038919)) (node (node (lf 88253503491431971867082756) (lf 918828890037256236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410416439491) (lf 7674512142180183867400) (lf 120410416439491) (lf 120410416439491)) (node (lf 210014103650366) (lf 1044928583044513828) (lf 210014103650366) (lf 210014103650366)) (lf 9060679782))) (node (node (node (lf 112161729937549) (lf 981868289704280088) (lf 112161729937549) (lf 112161729937549)) (node (lf 97318390243469) (lf 1053941276905127988) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 5903624713299868942348) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162431) (lf 1044949475510583358) (lf 3162431) (lf 3162431))) (node (node (lf 99516071190675) (lf 8633995046589074866204) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691307031) (lf 112156629106760) (lf 3691307031) (lf 3691307031)) (node (lf 6376087631) (lf 7674755343157132083220) (lf 6376087631) (lf 6376087631)) (lf 3473785)) (node (node (lf 2214830093) (lf 7822338313941447966760) (lf 2214830093) (lf 2214830093)) (node (lf 8338874188302428700867) (lf 8634103163766457532500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071985919098699946) (lf 7453232287984164061210) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 100064618610742)) (node (node (lf 88859811084653856798556166) (lf 94564845879340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 6051225685288554807304) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195149) (lf 7674638259462424887334) (lf 3195149) (lf 3195149)) (lf 6862945483724127797272)))) (node (node (node (node (lf 872488965) (lf 8043591147639215128600) (lf 872488965) (lf 872488965)) (node (lf 3288670217) (lf 837768493180338228) (lf 3288670217) (lf 3288670217)) (node (lf 7449731143) (lf 972867688592605192) (lf 7449731143) (lf 7449731143)) (node (lf 3244315) (lf 8191291208715307974694) (lf 3244315) (lf 3244315))) (node (node (lf 1433759) (lf 756690507358601244) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 8633995060882726027318) (lf 16040468655) (lf 16040468655)) (node (lf 135804653068487) (lf 7453205258689818394636) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244369) (lf 8781587036667273412678) (lf 3244369) (lf 3244369))) (node (node (lf 84023517546408279781031942) (lf 85769960816668) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1405152774043533336) (lf 128649974775880) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 7181492323) (lf 765702099425329174) (lf 7181492323) (lf 7181492323)) (lf 83571943997464)) (node (node (lf 10805829787) (lf 1026913080728879144) (lf 10805829787) (lf 10805829787)) (node (lf 56630687948871) (lf 119854821277786) (lf 56630687948871) (lf 56630687948871)) (node (lf 974947) (lf 1044925284241145888) (lf 974947) (lf 974947)) (lf 981901273039798279))) (node (node (node (lf 40133852209157) (lf 837753101628162072) (lf 40133852209157) (lf 40133852209157)) (node (lf 1400875) (lf 8633995059783214399540) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 1044931879700398088) (lf 53331750412361) (lf 53331750412361)) (node (lf 3309863) (lf 1044946175633473578) (lf 3309863) (lf 3309863))) (node (node (lf 11879456909) (lf 810733701679185948) (lf 11879456909) (lf 11879456909)) (node (lf 11879686313) (lf 100062404018230) (lf 11879686313) (lf 11879686313)) (node (lf 6376087627) (lf 972888579582279692) (lf 6376087627) (lf 6376087627)) (node (lf 3457381) (lf 127558248759390) (lf 3457381) (lf 3457381))) (node (node (lf 87971199090824) (lf 7822230227550390878248) (lf 87971199090824) (lf 87971199090824)) (node (lf 4228341815) (lf 963882478497087564) (lf 4228341815) (lf 4228341815)) (node (lf 127558718603428) (lf 118760006991894) (lf 127558718603428) (lf 127558718603428)) (lf 1026906486007955484)) (node (node (lf 10805813401) (lf 819749696624312364) (lf 10805813401) (lf 10805813401)) (node (lf 1477220814650114056) (lf 128650914381926) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 974951) (lf 1044946174962384928) (lf 974951) (lf 974951)) (lf 119853613268999))) (node (node (node (lf 1155085) (lf 954846690329395224) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 981883681659109428) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 1044946173351772168) (lf 6107586627) (lf 6107586627)) (node (lf 3424565) (lf 127557845778480) (lf 3424565) (lf 3424565))) (node (node (lf 12013756563) (lf 954848888547246108) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 8412670162993851039802) (lf 1482805) (lf 1482805)) (node (lf 794709) (lf 1044923084412551188) (lf 794709) (lf 794709)) (lf 3457393)) (node (node (lf 120409073901723) (lf 819747498003709992) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 963886875335639124) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 1071967769371164694) (lf 61030076604459) (lf 61030076604459)) (lf 837768495797583924)) (node (node (lf 125906229469349) (lf 8412670155297269645356) (lf 125906229469349) (lf 125906229469349)) (node (lf 981897982156300482) (lf 720650709317632008) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 3227907) (lf 7453340379872779288612) (lf 3227907) (lf 3227907)) (lf 6346382606463792283672))) (node (node (node (lf 253969) (lf 83570937561112) (lf 253969) (lf 253969)) (node (lf 95119165653132) (lf 8633913996089433210934) (lf 95119165653132) (lf 95119165653132)) (node (lf 118761551708356) (lf 6493920523659648335884) (lf 118761551708356) (lf 118761551708356)) (node (lf 3309887) (lf 1044957172092092478) (lf 3309887) (lf 3309887))) (node (node (lf 117110136283283) (lf 954848889352650780) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 963886874261880904) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245099727) (lf 127557845549076) (lf 122610245099727) (lf 122610245099727)) (lf 3219847)) (node (node (lf 88521223348365) (lf 8633995053186144632872) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 1053958869091172436) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960495) (lf 8191210137324945391642) (lf 7449960495) (lf 7449960495)) (lf 100064618807350)) (node (node (lf 100617059377319) (lf 1053936877919060012) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713566560397) (lf 7674539163777948139528) (lf 112713566560397) (lf 112713566560397)) (node (lf 3162383) (lf 7674701309857208188966) (lf 3162383) (lf 3162383)) (lf 756688306724732952))))))
set_option maxRecDepth 524288 in
private def p34000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c409680a91ee9414e1498195209634cc619900981624022825c29300660654802904b1ec541261099048a0a337f47268c451a760a1c0588215025a413e0c9904d85ee3dd2825c63b0dda19ea824c2171871411e17982f51a4d41166bb8d7d17fa35ec6878293042a0bec058812d208706647ba49e589e2279234ec6810d3941061f688f68c371bf430d412381a6048c08c503f834e40d27cac0d31f29014e01b8052a07b10d4812503b81863e2a302c605011d3ff60198ffca073033481bc425014940d60668603884e02922ffc20b00a50806017808f005e17fc30186fd0dda17ac30980430232082c1788200a067016c7e150318d0a17aa2f2c02f00ba179480b502f9fda06ca807c363201d18de31b808ea05b0a347b1502b819a40a2343c6870d2f1bfc34b502985320292813c217005e023c2ff86fd0bd6011c002900a9f3f023c7cf811a8d13023c2ff86030dfa1bb42f58689008a001c1d0502580720a6c0525021832a0164810502385f63dd2810c0d7203f0bec7e1501d8496003c0a65015a02a0f9280dc01f00cd40662f68646a02f103c017836307720e8a809d013011d405600c80a4a027180c2f680468c1318240475011805e04a408d500f8abe0f2234fc5ed0d3d3fbe0948feea01b17fc047500b9eca07da804c12d1ee91b9638086e50b49401e01782110046010a802c3250689400e2f68656a00304a40578215050e3dd60178fad0d6218fc0fa800f000a3dd27d6c02f0be2185c7d646378c6e07ea33ec6d70cf93ffe13b82c69ef3023c7bc81b29ffb035c0c9805b064a0bec0a68ff31ff73e8430f4ff9832a01647fc468f8d021a3a7fcc345029a19fc35886229fef18040474ff59f8e06b22fcc5ed0bf13fce06b81189fc700e47f1424580b609127f8c7070ce31c043384fef805e02bc0c681ad02323fb67d0862a9fd71b5c3244fe9806e03140294fe78c961ac42fe4fe5817e09dc0394fe385360802787c277030d1aa638086a88de71bd4379470d8c0e023a353c6a70d6e1c32351c7010d45190e3218f0f056d3f862e084f10ba93f7e0d283509fbb02ec7edc03700a13f661678fd7867e0ca27eac0bd1f2d1c0e38287031e893f4e21480a49fa310d42844fcf817601ca7e6c6fd0c853f2e0e5854703f93f26376863a9f8f18ac2f6c6ed0bd93efe01982151f7d3f1609481ac9f8700c40478f9f023d19be382866e9f8302841a84fbf8042010a2fbc6ff0bed3ede76686b89f3b016c01981cb1f6e091c31c8f998dfe191231bcf9d0c75179e0198fb68bcb1a3c04785e70c11176e31b863f0bb617942f5868d1f313ef6301808e9f333e640234fbb8dda1a227dcc63f0d621a327dbc1cb03ed014609080509f6b0d8c24683a69f6700c400f80a91f6304b47c74faf81ae3e6a2f0c0310162087c096808f0bfe180c2ed85e10bd6184c7d6c043000604627d5c063056e3ea62fb8fa78dfe19527d2c42301493e8e7cf808e9f373e6c0474fa18dda184a7cfc6131f3b1bb43014f9b8c0a3c1c08c46598bca19627ccc00707453e5e0bf80729f2b00c41718127063e04643328f938dfa183a7c8c031004602bc0948f8f80863d7e0478f5f0bd53dc67b886369f1b064c08c4f8b806e01427c4c6fd0c6d3e1e01b804e9f0b1bfc30e46858dfa1a127c1c05b050a02d47be4f818066084c0fa81ad1eff18dc37e86269efb06b47bdc08f1ef33d7c3134f778c2a1b5c31e4f758232010c7b9c60f1ee31bf42f5460d8dfe18327b7c0b51ec13db62f2863e9ed70a9c1834f698e0e1b3638086cc9ecf02dc0d64f658c7e023c2f286069ec7072c0fa4f61856e023c3298f5f8dfa17fa7aec0931eb702541a84f5980720a9c1004055806e01527abc039054e080a36fc70b0b3617a62f486de9eab16dc7a9c5d31ea33b3c2e64f4f886e100a7a6c1df05d13cc6798866e9e9701340a24f4980da102a7a3c5b90b993d162db85d48cbb1c0432e4f4382023d02247c5c50732123a7a0c2d105d53cfe051850a9e7b170c2ea4f3b82023ce616982ea9e6f040c0c04f3588c212b4799c10309013cc6382865a9e5f0b4c796c10505d53a7e2c083991d3d3a961cc8ea48dcf1b9c2d246a58e0a1a92795c257066d197e37a865e9e53006c2954f27838201b40c14f2585460952791c2a104ad3c861c484029e3f0f5420144578ba2166438187050db1113e227809708ad3c7600d838a9e370cd419c8f198546095a78bc037018a08b40274f15806e08c402a4f1385ce036c0844f1188560db41f24f0f8dfa194a33bc6fd0ced3c3604b80a103893c2e01b80c3026e0142784c68b1e0f1b5c30a4f0585a60ba2781c1a30a113c0604e801c875700ec21583aa9def00dc0658ef69dff10d40524efd8b4e16b42524efb8346141277cc0c3006e3bde09e80509deb04e425c4ef3884e1152778c037018a08b40294eef806e08c40294eed81ee0072254c29f0b25128e25485a909453bae213845501261422774c1a303893b9e77284a29db70d9c76d4ee5884a141e01d83650759140e28380a10a053b8e21284549dc300dc06380529dbf068c21385089dbb00dc06380509db70fec21183de9db310941d54ed788d611b400e4ed58de21aee38086ba9da716c42d481a506093b4606e80e103013b3e3778ecd8e0a1c0a765c46508ce0072764c2a104113b1e2228449169d) (ReplayFast.packedGroup 6 0x3e5e7e48f749f2304a47b1460182fe18027c0cf8104950c2606a839e86030c042d583089f03192433e8344840300e41004705816a3e0227bc28509ed1c0602b8faa8dff00cc8054637806618da2f2c4170bc9176e01a85da8dfb06347c846f580ae3eca1cfc28f073d1bb602e900e8dd70a4c81046e9806a3f2a373c4191f69048e0c681228dc700ec81c46e1831a404236bc18d20011b4602b901a8d970a347ce4047805e011a021c02f008501260178048808b00bc022404b805e012a0a6c059029907d601981f4848f016c123414f80b2053a0a8c05902a10e8e01a83a280c7015c03143c580ba0f121d0c03507410e9e01a83a6874b00d41d241f9806607e20fec03303f907de01981f683f700cc0fd411f8062047a08dc03102350476018811c823300c408c43c380ba0f0a1e3c05d078d019602b806480d3015c034424b80b6092a1e4c05d0791092602d82488d8f1bd437346bd8dea1b1a35bc6f50d791936380864c802b1bb400a46698dda19a2319c6ed0c651a5637e900c8bb31bf42ec46838dfa1a5233ac6830ce9198e34186628ca31a0c32846b58d6e1ad2355c6b70d551a4e35b86928d931b8436846c38dc21b22348c6e10d211afe37086be8bbf1c142ef46b38e0a1b2a358c7050d851a0634086b28cdb1ac433646358d6218d2357c6d70d5d19ae36b866a8c5b1b5c31645dd8dfe1772318c6ff0c61169637585a48d5b1ba42d245df8dc61692275c6ad09d500562ef80148bbb177400a45d98bb20052321c0af005e190a7c6c325032a0a3c1a24f75806640b27b1c0d700623e3231fc18b0c7d3bde05d8f869db3031c7714ec981963bca104c0390411081601c8204840700e410142078072081a1d6c03b07590ebe01d83ae876300ec1d843ab86da0eaa735c0c71ddd393601c8ec89c7705fc09b86008ca702ec7c5461583161852325c25f030201ca322c52706ed190e7fa80428c7f016406a816f029918ee294801c8c3b10042294615816204bc0b78ff51f7d184e04781ac8c1f02c47df46078a4a15d2300c0bd038917f6149805903960c9412586450dfe19e40ca82f32009178e05a82b689ef190c123443d85e6412a1cfc05b032a0c9482b814c811f016c31686290dae1bfc324861d203901467d38644809f13dc0278dfd1c9a35f47188d3b050e064c0e580511b5202d40478cb902e20bdc0958f80811f35f40288da9016a072c06b819300b20a1c05d82f7042604ac7c0862103960a1c0198037048e3e7432386450dda1bfc30986010236023c244839f081a0ec473540518396035c0c98059050e00cc0288cb904c6091c32386ed0c760bdc822405183960a1c01982f704263d8c31e86d70c76185437681190c8e049c1238ceb04be3f52027c04f1af637d47158d3700b20654192829303960bec82e404f809e192c71d8d791a6632ac05680511b4a05c4095839b832a3fcc7f681ac80a300dc061805105f63fcc30786150dfa1b5c32986650c7a3bda033c0ad006600dc0e3820d04ce00a40fa863f0d62181c2f185fd0c2e023c00a8067023e0d741cd843d091238d476c8e389c770a2402d81cb1c7641446874e3b8396016c019828905f63dd417d81cb00b600cc14483251c76092a7bacc9d04c6091c71dd0630c8d192e1448df11aee349c653805b032a0c9406b82630492192c3588623029a05c40b98da10bff3c2c672404f9eea013c6bc8d330bfe38ec0958da49c773be471d45ff85f6065405d8289006e3fcc30786150dfa1b5c31386530cca18f477b8da5016a06b40b6807304be17fc15b4ef780660a24109831f03ea0b7c0e38dd31f2e02e471c8ef71c753e5e15b825f1c7e08c40f1404f8512416c687819905f6013c82f9065016a35c2027c1cb00b600cc05d80370242013c1058f630c761bb4323824704be04ac0938f971ae1419617d8199039600cc144905f1ae24184831c6ed0c764112830c05b017618ac32381ad048e18860b68620a0bf072c02d80330176084c7b1863f0c761ac437686170c8e046412380d304be3e5e7cb8cdaa0b7072c02d828920a30c9412586470dda18ec0198289208e41161098f629fe7065401982fb1fe53dd66bb8f75017202d47098da11dee38527bacd2701ae37c419282891eea0484822816d208e3fe2822c0370176013c105828900e619ec12f86429eeb349c01881951be20c9405d8289208a05b433d8f750c8d411669380d700620654192805b029a187c7bac6ed0c26411c7f944f789ee41446be44f7a08a3dd46fa8df1185235dc693904709ed19ee02d82490c43097c03944f781ae0654058832500b60a243108151029a05b427b8e170cf604a46d080bd20b519ee0ca802f05123fcc30986ed0cf6401282dc1211dd113de27a84f71f851886017805b0c3e188437686d70c2619247f982490252049412f8da11faa33927bad045208e0a4c019905b17fa35ec6bc8d0f0162085402d81cb033240047b18f751ae218ec09286ed19b6191c7ea825f048d416e1498059032a416c19281cb20bb092c32286ff0cf2401282dd05b1c550ece01d83b2a0b70a4c0ca8d331866402610a9008a0b33e8433d50579fd6092a82ac5090a16414e23484d29fd73fac3105045a08a41440ca904720a637d46f88c291a4e0a2410f80b1025a40147d6867f8d6219fa829c195052641248298c391a6e)) (q (ReplayFast.packedGroup 6 0xc9414780c50cf6349c82380d71ff119ee192828f02da19ec324c649187319f44a7d0471f19184e0c586128c670d7c1d04595809e0d4c2ca45ff818a3e2a2cacdf11aee013c6fe83250b2a329c2ff8dcf045a0c048238337129d17fe0e483090bfd16566bb8dfd032a37c4192804f0c6604dc693904719ca035c08c85950c22373c7c28fe502da0532319cdf11aee37f40278f171dee373c2ca8ce5057e3f522cac1c9051e0354015839f1fea18ca27bc2770e09013e0278d7b09ee165461c812d1a6d16560908595014e3e2a2cac1211bea38ac1468fdd1962411471d8da689ef013c6bd8e2b1bea165482484f68b2b013c6fa8e2b051a35ec71a8da71ab6082c1078e551bb239ac7298053012a025c71f84110b2a393a71fc0b7031601640198fbd1f4241a469b4595882a395c2ca83ad06e215d271dc1710052376402a82311ca938d60618d5b1b03082c0294d5b809e38ac6fa8d7b09ef404469b439780560b8c077404f872e013c27b8c33025a34ca30ecfb5071d13de8228da5025634ca027c61d072e35e40278da509ee30cc1438213016a180227bcda51af2084c14384f71a9b41a469940f180ca139407844f7831602d430b8f930cb2189c15b81ad04be05b40b88fcf1955013e30e8397042635e4143804f017202c471c8c3309ee34cc7b186171eda07d40e3864b8c96374a027c61d072e084c6bc8287009e30cc300d04f1a65160e21a870080cf0aac77f404f872e35e43008397009e32ac30e8d7900b20a1c81d81371a6633a406b82f71ec605cc013858300ce18446e985f70c1a018c077825f0e0b0b7c0f1469f85ee3d8c7bb81fa8b07035402c828705ee019c3828dd2809f013c30e8397042635e414384f70b0618060c98d328b07068471d8ce901aa030c02c80330c0207d40e38dd30d3e3ef47d085828e0b08c471f469f9c6a38e4325ce6b1c7d180631e8f070b07046469944f785ee34ca1cbc61d03960e5c13180ad00b6084c27b43978c3a013c2c18c9d04260e5c0908601204204d43298bfc8c0304840d080bd0c02336c0998f8b17f90e5e30e8583193a013c3258397031a343a226c69f08990e5e05a82131f9635d40e5805b09ee097c3828bfd1a9a336c1cb80c11b0a403c6c580430096361c01283b91b0240146c14d4d816a0a1c01980210c1e190c2f585ef02da1a543168073036603042218d848e0b084c0e580b500b613dc12f82871f9e05b438282f71a1d192e2c18fab1ae11856213850a8b07187482b85830c2a04ac64b46158426406a2c1d0570c3a013c3258fbf026a08540c580b50396016c81c861520d613dc12f8397018235648078043009600941dc8d231a8e35346ae90051ab50e5e10a80b5050e00cc039807702da3e0c0d68643081a18ac01285ed1f92012c2f383970882160c74284010e023a22742ce850a0e3a4a835c2152021403e05a805b050e00cc8074615842a404430a8cd29f7f3efc80ec12b17d53efe109901117d5357e80e8f748c9702ec7ed90570c3a013c835864b20da084c05d818b016a072c14380331f163efc12f82611a463f3c7c1810120c210347e485e70b06357c155905b0b1d41b630e821320221872835d0570c3a05b47e7825f04263efa834c2f71ec5192e05d861d0426192a014c2650051419e16683268c3b35dc30e8df09c7b10942284e359c7a104401d8e34a0cb0d9424c83b2a0c70d941c5505f8d2a18242f5868f20bd40868108d70a0bf011c00383a09c83123408f4e3d882639040d48e3c9c83103420a80a5055639022d2c6750b491c0615585928c97415c30e81cb0356192c3804fbf816a3efa380c0b50e0141762448504a0b715d429281e8a0af18741099020a05b0d941d95021a05a3eac8109051825a345a7f5c14d1fd6092a825c4330a0d40e6058828504c23f9a816c61d0396016c810902d2072327c13180ad09ed40e60909039014e02b47c58bc8a073072c02d904520722f22822c121207540e613184f6a05b40840908fab0ca6303a7cbcf970c8d408630e8fab2031407631e866b063d406e8088c96a033345c808c2f7201b3dd47bb8f629f7f072c380c05b09ed18767d58da10c3a1c047df500b8a760e3a380c20b043238646e7870102423c52380c0b503160a143178ca702e206b431485f71f32098c0318005048d18be05d80528bf717ec31681ac8c3b3eac6d080b50c5e30a4380802f016a062c142805b026a3f2c6e78e1519ca402c12f900d004a381c30e816d00e603047098e0b0096403e2f585ef0d2a18b422181b28c3b04d401780b51f0606b4206862b0c3a17b4025461d9c161872806c02f016a0a1402d80430c8617ac2f7816d0d2a18b403981b30182110c709500b850a016c15b84f70cae00142f680429c2b062c0b780210c85382e1dc8e151c32382c802c47d0a7640061b2838e8c3b384c060861c9fcf072401182472032010a317cfab1b4202d43178701994e05c4131828500b61c0400284f6805300a40e480631fce091a317c653024218bc09d8e148c5f368405a818b050a33940b781ad0c5e196415b825f03023f3a7fac25f02da3f3a7e5c05b04c23f2a7f6c13300853f2e0e484f69f7f087c6144fb586d60da42d94fb380863dcc7b14fab86ae013a319c1c905c6091c0eb86330c8d3e9e06181371f0d0c260b983089f3b02b401482670e01) (ReplayFast.packedGroup 6 0x4dc7d38f171aea099460d424185e601fc05385dd1ae202dc6c2839f0bba35c4120816d05e618f4783862d0362343c08e84f11de636222feccdb1de235d417982e3041e357a2eec5dd0481165602783550b2917de11980528b2b03bc0e58029010209240538ca7039602042ca42498492311221dc1cb01e30c941798f97049500a6027835501e200a46bc80ef1c620a4c10b860088733f240fa439d838e401c7b881f481e3013c1aa80f0861310cc1d641af85a20ba2078c04f005230cc07780f1041e0e72078c029009e30cc07781af009e00a40778d791c620c246e98f17045a32ac17984391b4a05c40784439837e3e9c1808ce902e6223a0d7c1af18650e767788dd2867b03541cb41af9c6203146bc81af0612374c1168ffe86130bcc14981c703ea18f47838ff31a6506be6bc82bd05763bdc7e781bf02da3694078c39b1a6500a602783550051023e11782c6805300a4047804f01de03c46be8217193a007c02185eb1f12253a078cd7d01e2085c0c78d71035e17ac80380431aea00847f2817f19b506be14681cb1f123f347ba833d049503c66be80f11ae2085c05f828d03960bcc7ba86390c7a3e6431682470c4206b2078cd7d051a072c10b82f31eea18e47b68f990be2091c021825f00423f5466d408f805203bc10b802901de013c14681cb01e234ec1928e3b049605b432385ed200e010c691801f011d03c6146904e811f3f9464b4029809e0d5401440658a4a14f2014c0ef051a072c02d8033009e00a406280bf019203345fe8c45181e2f2421c8c5d064a05c40478feb049638d40d780031f3217d47fb843b00c900a6077804f005235f45fe8d0f073a32741848d7100660bec2fe8cdb004e05d409180d30c2217dc30680f08bfb0bec1ce8c9d0bfa35d478b813b1b0d17f614681cb04ca091c3238fc9073f36047ba439d861235c40c7828d039641847e4839f05e619e2184c39d0612177668782f302fe336c0b6819901a60464308860d072e0e7e6ba8eef1b150e761208309993a343c14681cb05f606641848cdb1f4e082c1168f751aea18e41328f99048d0c2614681cb00b600cc01380d30232184430b8f070bba3db4302835d03fa10341ce83ad1b05090614681cb1fca3f3c6ba825f041e091c1798f96805303bc14681cb009e090418484390bfa00a46228c0f064a0e7c71a808f000617d40d784e100c900a614680290e0a3bc46ef45fd851a072c0b88da9064a092c3238fa11fe6345a184c28d039617f43248309194d13de14f82c686130a340e5832506123ff412586471f9213da2fec28d039605cc32485fd19d63e9c10590111a7513de6698fa70416411c7ba424181de13dc1208c39188a3ff45f54c3981de329c382cffd1b4e345a120c0ef051a072c1208649988a165619286490495090627b80ef048232e47fe8c96848313dc07782410b2a05fc3828c391a7600dc146805b0066064c8088fbd0416103477b81bb0149090627b80ef048205fc3828ca79a7636048084c399f42184a382c1cb073e3ff406a8cd289ef03bc14681cb0e0a0a340e584f702da0a340e58fcf04be091c3238fa10c2605b47e7825f00a6306e0e5828d048e191c7e4820b129f0bcc7ba4705988a0c9412586471f423fcc5f5459581de0a340e5804f09ee0a340e5805b00663f3c12f82471f32165233cc20f1ee9184e8348d3a8b2b00dc15f8ef7037602942068ff7032a064c69d44f799720c9412586471f423fcc64b4439832a062c6d44241809e0a340e582bb048232e4124c325032a0bcc7c042419fca3f3c60d8c45041e10f2077cdf1009e35dc2ca8c2909ee329c07786131b42062c124829d0152007c01780590c8606b4105862b0c5218b410e85ed0bee3e146e7804500c6019412f84390c0a090431f8ce5058e19e40668e1288730f9c20684391c2603342294613809e0d4c077424982e20d4c6d040ef8b2a30a427b8ca7015237c46bb8dfd051e0c9412480ef0c263682077c595185237c46fe828f09ee329c05482490052373c00f8d771c6a17ac0228e3b041617d4032806304be03bc67286791c260f9c0ca802f00b2013c382840d18721812382c0c908a119e61dd8e0b1c0d03be71a860b01aa1c1407742499aee37c42ca8c2909ee329c054801f009e05c46d08d7b008634dc6bb8ca70416013c0b88da1019237c46fe8325051e253c33c8f990492097c1634d379bfa00bc4a78dfd032a0c9414780590cf219f47c28f990c0a092c69b800f097605426bdcdfd0bd619dc4a74d37853e386c20a84211c263b7c70b44f7809e0d546bb8df109ee36846fe8e2b0b2a30a40578da689ef38ac69b820b009e16546148df11aee38fc0bf8ce5004235ec06a8e35073e182c0e480ef09ee373a715cd37009e1654614816d1c5538fe2ca8c291a6e013c715cfe5043a373a69bc04f0b2a30a46bb8df11bb236840578e2b1a6e38ee71a85eb0086000c002839e9c6b0c94147861b1f9a37d4007824a9c5702bc05f816d1fca373c039825f1fce0a3c69b4df5864a06540a64dd986b2013a6d3c28f064a184a6bdc3531bf916562ca820b1fd2013a6adc34b014919ee2ba85af0a4a0bac0f345fb8bf6018a2cac04f1aee37c42ca8da10cf634de1aa8dfc9a4f0a740d4903480cf06a40334cb18216044406d82e88cf70a3c192867b194e05c405586128cf7))) (q (q (ReplayFast.packedGroup 6 0x64c06b811ea0e702f40bd8072a0e306640698127067941be235906d86ea16ca835c09120c30d9c00e505b851a07f282bc17d1a7541460cc811ea0930f34290504782920f04268504582920ca2430d04510c21fac075890090c3039c0768860a08b208c45e80e9149140e640480610fc540c623090218b9216ca80ec37f2037147429750198b92403e23484cd0fb212aa802c5611ed217427ffc07703053ff61ea84088f371e6c29e4ff98b9212827fac3cf080d3fce2be87d58a3a1f542b04feb85aa03fc1764fe78af6147c2b04fdf80e209f27eec2af0b35341e2cd8d7719331adc36e427983b609e2649cd0719320fa46494d0787da0fc46a44bdd9a0e04d45ee4fbf89da13427d5cecd0ba53e9e2bc85d29f4716bc1744f9f8d7e19827ccc51d0a613e5e12185629f07007c0214f818bd21662368c2430656158c339c6c90ce517e600f80450bf21b4277fc2a104053bde7b981189d9f0a6c11082029d57118423f84a5094e10c42834e95844a080a343c41706c60e9c34383c89d27106c1b18547074d3a2606b8db49d0b017420c86949caf0a4c0ce8fbc9ca702fc13980769c9f069419781629c7f16fc2e94e3b819206840524e39819238d60d180a49c6310cc1d84e2b853209c412a4e179c2e30fc10b8dfa9c37030c7c34e178426087c6174e138e061bba24fc46b093e0dc42d94e0b88d21daa703c51d0a6937f61f683e9190537c62cd8ddf8bd21bda2d2c5a50741376601d84a28bfb032c05e8c88874b10441dc85fd0749018e2fc80629ba70a8c0524dcf81a6035c63a4dbd81be05aa6dac0311f3d36a60c9814d1ff6046a122c2c300de09f2028c285056e01441224247850a072413082469b4f12646d2c43107611f6621587d89b4306347d1811c9b3b0cbc7924d8b8ac60cec11f83329b13167c2e84d87817e01da6c2c34705ae0cca6c1cecf0ba9360603881869aff0a741a84d7d886a12a26bdc44908ad35e622384569a570bd46954d778a3614c26bac54b1ae31ac435c4d4d82020baa6a0c469099d34ee06c81629a6f15f42e94d3386763f8268bc46308fd1f661b683ac8fab14bc3e8c6b70d9d1f2e03882808f83073417443fd87fa113a3dcc5e90b391ea61ff879b86ce0e2a354c6a90fb11e462d785428e57118c24046a98d521ab63788c448d53345c3e886cd0d521ab43ea46a99a2e1f4435486bb0e5616dc02b87cb09be1ea43dc848506f2138429785cd0f36146437b85e90f22154422485990af215bc1ff83fb19891ee602c805d08b2118c23087c10f72132627a84c89a47118c2424d178f961cac68b84df0f5133ae2db852507aa1334675856e9a2f135c27087c10f36118c688c3890909343e2e484aa9a17077c1774ceb8af233a627685d099cb16b429e836907153376230848099a705743a1c3d509a51cae39587a909be1f2a395c72b19a61d0a66dc3890a85334e27187ca997317241824cb384a20ce2655c57d0ac9329e292856e993f1bcc2e64c9d87aa1332622c5b70b991dae0ae84ce8e57041c081876b06361caa61cc1db035d30ce293801c9853118c2664c1b820e0bb2607c2510ae12ff6292853e929f0b4c1994705859a0caa356c05d00b6192233cc10705dd192e37986ce8c9314742b3464785460cbc7ef463f80661a347dd8f6d1f7a002c0fb462180ba106c34a461b8d861ab2309c61b0326184a30dc61b1a16066c6bf461b833206540ce8d108c27065c0ca8d408c1702cc05480b1196518061d185fda062011a2fac1a30196180a091c031091a1b9c784811e804f009c01880ab0bfa048c7c985f48bfb05d403145f785120d122eec2890bb31c3433f83448b4b40c4022452189fe117e23484cc8877025c380433d85ea046217cc0df05a6058a124c0c50bed09060cc82fb0231013e29d838c809303640cf817902c500ae0b1816701c21332014c04f005201240158c3306b204d46d240499bb20124014813520a103be0778413083a3a4a077ceab08223a52024c02901de012480e8c0e845b0bec7c640ef81de00a4027822d17fa0d4c14681cb049108b60648fda81df00a40248c291bb204d46d040d586e20dbc2d94049809e00a4015c1210bfd00a60278029009200ac61980af06b2369203ec2fb1fe63ddc0fa402b809235e4014807d00fe0204077804f1bb2369405580b7195638e4015824101aa374c1168f171fca09dc1aa810120b638c4180904712c1035605b8e39010203541aa8e3081ab071c12082f303ea18f47838d4c805736946bc803319d23bc406a816f1ba6071c015833d0c16186c7c485d90c7e053c22f820f038e07d40fb8521059e0bcc17c85a5064d0906107864a81e3100c03b40498052013c12080af00920d646b840498052090405480af010203bc027804901e2327a1cac2171ee903c60788353197103c610b843a80930904077804f042e0d540248029048202bc07781cb01020e540788da8872b072c7ea825f048e191c7d08fc91eea411c309404980520904077804f0092085c05783532031092e7da838a809300a412080b3015e03bc0e5807d00fe0204019804f1bb236a466e8dbd064a0354010824b1fd6191c0b685ed1f9200547f2835d1b3a084402485e7072a36d42cac4250759090601480ef009e16541208bfc873f10a42c9424184820d546be42418bfa090464e80ab1ae2) (ReplayFast.packedGroup 6 0x42ba8f7cfe71ed247824e0c1d51381478e27391e2a3db0c5441151eb837e061a8f4c30f1531479e26c84df1739479607282e4a3c7136426f890ea3c316242df85d0a3bf0c3c4df51dd861e2ad28edc30f137947664a383131421475e26c84df14b5475626c84e509be2d028e9c0a304ad474627885d0a39f137c46751cd8dee1b0c2a451578a3e16248ab51cb861e2a9288ec15d223a133c2d88f1906693fe62348ff8a39336141a391c4a38f162453a51c59e46444a8e1c30f154d47061878a94a37f0c3c4e0506d86e641b28dec2d7068e0cd2476d1bb237a23b427088fea37b138c2748b2ea377139426f84e711e146e60ee827aa36f3b5462251b586ea14aa8d9c23d21ea0a028d8c1491a8146be2388161099d46b61b6842b07c146ae2d88334a35316dc2df8bbaa34f108c22a51a581fa00728d1ca7722fa29ca8a0d1411fcd468618c888e92c30c644b0519f87ca108c205519d81f2038a8cdc57d233313d47a84b8389e22e0a139c27306b5465e36786b72035465600d810ca32721dc1868abaa30b00648c25191857e0a028c7c46b003946368bc8a6aa31714f42a181dd0ab1462635986d8a30f05540c15185813a0f928c1c30f15714606107854aa2ff0a9412e517d8b023d528bdc0cb08a945e626b8a62a2ef1b348bac6db0b3145ce2248598a2e30afc0ee8280a2df16fc2c085d0a2231474888516d847609c411c516b8b022dea8b4c29320992d6627784f116b1459e23685b2a2cb0c4c507516396122df47528b62a2c313d45c54ec1973e2e345da84f50b123b028afc5891ea145762368d0ea2b728541898a76900b0c6c18c8804a2b30b0c1405157873215228aac57d1ea1159e3678566a2a715f47aa51518d921c2c2e9514f8b0238fa8a6c19f0149452e1878abca2932edc1878ac09b4300c46d0514796fe2dec8958b60a28b16047a85143995645063258f468fa31f44298513f8626205a89ec30f06360c643fa513b83560d6a89cc4490b3944de029813ea26b0a8412e5133861e2aaa898c4491d3d44be3d5830f0ee53a962c48ea4a25b3fc42e9512b8b0244a62788f50a09f085c82750c38b7e430a843c0b3210d413610b904c9caf00cc72b43a581660e92755c4ad1d55048e0cd812280fb0a4c03e5009850e40222f2c0b30bc93a0e21b8e829fdb00847f65077a17a3a8a0cbc19720ed449e0668e3c9c770a7471d4e158346142a6d4c0d71b51023e066808e867b066419e44c988ba1322097c12f1c291bb620b86ec8dd30a4437446e7806a1b9a874c1a721d143760d390dca24b0a8412a512387c60f842318367090944862a39082a23f0574268511d82ba446e26785b10671446621a9117854a0292832c43120c944560ae90f0a2270b5c181511183a614c2887c5bb0b9944360e88d768d131a24000800d0b493dc617b812d042e034c010910d0232022403f81fb1ee2010a886c021042e185c7838f6d0bde07ec0408feca2173dcc02251098b620c1a883c2d3066944161108fe2a20710bc880c2a50ad6163a841c601210543fe0e3820f03e9416e0e5905a97b3333c5f7812717b13a0e1dc8e82964f16042be8b26a1fb0ce41388f1aa1f731ac85dd0bb1d45018e00f8062a1f33ddc08e50f7838e0a4c0fa50f5817601d2879c22f04e214ec0f250f188c6133a877c1a71a7543b67da801c9ea316dc7a885d080c702a40318042a1d704d40578042a1d310b426585088b1b14a41e9856e8b17162c051858ca1cf094413d4d758a3635dc2c08d74a1cb08a4871c29b040518c6318863899af2f640968cd6a0fb151c83e50cda19a0edc1dc8d48a1c305ec03a5085838e421286fc4bb0a0943762658164a1b7063405a8db48bf702ac2fd50d98076128c04e80990e561422741ce8307763a7286bc1992045435629e90d38b5a1212868c4b9096e433e23084849823302c60883b51819433601b8be721970ed45f650c99bbe1662863c2fb0dad431627e86810c31430e2c08548a18300ec2d685a709551a4e34983bca17f02c410a82870d2a36d42f58003008542f61db8e8ea1770ee475b50b983961bfa2f3c28d0bcd0e76108839c9d57172475546558c621952842c20d210936be62e83f1179536b66d683b91b5d42de2d685a7094d42468488c2e8d271a4c37c50b58d2e18e2859c51b0a5d408e1499022a017006480550b188c23442857c5b70ba13a261ea856e97ab0bec1498da097a701c42054bc586c60f0a5e1c1931d1105be0b78bd5178205c45e9416f82de2f140b98bf482df05d40b78bc2a15b075429b50ab88921dda300c013000a1802854c45b091d426601b9098a14f17ac34283a0a14b0ee463750a3807600dc62c812d1aa542862248724a137027404c803b0a16426c284509f80761184253509d806e31a284dc469094d4266667909902622f460958bd0a133333c01b909797be049c5ea4ccf826a04cc0968ccea12b07f47bb811ea12700ec01c8d5305ee383a848c20d187d423e0ae8180a11b07843c8c79105d1422e01c82d1060d346601b8d1917da04ac6084d19826a04b468c5089813a024422a50878bde1a2c1dc83a1000e01122fbc18f0bed421614386fea09b04b482650838bb607da840c25d05ae0cd283fc1c720fb0a540fb448380323b2c241507b9e020eb283cc3ff06ce0f7a7bec18f1ef941de2638150a0eb)) (q (ReplayFast.packedGroup 6 0x6ac157835aa4c3121c93084b6a4c706840c05261a49e49560df818724aa01da927d261249e498c25b847ea4c716c42328f1b02fa467a930c103037e12140c385ad00da336c29e8eef027d497e52d8a5314d2466c5354a3789c2135c51b525da4a60cd292dd253003a056478d52598b7a2a6292bc0970a09495605d813ea4a70b6c00e52519e2212aa54cc4e109ae2a62927d0d1090d467e8cf8408a49b10240608454a49708fc19b4ab18b7616f4558524786ee0072729c87109b6215a1f7c3ef08c605742699115085a3ebc24286ab0a163c6c16b80fd1e6a13b47299247249200741e884e1240a216a924c77f061a1cb2923cf1b05ae460c918c30f063647ae270882ea3d30c3c18d8838a3070f4400e809b188a3cac377833b0e05394e1f7911508c60574269842d0d56142c79a8e529f5f0e24790c36707c1394e78d82d7097a21fc42ac30d158512f6187923087df12f41f788551ca62d1491284d72305394e1f784ed23d2394c8aa8b9e9ca712f41f788551ca6489242aceeb1e4113160188fae87df13141f7885509ae47aa921c4f10b8215f42e8523990ee3cd45c351eb89c20e245a34855898a0e2442a83eea307460c8e9c57d088e0fca8c1caf50f8715f422483f2898b460c3e183ef244a12f47908409086e2eac2be91d30f8a131455d91dd8b86115a8e9c4f1097a10243e28b87098a464e79a9192a34b0c3443b518389ae0fba59cc57d0b311f0e1f787c310ab135c5a2857d1ea213c418d84e116723cd442a5143863621d2758c58108ad32ee08191ea8f8712f41f78f21081210dc26b87c30afa166436c8ecd215e0c3c18d84f1248620c479a8aae8f871f0c2629182898315f485743efa3d213042be83ef07122d045898445173e0fce2cc86dd0de631121f7cb9f097a27b42be8eb1168247742be91bd1b0a08fc79191130b5212142c58b9b02fa450c1f983ef1975444e1a391129d631ef47908409086e017c6c68cdb039a166436d864d04da08fc6c291d29b1b16b429391a5090913062608e5307124892260d1e91ca612f49128f21081203046cd84370afa13040be90b11b1a17045c64d9b885211526c6d0b1243a115a262d1bd02fa4912260c4c51d6213046c644c5897e13146cd4e53a4720e24187831b09b62a6c42b8d85068e040c0df81871ca60d6a91cc4bd248e0c3c18d84db233248e442b524788120c3c18d92430eee20cc08192459d961212921d1bd1b0a0d1c0bd923f84ae0a641ad51e9973a2edc8f48389242f136c5a651e9861e0c6c560923910f947162c085989f0310cc1d944bd897a10b487485090d57027c0d48f2a897b0b7c25e44c9a23a1f3425e84c90782135c5b686ab0da70c3c55146ab8afa361411f8cab0d922dec3858b59215d13261e08b6516ea472c8de83471b0a052411f8f2319561b4c35584c916b6172488944bd8f9a12f48e2911509c2135c7c091e924493e062be8389242e150c0e6923f1e6a433c072924305960c3c1728b191f021982921cabb24830c6c418523f8afa48fc2e1830f170e13c422b8449163148fe55d9129155d471688a91c4a4670c3443f5199956a136c54d44bda22a47148cc91d30f9a3cd41e084bd158648c618d8832a33344548e2919923a747745cf51998f9a44542be91c50782466425ec2cb0b8612f41878bb4897b3f9c28f91ef0d9e12f436351999586466455851c59b0a47148e983e2a42f16b491851c5a30a46f46c2815904ae025405183e506e6115490b4b7b868e36142e491c4920b48cc26f84e312091f363e68b7b247e137c5bf523f89be0c3c9158aaa96f72dec3e6923396e6139c48e4b7ba23a48fa5b5cb6b24662dea91fc7cd247748ec91ec4df09ae2daa91dd1e716e548b62708b568f9b48b488a87cd12532edc2718928a44f27e45d781d5176646be6bb86bf124b1bdc7a347cda45a44548d787cd11d3489c27184e111ed1f361e887cd09c624947a3858111d21bdc7c0c4491f011f363e6801ca45b48b4917922d176d48ce277916ea45f135c5d5522da45a48cc91d837909ae27c49178ba2a47748b4187831b09ae245455c8875247336141a381031e4612142d49112a46748b45a28389061e48cc91885430a7a078c1129235246f135c55c5235868e0c02919d1851d9548c61c48485230a16bc1ba8f1b07ca03640508423242e0592917d1b7215948b61878ac1245736141a38f2306012d1627084d71689245627184d7122948a67668d32a44f2d34274891c970713bc5c15225a44a136c26b8b4ea44b2e7c2708b46a447168c1725221820612da90fcba509ae2ec290ec4f509de2e3290dc917173e137448f491789ae138c48b52199472136c52d5217803a0d9c205817d0909297652e84d714c922e645c88bb09ba296a45cc4d709c622e290ac31b1069484e1878abd09ae2ada908c30f06322572907ced50b99483616b9030a41713d45c452098b5e0cca29ac65f0d6e0b948fd8534a40f0de42425205861a2a828fec46323f9480e1878a9aa403138c3a251ff9faa102a8fec47f06ce0e328fdc37901ca12128fcca6b09c6230a8fbd1f511f2138448f51f589d2138c5a748f3a3ea138427188f2a3eb2d242748918916b22d451c84e9117522d627084e3116947ce55184d71549276e4ed84d713b923f647e84d709ba23fa47ecb6509c623f28f8c5611ed2) (q (ReplayFast.packedGroup 6 0x362c3e785590da5362e57882d31e9a13bc76084490afa362c2cc4ec185a627444ba857d05663b028c2c3ef0f991b4e1698f1b02b21b4c29e83850039460e1e08379080544761698f1aa18313c48b74f2b8d621b62760c59b1b171b6c36c86cd1d9a17442eb859f1b150cc679583ef06623b0451ac4df09c228d2795c33124c23b0619883ef1d823c4678884df1e553ebe2be85c30ba13cae2708b369e232dd42728b4e9d832bc41988ec102ba46f41f784df09c24702760cec115e205748de833109ca480a760caf102ba46f41f791ca9bbf10b41f04d8da38a35ee6ef8f468f9b47543e64af186622bc41f78b6b946e2cbe52384d914b52bc6915833107de47545784b2d80be061a578caf109ae2a8c1878b6c95e3472c5ba47cd8f9a138426b8b2c8f9b2cbc26d8b648e072bc42708b028da7149c92d43318e063c9c19886d31c1611a4824850109da134c1e083d1223a0d2405287cd0fae47bc3ed47cd802e460a369c7cd0e0646f419883ef0da62dac1c2911d0676458c26f84d922a62e725b5cd7b1e4e46141f7854324f23c6c11785b10b56494c5b58f2b06b6027c05181bf1d82142425c8f1109412dae1a4834b014a0f2c94246d38da62daa6bdd1850a7a0e1478d911d24a60d546c646d38da64a2a554c5c30ba51f36381918503c6156429f470386620fbc0ae815502b243043e6853d070a3c0492d83e50a1202446ec845509721c0c20347cd82ba0cc41f790c115523ebc1c28b7b0f9a4a2c6bd8a3314d6298c53b91c72502285a6bdcc450dee17a426c8a5b1452297c22491c48f9b1f348b18b6b96fa2dd45b68b7f161216fc2c484ef1af51f3636985b70b9a1bc436684d909be1f349298333047e2e6c9108b9c8da716dc2e686ef1d9a472c5b5857d1ea213bc369528b948a29345278a47251315f42778f509d4b458c752526d863225b28d1c2b304d13ebe0ae854303c608bc93c835b24b605ec7d7926c955305741f7833b068e2aa48d191531466285c5358a63238e4a0622485c309de115a554c34706760574940815d1d4a0c3c8be8aa8a50f0c3c4aa5281a2c60c3c26f9280a50b4a14204837700da40da942cf4908060f2c05250c182b205540ae85271e02430492d519f861e256a8c2c5af1e35458e26f84d9173d451e26b8986a23b467c19b4ea5a4fa2dd2381c17d02f604fc01b925a8d43109c2014331866205741f7911d0d5613b428580a3079a10c421a927b1e56134c1bc833b08b246f48c280e50d421c0c93346a1895e458c75284770d423b347f08f3d15651c0e1879281228e11dc38186a0a28f454c8a35281a2a62b02752cb21176e2e347528bb4a2c712bc8b18b7ea4f7109c1e68402a30b0fbc198815d030206148c287a909a616c492fc3570669384e7098c44a30b0cc40ae818500da06041ab8ec1066e0f448cf5043885a142a198c3ef066212bc8218385250e461400b9284a30b0e1492d504387de0cc42578385230a4a2492f8a510a0649ec94583572502410a945ccfd030e371420081311d6a112440c5289868e4a0491a5287837e0d5c0bc810d002e4972942c037028a0432941c03702894616198922b070a461293fceb71b8e144c75f518587de12bc93d925b233e024404e918508aa49fc203909902f60d5c19b528180723c8c9298332a4ff496c924830f0e3949f626b8b6ca4f706fc0a047b98f721bda8c6c03702853ebe0658f4886630fbc25783311f5e006c293853d0a8646340f1810d044a48d4821c50324be294467e8e251ad2049c17b8816824b0a4c17d81250162410a93cc09124f549b6760926d08151f363e784c9861e1dda198d18d1f5e006c29385430a7a078c118822f07de043419884af0f9a07041ab84c91d831024201817b08aa028c79544c98a06137c2644bd9861e20223e6c35b17b20cec3e6887709b2219a3e6d15324790cc6281918d07de12bc7d7801b0a4e043429e854303c6089411782310b1649e491a85cb0b660cc40c083571e56028c1d883770f9a12f42818ec0866300640aa832d06620d6c15681c102f602941e58408a4f312bc2d883731e3610240bd835b067649e293dc09d230a1154201527997b221fc8a9887ca33f095c04d925aa31b0fbc25781bf1f5e149c29e854303c608c40a24fafa33e01b47d7840308aa027492d4fafa30a496a6c6c037007208ea1f7d26f1b1a0fbc231911502ba134c2168fae87df0fbc6c68389231949de2238449144549d65069273862a207a938ca0f062a2082910c51f0af6158a8eec47f244212126c6c3ef1b1a118c88a815d090a13b426980fd020e3c6c16b927124c24774519915514614776224927322aa285c2be91dca4e7138451f5261a4c229aa938cf1b07a2494c8c1876ea4df0b4c927c10705d5294627884ef14a136361f7924f08c212140838d8d231b463451b9260a4d7111c2cc5261947229a4515857d188a3f5622290c89b1b493c2308485020e0fbc9308d8d241a3f5453b8a63142e28cc277857d0b8635ea7ead24f08c212147ea8d8d0a7a336c1f7810724d6078a7eacfd503821024205919f24db0f2c22a526b845e0d6c19d9267a2a6468a930c3ef249e118424281071e6a20845358d8d241a0c545074d8d88c2121407e85271b1a3c0404c90c18a124302927d26107de041c9279266a4d306040c281c100ed499e51b925ea4cb) (ReplayFast.packedGroup 6 0x477a3adc7c10eb61b1c32482d322be1b1c32482d30f821d6c2d88fbf0d551f06363864905a629ac2d8875b05ae2b0c3e782db0f82489400e8383090a040c91947c18d8e192416b8ac30b620b2428e875b05a629ac4fd81d50a6a1c2458b475b8b8e1b1c32482d70f821d6c1878aa50fa3136455a47c18d8e19241698a4723ae1d6e2e386490b621f043b546c78c921b1c3e8875b0fb6285416b8826942b0b5c2d8815d0ed6134c21686a7020647a23edc6c7245e1b1c3ed864905b616c40ae84d3003a13841e88b568eb71b1c324875b05a6135c530475b8c920b4c3638a770fa216c43558f350eb5209e18792368fa3192416b86c70b8e1f4426f91328fa3192436382d309be29323adca15104d1b1e32482d70d8e1d6c55887d124723cd452247d195621f44363864905ae0c3c93c4ab18c920b4c16b86c70eb61f445588f3509ae49d2791c2c501492ac63e8864905a646121f1c3e324a127de18a88188fa3057432485b109a60f043ad8e0b09da1b1c28e857d23e11f0627691548eb71d6c32485b10d561b1c16b87c12512476a3e0d289253a46fa3adc64905a616c43558a5122aa1b1e3e0875b0d8e171c32482d709ae464a3e0c64905a645e43adc6c70b8e192416b82d305b60b242d8911502ba134c276850109fe1a9c07287d10f821d6c00e83d109c2275a3e0c1d505ca1f0433047d18a3a285c92584e114811b1e32482d305ae171c2d886ab22f20b6c26b92250f8a2aec00e8383090a040c8d246a7890a06141ff91228c931a9c3638649176e0cc491346498fa22dec32487d11e6a450c36384bd0d4d1f468a1851d0d8e4a643538ab11b0a08fc79191130b6a1f444f389ed13ee13d42c48f690ba11f468a186a70d8e2ac46c2823f03aa14742be87d09563477c0ea8ab11f55450e36386490d4e450c79a887f16f621528a1c6c725322e7c35389fb03aa48745da8d771f6e47823e0c6bf1f31192635386c70662171c91386490b8e1a9c36385b70f8213648df89ec8f8316dc8df89dc8c93171c0ae8339047e0cd419d86488d4f1b1c3e086a7249e29a2353c7c125321b1c8a186a722bf457c7dfcf351f7d457e52d919b14a5450e92787c18d4e1b1c3e08a6924563534560831510f91f0636387c1148e1a9c8a991d7067640760ae83349f7f208418a922b141d1f063e086a69f5f0e0c24246a78d8e2f6453544918d4e12425ecd24f0b8d291618d8bd88d8f135c3634a15862a2dec50a49f183a23eaa363cfaf148a27c479a92990d8e450c4f88b7b1f5e27c494c8a451e6a1b1c2db91bf137a0c544074faf93e22dec94d89f12532291479a881f0d8e0c545064a45a5361b1c4f88a4525323ebc1878b7b15713ebe4f88b7b0d8e16dc94d8a4525324a7a5d3c28901723d82522d299148a4a645308c450de21aec80e8a2893e31b1c94d8faf251a3efc8af89f1174e07548d7529fa37e476a7d7c6c725363ebc7df923d22bf16dc8df89e522be27ba91cc5b7237f07547d54fbf94a229848af8a5e9f5f1b1c94d815d066a0ce47d7815d237a3efc8df823f067605743244fbf82ba46f42db81d509be3eac8994faf82ba46f411f84df1412290c52684f11f5d192662286f10dde1b3476686491e8a0f047df46c789ae1b1a7d7c51d25291b1e2e3929b0d8e4a645318faf16f62aea7d7c489061a48e2363c5c725364a344f98bab170e147453181d509e21b1c55d8d85047e2ea42c48f6923c11b1e2e0851d05963ebc38387090d8e1b9294dd24f09be4a6a94ec5bb0b7a2aba94dc5c71a9a48ac94d8865062a2aaa94dc5c70f8316dc3e08faa8b8f0cc42e391c79762458e26f8b78962f1dac2768fae8b8f171c58b929b22c616c43e7815d09a613948e38b4ea537171c8b1929982ba3c6a94bc1bf2515492e3b78f27014a0d249259294a52715f42b1527d8b920c1a58bc4df0b8f2dd458b8a4f0b8e2ab494991bc8b8f2dfc93e851d02ba171c19a83370b6208fc3b584ed2529171e0ae87ab06760d2c1a484e1166e3c9c05283cd2092134c5b184590b8e1c247f04b1796ea2c5c93e52958afa3ebc7b4cf690ac5465e8cb91eea527057493e4fab8b9a3b547cc4e079f561b62357c6050d5e13f22efc51d08b6177c35c865b1c0e11d4172529189ea2cea947c97b09b6265a946c4630d551b1e22c85348b8f0b2c2e386c6a51705240c052859f6e3e626c4cd890ac54a061bc84088fa31f448f7527989be47ca930c4df13b5279627789e4a4b713bc2788868a2a345448f752038126028422a83e5080547be28e85628d5705743b584d30d56410a8eac1d5215a09b48e5c6510d81471e1e8925296cf137c26b8b66a383137c26b8b00a30b137c26b8a4483e307c4710511d81aa0eca7a7c4a5094e10c42844ec1821a06021f7c0970a150cc619883ef162f057488e4af1814211424e5c3c11e9d1ee615986d38f7231121f1c42d07c50fbe57882d31e9a1b4c76083ef173a2c5c4f8899b0b6e173437b85e913950fbe36983ef09ae13645b94ec18da60fbc3e1cb7f09be2eda369c6d31d822bc41698f4d0f86265c8c289ec92d70acc2cd47c395e21f0c4b549cb856644e24b5c2d31e9a272c4b59185988a15f41598df087e715f41f94ec18da60fbc5b684df173d362e23585b28da72bc41698f4d07de1b4c26b84d9130e0c746a6885e8da72bc41698f4d230a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc3b482d1035e3d340e687c7235e1f22016c7cf007200b427d8769061e1ddc180833b1a4a1f3c7aa85470f9113ee01686fb0f9e16ec96b874f013a024427d81391a160bbc3e381cd0f1a11542e690cd0c1f1bc41bc92c289f71bec2448037027e041425744f98b9a1f3a016c6fb0f9e00dc016830f0ed213e43de813e89f34b5c3a78099012200ec00b8139037e334479c82ef0e76058c0ed8d0d00e605cc64a402d807600dc5f481211a4a1224389809d013200e4016877706021e0c09f8cd106a6142c69a8d5301620a1c30784f909f63d7a3c1c0390eee0c0409086fb007604e43c18d148f7b04043d2c10525a91e0e01d803717d202bc3bb8d2509124b5c389809d013200b41a3850b1aa6064427c81b30c56189c2f68fc90d2a401c7ba82871a4234c47158d348df712243e7809d013200e401b86fb0e4a335c5f78315026a0c6c3bb8d1b0ed20c041a3908b0a1601242d48d69099e13d43de46fb806e05140a186fb0f4a1e0c08084e70e751e0e00b81bf021d1bee01b814301ca05143e781050ed213243e792d70e9e00e401b8301068e0d4c3c18235059a073417286630df63112692c03b0072349401b8be3013a02443c683b908aa34a296bc7cf06320c7418987690e4a1ddc1688f431e5a4b5639d84e70f494b4e2468010a5a347bc0e6823f04f54b3e8698542a59b303c1289208a5973d040f34d758b7e35d2804c2f7201103be27680eea3c701c420448fda3c623f28bfc56b22fd2f560198bd49f3700c47cd45dd831e177233dc2710cf54b2617990f6a10f151c7498fb903f516961dd802500890046094908707723c1c3708011000616925e1c05917854b1e16182bb01494b1678e810aa5871aec29b52c183b60ba27e9c0cb1fa54afe0ed8f049c730a7c71c52bd850209fc15d825ca2b301ac8ac5077a0ee31aa2cac7d90b2a100a95dc4a723da129295cd19322cd4ade2578140a56b0e2429e52b3817601da90cca3724314ac629392af870e14f2956c5450a7e149c1c552ab8b5e169c1824a6f8b6e29ba954c13b04754a9e26684d30a42069c05247038e06137c2728af6a54b118c233816aa547067c0b552a1830e4a7e0c180d902192e7e16c816a970f48745c38b9ea53b0f8400e529b96fa16245bf5299893a0352946c01d02b24972944c46b06ed362e2e48d8a9c5b46940c34ddb848609a26eac4ed0ba932d61c3846509092b5656a8ae309b62b5a56ac4d709c22b52656c1a9066932866508e2d196a09946ed4ca1994209841338cac994332841318dd4a4f3464c8105275a0a61854268525b89da350292bc527070a14f23cec15b0f39494614c8258a04311a4810524f85320a7c2b8524b85320952578c09315e148e61888317142d335e66b8133024e2fba91bc1a502d5259e18c8966a467034c08d40ef883203ba917c2a304b9489e08384850b620baa90ad04f22ce463a909c09324ad29be2e08a6ea3e349f47ab8cb8a087410c26951ed88620eb28f0c3d10805413e16890209bbf04b482743e188e2056c1f08ddf09a50f8626684cf07c2056c78051df814a476e28091d782ae133a8e1c01d2336470a8e5c3652335470e07d82eaa14b3a9c8528ebaa2cf17248b34fa39f4614fa8dfc53f0b5e149c17691a581f600728cdc2d50039360e2db8c450676360a8c9c2d9003945e67248e7d064a365a85fc033217d45d623184d302fa1caa5c3c4f1170d2d965ac8b64a2bf056c26941b78a0606dc285514b82f604fa0dbc157036e06028a4c5c908da0b642d9448f88ba13d4247495b92b213bc4ad51439d96007407e8480a26701c4203512382020bba88dc5b106052d965ad84f516c9445692d887109ea21aa344c0350d113efe0ab84d281b7036c06e85b29af301ac0c1479d88e2133a1efc52504a215c42bc8d851be244541ef815d22360cdc27680671f7e1e743bf87cf0b8635e21efc3df222b094429285750ae210bc2548fde9f7f15e40ae911b09da3d421efc2510a4a15d42b8842f1be20f7c00c8d5b066e055405282bb04fa05ec1ad4d5b8692356a7b4c4a90e020d6a6f8c06b058609f26a4c57d08ad35166a6884297b3095c4a74ba39a922f9c1dc8d4496f70c2c596c30d100d2c5e0ae84d29563099c0314a6f8b7e2e5a52eca0103aa29d2522c1d503a624d250ac365075d284628e8560904f3e2c11d47db8afa171e6f88c4487030e042e346c781ca2cb22efc1d50bbd1a9e35d91748c93472c13745c786fe2bf2198c6490662171c5d886c7066219242e38bb10d4e2994187922b15791f061878a648d8f0b4c16b914b14c91a9e32485c706622ec49158d4d157a0c5443c45c78c920cc42e384d709be2e8c5bb83310c92171c5de846302ba4454269842d0d4e041c5378a1525311aae0ae91bc8b8f1aac3e082d705a6171c32483310fb6137c3e082d705a6171c32483310d8d1aae3e082d705a616c42e3864906621aac9098a5c8f831924198929909ae1f0455b8b7b0c924a6419885c7170645523e0c5c70c920cc494c87c1061e29723edcf350eb51f06927864906624a645b3475b8eb64854508475b861e47b2363d1c31491171e19886490d8e29c43ad85b105ae487c3248331158a171c3558f35061a22123adc64906624a6490f46c785a62f62324c64905a60b5c363875b229229a23adc75b0f821b1c32482d72472) (ReplayFast.packedGroup 6 0x16040ea854b0d861af438586dd22de453c8e2859b174f104c0ce8ba69a1b06ec21cc34f06b50ef644b891f0b6e31641de84390a7e14642d78f4d123622ec18788cf060e0c140f6833b0a9638fc249c6c30e1510e648f891b0872149429c891d09263634631c9cb2281124e4718c63123d10e648d88e318b2150c21c849318c723c4349c4451b19124e2db802d19b60e1447f917d0b9a1bdc36184d92186152c487839905e6242493c88ce88730de448d88e30b6e147c291891d0b9a1bdc37785e91d9a168436188f10872124c63145a1888a4712249ccdb11fe1364487846919d510e648d88e30b6e153c21c86930b9910e648d88e30e7a1104225917d1ea20a4c17984391cad0ef644b8c59123e16dc2d585a71e9a150c45d8379061e0c6c471891b119e1724484839922fa17347a886f70dde067434886c30d4a0ef41df90c30a9e112c81185a10925318e1cc890898b3160448d495f83be06ba3e7c3dd09991f268a78fb71aed1f160df835a8f632524187895e8f5b02e42098f608f1b147435f86c925a214c22b0d1770ac106de0818f35036d12862fa842509411da6129824d06611d9e0cf80cb1f491d960179012872b0bdc1ca40f38c2218340794603818e00dc0d486028ebf105c1b183a08e8b066c72047378a4a15c2398c0371a61122e05880468137026c245809d0132142c01687310e6e00b401c874506020cec391802c8e8b0c3c01b8d25027e06fc3bb47318136122c04e80990a1600b4398873789e21c8c01c87688e6300b418787051a4a132408187768e4713c4709470589e2354a04dc48b013613e43b2809d0132142c01c84af096e0c3c3ba8301060e34d419d85b1099e1ec4709469f88923462245c09b0916048425b4491861a1dfa245c02d0e5a122c26f87ab02064802245c72d005a00dc09f81bf2401026e04e80990a1600b401b809b0286122c66b872c891700dc0a1803b0072335c3d2909d1d4238946b48cfd0f923dc222ec15d23550536054801f1f65026e00b809b021a043c01b872481371c1404d87650f761eb418d87210206137439b409b8e0a1ec404e80990a1613e401c8017213a026c3e2814d0e5a040c3a281651ad238946ca82f702961dfc8898784829b04b46b4409b88ba42742e08099007600e400b8ea11c4a35a43e4848b0922026c0b6810902ca04846ca8f630c2e3db418c869f03f202040028fb28137170401c8e251ad200ec750848b09221f2422e909d0136026400b8723021205940908d950326035c7b186110c2e3e147b6814d20b60c8c72383192012095439782bf1cb91c8e081802d09ae0c6c391445da13a170401c876f0ece11747128d6909221d743af873102061f3a3afc7670132005c0b681651b2a052c8de875e8e0b027404c850b007600e400b8463099e1e3438285c1213a31643b78ea11c4a35a424584910eba318c69a810898c735a479981791a1a1c6a62cd09d08c6133c0168c5918c61d1479981791ad21cb4686c1291b89318e00b816d021200e47128d6905ee34d43bf4c59a13a138c01c8e2500763a843e48463099e3164799874098b335a400b810902f205f46e28cc70252063400f83190c851c1623187650f76316439b8f330e0931662318765099e005c0b68d0d02111e36231809d0132142c267802d002e13c43b2878d02da042468687ba8f1b118c27887371e661e9418d878c8f6f0b3c822470586361c8227cc4f90f6e3164382830f013a026428585b518c6354e6c18d2c9a1b34d46864c639c261dc404e8091007200dc2e6845521561bdc6b18e1f18c617a40cc90090b3934d604c8037002e34b41a381631a6306fc081813e9a5b00e4180473589be138c39a4d25861e0c6c38e4d15859a0ca23dbc4f90f6e13c401647b798b21c14187877500720c0419d84f90f6e45f43824d0d861e1dd2668c75d192b360c1804c59805a13e43b284f1013a026428587050072384c3b4c33b0ed20c043ae47cf825a1c6a3e4c5471ea112463b48f4505ee1242382c7050edd1f1e05781ad1f8e01123dec3b71d191ec601684f109de1eb23d2c4f10e411c1627c87048f1b13c43dd4705813a0264285802d0f761e5438283990fad1c1627890a309e200ec01c80372126354c62c8e0f0efe085c180832106760d1c3328fe10f0a3e4c7c487071ec63dd433887048ed300e417a82f31a5913e604e8039006e172427c87690ede1dfc185830d0eaa1cb425681451bb23c0c68b8359047608d429d85508ed313e42e48769005a0c3c18d871d1e6a1dde27187328ed300b43b48f3509c61cc23b4c75d062a1c6a392c1bf028913e601684f909be1eaa27cc4f9005a137c3b144f9805a172418784c989be1dca016c7cf005a1ec427c87690e4a172426447258f9e1c9427c87690b6200e418384c88e4b1f3c3e4802d0f6200ec25584ed228913e63e787c90b7200b43d8803b0f4a1c942d884ab09da13e43778ecd22dd1c963e7802d0f621e0c3bb83150f1a1c923d2c7cf005a1ec43c18777062a1c942d5878d9e5a353496a47838b92422a3a7c4ed1c251cee37b85cc8e27327c36e402d805a1f2237dc03909f716bc2d38306805b00b43bb803906020cec8be87ce805b13ec01681170e4a1f3c187876922461e9417744fb839a1f3c96b874f061e1da40ef91af0f8d00b63e792d70e9e00b439283150636)) (q (ReplayFast.packedGroup 6 0x4ce463f80b90436008c02385eb0d0a4c746488435085e3234643934b8ebe4d262468c72a68f088c1015325883a4c946465345801e07d29a1c59719214d068748184a67f165c644533d8166011a99dc35319014ce61dc933797824cd677c8c8aa667089c029533182563d8a85cc05b21714cbe0c68c72a65b016c02e8c7d190e108c6e9532b9cd6323a106c20d042a323c63c8bc10b2e39ac644532981720a5410a93278772424a723c3fb1c8d4c962088603191106560ce8195191a132c63a5323a01231ca990c583190206548748c74a63f32041ab8c76a63b165c63f531b8b9e320298cc54706be107c1d3531780d6061a98ac4811e6634ea629d31518a60ee47455315876a0edc6305313843637a224bc49d092e16ca68dcc13025a346a2a6c51b0a993f160578fc49a27464c65c44a58b92129267bc135025a344a678cdfd19e10fc69898cf707e23222989c3f707d2321a2fcc0a90bf14c4610b804aa61f071c03e530d86ce0e3a985cdd1043a30ba984c339034a0cca3f6c7ed120603ac45f50e7941e26fc0ea8abca12f0734873489389be138c4494ccf81be058a098cccf0262425a62ac3b9076a3152983c38f06ce101a982c79b07214c0e764840680a302e4028530188fa0e3a606c12b18194bfe00d82dca5fb076c89150d38712434c66d52fb803611bc5e8c4d317a21332907d20f20354be62be85b70b9a1f6c3c686f6920f241c26f891e9203138c26f8900a4bb102c203837907823fca90bc1bf020636025cec01d02c249725a2c38307a2102248ecb45242e2e7205fc0bf00e9245648a891d09ba2e7297bc62f027d4bd617b8d7aa5e7144c0c881b2a5e30aac2b852ef879e15ba976c449144d3b5676a8d76a5d72824189893ea5d30c648b252e789963bea4aac31912a94b9618c8800a5c709446c252e1861e292296fc82903aa221296ec90701d6230a0a3c1bf028d4b6e44380eb14e94b66166824306554a169428d36a5af09440f252d585820a023c6c2af0f194b4624c83aaa573036c00e51bb88c61204877c4d321de13328d5c5790b31467606181c4a2ef0e2423f511fa572007271cc4351c7142461ea911e995b069c6564dfb9bf642446104dfb9bf608541088ddc9bf7374410d8dfa8cab00bc018803517d1075e05882850392008c130821b056e19540eb4ea19d42086c781514588c60b5c0b0919ca27713bc8575121867e0b3c193511b81b2037426751138b0216fc22b50a3854a3f4a84ec5a92235424e20f9120a0cf10941d84d739ae6083c10c8dfa9ae737741098dd082e705d40b98d72a08b073c0e88a709d43008c750502f85561642809c12b026a2fba7e3c0d702353dc606d81089ebf0694197802a99eb33ec1dc8cf48f8f062c3e34f538cb20ada7a2c263050a0ada790c53b03d13c0e80182b69d43086c0214e57867644ea723c4231e412f460d38162826304c40d58ccf17a1390684c87149c7f00741c381e880a3072413080509c4b31fc63c8fcb18f9387e00d838c9af706346bd4e0f831a04ac6bdd02f0231358e0638f869a6b108c2044d318542081a37fc0931f15003600680130dfd161e329823489e7161c27985d09a0f0abc2ce4c9f820a0bba64cd19b003a03dc1754c5985a247c2492c1071e8123fe2d885ab094923662be86a71f311eb6222837d077b166464c852e84d30ef413488bb112e07340ef8919123e46bc48d473d86fe1ce690785368e13160468346f39aea0fe617987c884d30ef444b826907f1186e30d854887f3225c016891f061e0c6c46787e907f23164379891903ba3d5419d870903da07fc11091251a1a0d6c48d81c3014a1ce448485c9197216c42d791930a7a0ea41c288e30956113c4788435088a3af239cc5b71e8e3d4437b84f50d86243c2a585190a3e24741ed85748e13247c1878301119d1bce62c85b70de60cec7a946f3839a0c040f68d7512350fe648d86f307f21c22379c225229e0cec1804269923e0c8c0e6830f119e361411f891b0b0246bc48c82690b021cf439c81dd11560ac415a8d7b238a45f47a8819d08261762327cecb08fd0fe63798f4684d307342cd86db0d7619346bb891903ba09a445543bd912e247c2db83bd123234c43d682af057e0b1415e88ab11b2233c0d788bb03aa0fe46c2823f04d2327c32743f991560fe436d859b0af215f448e82550ae10fe60ea86bb0c9a42b47cc826f06f2247402f83f911e2102c22a83cf0811236648f85b7005a0c5418787e911760ba41778f0505aa16c408288d904aa007447f833f124a19c47ec88fd237605241e884d2924b1b6c383859b1a6e15e42b8891c8f5b0ef448c8897123e34c449287ad046a358c4678315061e1fa445d82e905de3c142d88105026e34d41ad4d6386020cec1a388d91ac6247c2db85cd22a63d54378891d0af219c42b8823f20cd1eb648f85b70e7a1ce40f682091236146c2c08d750a961b0c35e870b0dba45bc8a791c50b36067414487ad03aa358e0d788ba9a6b0d440d481a5099e23f2492c91f0b6e34d40f6891b0a3616042a586c3124934d611a8d35119e354e1a683009a6b247c18788bb05de3c1478588d906b60cfc15182ab0ae234d2698c91f0b5e0ba445d830f119e34c42d785a706060cec8be891a9a6b454c48e4d31877a247c2d782e91176146448c85b70e7a1ce40f6891b1aea) (q (ReplayFast.packedGroup 6 0x4cd463b807d191a06a40d38c73190231d46e7829305f601640f98f9b087e35ea0f9c1ef1782024c7ed407d83de2f040498fdb18e64e04644841303de2f0499a8c77016601f4642834518f602840f981a519020a4c17d83b10fb21224643805d1b4107ce1a28c7b03de2f0463a938119124cd463b8513082601f46428189014241a430c868107621f642448c87098e13f20f7c1a12702322403e8c8501420eec2838c8283434e0464481a1081e321c2098c8d00fa32149688c8a83434e0464480b3034231dc0f78c8118e604ac0d48c8d0a2606946e7834525ea31ea0f7d381191202cc0f781f3178231cc1a28c7b27023224059836d03120a4c17d93830c6d0db69c08c89016601f4642834518f6028402e8059010a321c63a836d034a31cc640909509120eca0f9c1a118ee4e0464480b3068a31ec0f980590002002463a81a518e63204094910b048107ce0d08c7727023224059807d190a0d1463d80a103e632442838c830dfe0a4c1468c8118fa06a49c29103191a16941f8851308991bfe9c08c89016607bc1a28c7b0312409a0f9d381191202cc03e8c85068a31ec019818901424dfc14a8fbd0bda16940228c8300060d941d984891b6a31ca0d0d381191202cc1a28c7b03124cd40d08bc118e645a464040b3816602dc86e41ef83de07cc5e044d584e2095a0f9d33518ee01f4642938119120d1463d80a101260eb41d887d906ca0dbc2448c87080a3e2c02e8dfd024231cc5ea8c81034a06a463a84d5191a131c57a41ef80fa32141a28c7b031202840f783ad0fb20d946438c8300ba009410b876483df0d1463d829303e607bc64093851ee64dd203ec07d18e518ce10b908283f30ed4319407da7023224208834518f606249c78c77016e01f42468c8d0352069c6408c751b9e0a4c17d80591f36048409486ff178101f69c08c89271e31dc05b841100fa32040d28c7503f204ac5e141f9868a31ec1438c7f00fa32049c08c89271e31dc20880b700222f041a28c7b1de231e410782f703f101f69c08c89271e31dc20880b700222f040498c8f1dde01f463c538fa7023224208834518f64cd40cf81a303422f0463a8c8d190202cc24686ea811f09c40474f739ee6012a9c2c1a126f90d161a2938f18ee4cd49c2538f868a04ac63953818142024c22a5337816a02c486ed33718ed0d161a2809f04110d169c083450cef08946474345a70231e41a290dc8c1708a46474345a7222f0401182f10c16062405880430bd619dc7c99375068a32029bac1a1034a31dc9ba8c72868b02c41448ea1068a097c130938ea7234e0499a822708714e3e63e832322494e361d88c84a71704b45e05389825631da9c3cf8717814e169bf8bc08c17082c04980530c154e0e105809300a5182e04f8bc1191e3a543055381813e080a9bfc12d18e54df609a8c76a6f7321464692d1190d4dde2f58f9306794dd67c88c74a5e709c4163500da05a320a305c21d18f10d8605992f28173082c21b822b045208945e08c7f0c1631e40118361190a0ee499e85ef0c5a403405c843518ee3234979c13525e54036154859286c3008c21b84330a0e4034641855d07764cf42f58fcd0d06091c63e9103190e0fc4207836107894cce2cb90dd991e08a463f500d855210cc2c741f9a66a31dc095803703f2151c6488c8f1e2a321c80680c518fe0a1c86e90fea01b10bc15580a5034a31d4806910318f907e60e381f921bb437431e503da07a4cd463b812b031a4dd463d93330c7a3c1c08e8119091212349bb8dcea667071c83e90ff19220a0c1cf4515818a4cca03ec07d0a2a322281ec20b04323fa463f4515806a4cd463b818d0256104405b937918f60bd486e903d1f4218ac28a81b2a07b4cd463b818d006a047408c848d0012373c6468605034e0a2414b8c7f1922031481e50dda66a31dc05b812b031a3c1c316811d023206b424680d11b9e05b464690dd190e3c54647537985ea071c107829303ea18f47e48f071f7a002408c407d85ea4cd463b812b031a4dd463d81c7041e0a4c0fa807d0c7a31d4783811d091212349bbcc8d034e18529bacc8f04563b829b9c22706b54dc617a8c72a6df1224285536d8b9e324284ac19900620bec0058fbd1f863f2400781fc801700240059094a6d70a0c14d829d18f632040e582fb20eb07f47bb9074a6d33bcc64641c983920a3410881f6a6cf0a141308ea0a2bb006c15382090612160c8ae53659f263934178936398e604b408e5361835215ac269850ca6bf413463d535d8aba09729adc037018a0292998c2f1266231ca9acc32302da058a33ec18f00b60a3c3028f7d0cfa05b47c6834518ea0c8c0b1535780b60a3c7de502b850e0a3463f902b18f94d568728c8ea69700e40218025003a3ed46414f15806a103c02e80b726964d44646824918fe4d4c9978fbd0d2a3f243138f1508924d3a9a5c0b7006a103c02e824918fe4d4c9a5932f1f794d2e7dd9355269632329aac2af0356165c648858306b53c5678a8c7900aa082c115859718f63244964858319014d4602e8c8f049231fc9a9933918ee02dc20880350322144c38686951eda189c9a8934f012e3e2a9a9c283050e31ec1158202a6a34ce463b85130322323c1248c7f016e189c9a780551e2a082c115859718f231ec64892c90e0232029a7c12103654d360cd8c728173) (ReplayFast.packedGroup 6 0xa6414e8c7d19020bec3118744864b08b463f8c7303361a04642848d002a034414f860b051e3f0c19282fb07934cec63b428f810231d400d805b00ba31f41478c86864b08b463f829f0c1631cc0cd8681190a123400a80d10ad508b6639819b0d023214246801501a24cdc1168bc1266a31dc1e48c91064a15ae0958db4864b016c02e8c7d190e0c948bf43c9a66e31cc0cd8681190a123400a8547041a0032192c08118ea1a046428c7301a20c8c1978c8105f61d1482c85f6845b4cdc116428f885e15ac12e816107c908b6639801502a3066c826400d8c7e00341d34081810216446488e3b18f631cc0c9801500fa0a7c305815126b641345e041518b223244639819300b21a046428031002a10342178435085218246438c8d19121a3c1b1848d010e0e82040cc731c7631ec17b8c7f02a238ec63d8681190a31cc00b807d01023204116840d08224c9405285fd17821b5c63b422d98fe4cdc2c88c9118e6064c02c8681190a0054068807d1f8612242468c8d086a142a040c151266e16446488e3b18f631cc0c980590d0232140188015002e01f41168ff70dd60a3c2ec8f850d2e12242468c7d06463234040825d014a15742b58c8706c60f2425d9212845b1a046428c73002e01f42068411014a322406385fd1782431c63b4151a66e16446488e3b18f631cc0c98681190a034403e82ab054a320463e82fb064a08b41478151083a12ec7e88c8c8b2338ec63d8c73032601643408c85002a151c20f8f090c7231fc99b861f0b222f0417d8dcf190118e678480a30d02321471d8c7b0a8e31cc0c980d100fa0a6414e8c7d1902072c9b5832505f62bd424486e9191a18e47c290df02a13c263408c851c7631ec2a38c731e120bdc0914f0998e638ec63d82f70b231a04642841f18e6064c00a805900621824347870d1eda38ec63d854701a23e6c31b81fd041a004c0e38c7f074631e4020859082471a046428c7301a2005c03e80a7016602946448427084632340918c869c7738ec286d3370a1938ee0a48f0918e638ec15082a718fa320417a828e9c7738ec648805918e6064c00a803102923c243028f070d023214068807d0412080c17882d926663f0c3a280e3191212246468471084e141271dc05918e6064c00a803102923c243028f070d02321406882a904120bc471d4f098d02321400b807d081a107c20e8c91191a0aa410480a505b2038c238846d2425176663980590326005401885d8851f31cc02c8193002a00c41474e3b8e8a323421a80849c1f16b40714dfd85ee31ca6e7c29d054631fc63e9337042a42e26bdc21718f5349e6408dd318f92f56639801700fa2f52340c01b0d020eb25eacd27019a320481282fb18f51a0634082f118e6028c1048bc385ee31ea340c68108623234639840d0336109464480b301a200542158c8700ba3e6c09080971f164e2a340c01b0759126664684991915122e10a848b000a07d2311cf7720b508b6311867f0459189676f8c8c8c3f4cdc2a3908518f2165c9958c88898f4ce48498bc0832f085c5e04081881a03442198435085e32146468c87098e065c1b180808c17005c03e80a7016602942148c888b233bc45e0456980fa142a27ec33504b90a3e386867f1f1902061e4832326b90056141801501020822042c07d0e8a047c9b78c8c81030b6417884fd19220a3c64280850aba005404680810506006c00b82030416182c63f8285051231f464085690ad60bfc2d98c8718e63b2c070836318ea16445e093350456088c63b8c7917fa4cc43088697207a0e3c1e28dfd191116460968fb3004631e474a8c8e89fb164400a429198fe182c101428f802a0a441478c8109fa32442c8c28b0a1b4d5463f44fd803645747c0428f85b2021400d8297051e324463e856922ce3e02148c01505060822042c01505060214648828b18fe0a443058206852300540428c91052231f489a8297068e3202042c015050603440428429086610d42178c89190a3234643820905e2021c639848d0e8a3c243af408787724d445e040858506163a00ac28318f60a5464880150b2231ec1468c7d05263204042832f0036005c9298015052a324403e8087191a13f423680e289fb4d84238850c810f31ec1468c7d052a32442b58c870aba0a4c6408085065e31d4191828718fe005400b8e3b18ee2f0c644808d0112034400d8513098e065c312869d0d020f2427e836309123e04642408598f60a1c63f807d050600541498c81002e02941468c7d05863c9200ac01718f62f0c644828718fe0a4c64082951922020414180d100fa10d4646801506a20d4c1788c770a26383c6394015852a32442178c87086632141b18435191a005c1468c7d050e31fc1498c81011a021c04280d100360c8c929832f18ea131c0cb861f0c4a1a741e4855d21fa31e40e3801500462f041248c8e97870a54648807d085240aa57ac295091a151c83a46e38dc6321237fc0330166085c1798f751f924d5c30cc19918e5023e14c808e89170854245444d8a8e31ec1148efe887f32041b6c0b306a631dc0c88f7b06c10d161a290e518f50d161a28bc10166151c648858319020a4c639819920990d1603e933518ee3c54643842d204a4d6c63d829f0a8e32420f9c0c71de507be6d38c8a83433db482d407d83120d1463d9381191202cc0d081ef1782)))) (q (q (ReplayFast.packedGroup 6 0xbc4017800b00fa068463f867d03fa083664482018822103c209937b191507f6066807d081a40920d0c2af1cad048e19185f6823f14942a140e18a0e0c242a883710a85023663e8e4f18e9020e21480831b35021627181b2810702542c94081a6462f02027c429002b033422a401387f61142008c36308361a141d1854718f61d7c24480350d0601740088c7d0dda157c25d801321ca31fa009cfcd00fa4cdc123869518f2067474a8c8d01461412008c36308361a141d1803500ba113463f93370c321a52006cbc10106022c046801100fa003414f9034802300e49af400d98fe31dc5e0800d081a164a006c2a9055631ec8638c8080171a04642808118ea002c20e8417191a43a4643400b810231d4639801501a2005c03e800b191a004c08f800d19220a3c21a80a5002232242fe903f018e31dc63f8bc10252436a008c11f001632340068c91051e03840098c73002a03440088c77031a15aa008c011023e0034648828f001632340708013009e31ec3408c8518e600c400a8017266a38e499c8bc118fe417c042868d0d1e3db42f9848b0226012a042c681190a4ce40068c91001632340089335178231cc00a80310026047c070828f20be1d7c9908c8680230034648804f18f6002c64680170416004463b93351c722f0410a8c7e8023047c0068c91051e002c64680e100261a046428c73002a03440c68011010a36d2006c00b191a047c0708013010231d43408c8518e60054068801700fa048c63f903f1912003410581a118ee06340088bc126b603142168f87190e048402e8db48343047c0058c8d024631fc0098c73009e31ec07080150d0232142a390952675003608f800b191a005c0408c75024631fc81f8c890d0232140278c7b0a8e03840098c73002a00340c68c77266a131a091c681190a013c63d85470016323408f80e1002631cc00a8017041a00340c68c77266a17d45e093291911047e009804f18f61a046428c73002a048c08f81fd1922151c84a8c81053a0a8c63f8c7d041a165c2f38c890c821a3c7499319190e3b6c641411f8146004c0278c7b001632343408c8518e6034403f80b3266e322463f8bd5053e0a6408f8c9118fa185c2a381a083fb004c0278c7b18e6005406882ab054a320463e819905f640ca091c013009e31ec0058c8d010231d4639801501a2132c643805d024607f464882ab1902066480f41fd8246020463a800b191a132c64384bb0026013c63d8681190a31cc00a8547212a1a1c640855f054631f2091c0a30026002c6468c7301a201fc0599337191231fc5ea829f0532047c6488c7d0c221a5c0914013809e31ec0058c8d0d02321403e8489002602cc99b80e1191231fc0518bd5053e0a642828c9118fa151c82d90b50245004e3408c8518e612240278c7b0016323400a80170026063463b93350a1a2f0464881fd0bea322499c8217212507f60518e14802731cc0278c7b05ee31cc244800b191a0054068820100263244147850d27123e6a009c201009e31ec0058c8d010231d43408c8518e600c400a80d1002e151c1928fbd1f3618dc7dd8fc9024208340fe8c7f0026071c81f83a318f232241dc8f1717810c960058c8d010231d400b807d00ba321c21684cb24260292100c00b191a020463a807d01460c9402e8201190d0c961928c7f012a013c63d8c73006200540688fbd1f363f24090859119220a9463e8f75041608549c345918d02321400a8547041a07ea192c04f18f61a046428c730062005414f8299192231f42a3805b1eca416a042c12100aa2f02027c00b191a013c1508c7d0552324402d8015053631fc99b8c7300620a9c64081990c121a7409180a301a201f40428c7720ba15aa091c08118ea1a0464284bb09961bb46434085809e0a8463e805b002a0a6c63f933718e600c41538c810332182434e82a91922028c0058c8d010231d43408c85010a12241928efb190e12ec3764085809e0a6c63f933718e60a9c6408199054231f402d82a9192202540058c8d010231d400a80d11b6a0484774931d02b63b7c644404f80163234639801501a201f40708085009e3244147843504120bc47e1819919024574285404f8246013a148c12d0095021602780851922048e9998202810b31cc0918115022e002c64680e10d023214018801501a20a3c21a86051e0e0212091cc730912002c64680e1002a03441488123031a066498f450d886a3852192c42d25cd0a460058c8d010231d403e805d190e10b4100c4cb0a09048e7cd82f10411013e0058c8d01c2020463a8681190a31cc018801501a2006c00b807d191217d42138c77014a06340638bc10252048c24485050976132c643805d06c63fdc1008697004a008c1e18c8318f20f9c0278c8e8247002c646808118ea1a046428c73002a03446da868900ba0edc6438c8309963b6a070c01700fa029c05980a5084e3222005c12301c20bc40058c7b045b0a9c10440e1801631ec09182a718e6066c3408c85091a020463a80e101be0054068822d1f86016c02e8c7d190e0cbc89a82090ada0bfc2d9422da66e0a42091c00b18f614346408681190a034463993710e8a3e840058c7b0336123401880151f864d5c63e82a1051e4db2005cdfd045a31fc3408c85064a32442a3859118e6066c246801501a2048c0058fc28b231a046428c7301a2) (ReplayFast.packedGroup 6 0x1e0088c7b010e32240ca81b31782023c10a828703f63e242f586410d1e020499b8043000e4cbc1d38c77091231cc0cd8c8d084e38520cac54702a3020c6484081811e004463d81b30101021e1c9808f002231ec14381b31782085499b807d2652021c1dc84111922054463e82a5014a31cc0ca8711005e1a547de876520be17ac7e480050096045c0fa4195833206846404151802231ec0d98bc1011e4ca464881511902065463981a18336160c6464195802231ec0e5805b082206cc5e083b9011e0a1c10a9337005e1a547de905f0bd63f2402581f5022e31ca0a8c01118f6072c02d841103662f040478287042a4cdc01786191f7a3f240fa80b385f631ca008c0b3055232440478011267d011e0f78c8c8023323c05982a118fa016c1538c8105523244141808f03662f040088c850fb2321c20d855f008e089410282f118e606642f0404798fa4cdc0d98bc118f2086c7e5401181660a841548011008e321c723836707f61cdc1c6404781660a8463e82a91922023c99b82af0abe011c10582251c49011e05982a118fa0aa4648855f0022023c99b82af02a2389429d92cb0409004605982a919220a9c64082a118fa0a0c047933703662f046418025076e06840ca8c87002217ac10f804683434cdc0d98bc1041608940238c790be209847a94195840a06cc5e08c83076e009405982a91922107c1508c7d00b60a9c6408283011e068463b821f266e06cc5e08765269a065431241518366087c5e040b3807201f40598c891f4a321c0e48151190907260598c89007201f481b4151816632249b480b31912023c0418c91269a0a2c1b1841700ba4cdc0d98bc1005e3ef47dd824705164cdc02e81b3178200bc304869d017315ec22783e7078902ce6478203011e0abc98e80b91921023e63f81d903662f0410b81f3191231fc047803b03662f0403e80b318f2054463e81c9014a0a7c14e8c911902105437f41c9851a016c0f98c8918fe023c0d98bc1005e103421886ff087e32320a8c1c9051e31fa059c1f3191231fc047803b02a206cc5e0807d016507260f98c8918fe023c01d8151191e06cc5e0807d041608bc1148c7918f602ce05985eb1f12072483f8c7d192210cc81440b383662f04059937f200d07ce63f8ee3011f023c22a808f190a054403e8c8903e6321c1248c7d2052409463d8c7303662f0480b868f0be60ee405982990bca0a4c640835321324c4214cc18d03320f22124c1f3190e3214644808f00fa09248128c7a849305440d98bc1202e1a347b682170bcd07ce644808f00fa409463d8c8502a207cc6488249082206cc5e083b901660a34319428f85324bca0f9c1b317820a5410b81b3178202cc99341978366065a047c151190a07cc051808f058e06cc5e0835918ee0d5410e8217190231e463d8271220a068463e408f82a232140d98bc1011e322405983b9051e10bc64390170d1e17cc025835926f90a3e2068c8502a206cc5e0808f19120ee405986010bb6324483e81d9a6aa31ea047c15103e61034051809d191e06cc5e0807d010640d42118c91058e3234643808f004a008c6418c790a76156a047c25f051e31ec0ec8c79011e31f42af86ca83b341fc31881d8851f0d8c0d98bc126920e9c3458f071fc60bc49a6936283b3097c0e381d90a5a156a0f9c0a3013a323c0d98bc100fa082c117822918f231ec01181f3192241fc3208f890d1e17ac1088c89206a108c6468c87048f1b9c639421187724cf20f9c1b31782008c0418435191232349a483a482a305441238c8482a3054464491271dca1f64204415183662f040f98c7b016608442188433191a324414a815118e508460d98bc1191e08441178c79004607cc63d820b00fa141c64183bb267a17ac7c492c919020a74147424783e631ec10882bd048e32240d98bc1191e08bc63c802304160ee41a2933d191a17ac2f78f890c5a4b241b083c8842307cc63d8c8f042213dc1638c9101460a642a38c850a0e320c2aa87d90c0e0a8c6448409224d0a8e0d98bc107762c9a108c1f318f60aec1238c8904be323c0d98bc10aaa14b41518c850a8e0ee4648821118f209c4254858b085e181a108c211038e008c99e81d90c6a17c2151c1f318f6091c644807d0fb20a3c21882a308663242151cc8d190e103c02e81b3178200bc14a836d26350a3e01d80a4848f01f40418c910a8e1b8a0f9cc8f04520a6c7678eff04fe0b1a091c12302c506ce647933518ee31cc018818d03e632240598247046608ac1188c7f18f631e4095935305ee43fc31e8f6d1e0e18b408c81b30012110c386424783e63224059933518ee31cc0c680311fd231fc9a98247190a1f640f78c8700aa323474285130c4e4d3a123d33518ee31cc0958c73266a31dc0f98c89051e12346468489048e324478a8c87085e15a2147d33518ee31cc0f98c8901663fa463f935308220a3c6d082f100a602541038bc2851f07cc644933518ee091c6488f15190e10bc02d8249a20231f2123cfe918fe4cfc0f9c24701063244639933518ee031c09581f3191a10847358c79031a00c401b807d266e4d4c770822b18f60bdc87f93791f9232049968fbc83674cdc0d94247849231fa0fec64706b5021e6428c7b050e00d4059840d0b2e32442178435190e323402e8363010e4d347de8fbb26920e820d0c135015e)) (q (ReplayFast.packedGroup 6 0x4620f7cb8509e22e6a0cfc19f2339076616b8b9e83973c3428541c98b5216c418241b38732153a0d0cc6918da173c624419798a60eec62b41958a4a15420a8c51b0779048e0668ef28233404c68d411588c616dc2428379241d044e2309176819f12b466e40c98af6166205cc5a30a320e2466d8485039a4792059c3790782478a047c2432241023607a8d80811712dc24040858352142a041c2510ae902067fe8383003901f61ea857480b74804016404b80e602540608f1f04ad011e48384e709c62dd2022c01d1d963eba021c403081200fe0608072802316bc2d38302801f003c71782651bb9003e13382631bad00362c58593085e15d2005c0af25a5001e1ff8076800b06cc0068005000e002c63f80cf05160542005c1d9001a00140058293051a320463e800f18ea061c727400f98e60bdc002828d18fa001c1438c7f001e06cc5e0800d18ee04a40538fb3004a008c6418c7921e6323a007c1b31782003c6bd400d800a001c0648c7f050e31ec0078005000e032463f828518fa0a2c648828718f6022463981b31782003464280110bd64d94244848d0a1a3232008c0070bfa06cc5e080c918fe003464283b918e6029c148400d800a0a24640828518fa0a1c63d808918e6001c053809703662f040058e4d05fa0bfc88e812d09124d2c9b285ea800b001c002800d040217f2006c005036600fc00380cf001a321c008808a801b31cc0d9841b0832003201fc005000e0334106401198e6001c0d98411083e107464485fd001b32440068c8c801f001c04a820b040500160d98bc1000a31ec007820b043e438c63f400f98e606cc5e0812d18e6004405c8011008a17ac3428c7303363234007800518f6010c01f804b05fa0bfc0238c85000e17f404881b31782002c8768c8307760d7c1d08489263a1434648404798e6066c023404b800e0044639819318ea003c0028c7b008600fc63f80a703662f04005804b18fa4d9c63c86771eb1012e0e08e4e8023003c0028c7b008631cc00380a703662f040178f8f0006008c7cd8c7905e20042021c0070016016c02c8c7d18ea393c6ce8357262d00160d98bc118e604b40078c73000e029c0d98bc1000a17ac2f7804b0c5a31dc0c680851f8900160cb8007014e06cc5e08043008a0004002404b9f123e4c639800703662f0400581c1072a41a40464045800e31cc0c68c770bfa066c64680a703662f042d2804b19064ce46429065191500160228c7f032e31cc00380a7012e06cc5e0802f0d2a3ef47c790bf0bd63f240028489009607dc1cc938c808b31cc00380a703662f040648c77031a413201fcc73000e032463b818d019a3224053809703662f0401786951f1e17ac0018025009636d464183b90229003e6398007014e025c0d98bc1005e32040cc800f18fe03340648c8918ee04a401f8c7b05f60e74647808118f100fe63981b31782001c0078c7f019231dc09480451902029c8828c79004600fc37e804300124dda01fc20b1fc5003e0228083000e029c0d98bc1005e31cc640819901663ef47e48fa10d2a189c2f5809700fa320c0898c7b05f6408c2458087011e00fc007821120a2045664284892059044e02281b31782044c0118c790023001c04a8010822731cc640819903662f040178007014e02cc7d8407d83662f04012807c816701146408c73000e02440d98bc1001601740008009190e4184641808300fa17ac7c9812d0679021e17d81f48107001c04a81b31782082c10a820718f501f600380a703662f0404180430bfa4df2022cc81002631ec04380451906002c02e8c8720d6001a022c087001200041788c730332001c05381b3178201f463f80cd0192322463b83bb02523bdc022407d810e016463a800905e231cc0cc800703662f04005807d016617f463b812902323fbc30b816d0cfe048a059c2f118e606cc5e080b31f2604b408c40b383662f042f5821f0105023e6398199000e029c0d98bc1005e002c03e8c890bfa033463b8c7f1f22177463a93591f89021e639819903662f0417893550bc231fa040c0810d2a3e6c2f580030b4a011464183b90a0e3212040c007019a322463980a703662f0402d800918fa04648798f07190617bc2d2401383da0c02008c677040d001e0478007190a004c6448087000e32140d98bc1002231ec0408c730332320403e803b1ba631f405985eb1f120e52059c0b3002632240038c8503662f04047801118f60854041900c8167001c642808118e6066c24c408788664d0a041c02507764cf2009c083000e3214212803b03662f04047801118f6085499b807d016604546e98c7d1dca320c01280870d3217b47e4804300263dd2043c007190a10941d6835d0226321c648807d007602cc08a8dd318fa157c04383c507ce38f205cc18d18ed02ce0898c8700ba001c6428425010e00ec047801118f60a1c0d98bc1042a4cdc03e80b9217202cc69340b9811e004463d8287266e044c643805d03662f0401780870c121a746488007190a10941d6835d017102ce043808f002231ec14381b31782085499b80b30c6d045630c8c808227001c045c7d91909001e003808781160202003cc73000e00445e14013822631ca003c081010e32240d98bc1011e4cdc0088c7b050e08540ca80831922420c1db8c83000e04548438c870846004a08ac11518e5) (q (ReplayFast.packedGroup 6 0x2dee01c833b05f60c0438e4af5807600e42ee8d0e952f077c11a4a77807600dc3ca872d0f761f5c1cc8c57025a3542539c039006e308c17b8be494d3084c6154a61806e33dc5f3812b1815296e96b894e94a300e4526c2f505e634ba470c0390d331a6470148db9d1216b464e48cb838235e2307c05b231a12b404d405b9e5a0bbc5268f410b620b540e684ad0c1e0074398802d00b623842e688db119523862dd85bd0ee9236e37886bb240e14da465c4e30e7d183e3718f2d0b623ebc46d91f70dc63cb42d88faf11b629342568f410c1e16ec2de8a9709d2232a307c2ef0dc63cb42d88faf11b600640e688f30b9a183c92247ad8f5a3cb416a810505de007465a81e48f7b238463287bd1d391eb679682d5020a007430087ad06b22942529cdf3042e30da528c10505de1eb4778813e8f5b3cb42d885af020a0bbc0f086e30ab61eb47a0820505aa00747d781cd1e5e29440df86771c2e4914830856f17a2294a528c1050dc63cb416a85af1e5e0d6c922813f20c218bc2b7922f04f91eb652887ad14af025c2c947ad94a204147a082ef0dc63cb40f0855b05aa007479780530f59294e912891511e64a3c92c8faa8f5b15e410285b11f5e07342d785930b16028421a842f0cf630a41bb85751c2e36f41bc861f030a1eb462286f1258623ca3d6c9a9134e25d44c0851b0f59294679685b1020a0b5400e8faf012a0aec15582a506b609f40df8074949b04147968a3f8b621202518c56f0aea252e1528254920f0df439c48e19d06315462d48db820a4952460c5bd0e7122ee1c490d4801703bc62f8ead1d2e36fc0058d5c90c728b41878a8c8daf294436b8a5a804f370c662802719f519463288dda8fdb35b46e58ccb004e340a111c22300a602549a3476d9d1e3a8c1da8eb6898b0164262476583b20ccc0b5475f8b92129c85b85b10e8b362c88f43a199260e8464b83f71ab11c4629284f68e1b020c2178c0e8dff0abc84b46fd8a4a462a376ca6b09322baa375c4e109d209a20e3ce4d0469021e0e380868dd330fc2cb8c648dcf094413e46e383b60bba0ccc47101c5021e0cc82fb21f2021a196c1a5065a333a36fcaf916660dfc5a846d789ea294a365c5290c61192e7a3864b24411a9e7488e330abe3a1a076c0ed1df91a760c8819b1a3900c601880331a5d1a6617b8d428d1f00dc95c468d99f635947108de70a1a39da345c52907ba15da344c9c3136e0c3440a4687813e024c16346858b660bac06e90ec8d0301cc203467f85b2038a33ec55917f919de06180528ce716bc70740eda3da42da074d1930b923dac68940a981523e0a073c0ed25ba03a40738a4e81db219c3f780ed1051192657584e311b5190605790d68c7f137c45d463d89f2427a31cce4d04120aa439b46378b56129a31ac30f0395037e06f81688c6711242228b408c6303e400e462d85b2086a043c293010d18962e091d08c470f4497d454d815a3d1220bc5b90a99104620b8bc483f310440fc461f84ea0792107c20f259118660bf829c8c2f11a4953461185b20c1a305c295210d182606c914a8c0b0c3c5bd460186ca0dbc24245fd961613c458945f7a18a48ca2f9c56f0aea10cc88b45f1817a43822f6c1931f8d17ae0dd835a84833e847e493450481179e1b383ff071917961978095246e095406c93168bbb16a4884419798a6065c74042998b4e16bc14c45d9855e10dc2ce41cb94d2072c52b84f10bb1176e08b8d60839729dc5398f470dde3b342f381cb1295175e19f917c839729cc53b85e51182072c534876d0bba16048be913b06762984234904923ae176c2eb835a8bcf456c53b8a6914e63d1c3778ecd0bba160489d901914c1072e0e58a3e8bcb138c53445e18b02132a2eec4ed0bb1176e53484df149a135c53084e31182176427690f109c228fc0bc876d0f3a01120e5c4e114d1068e0d181ca8bb329a4518844914ee384c622833b0dee1be42f486b50b3a499428b45d7857a3c8a2d2c2010719065e0cb8e988b230afc8dc457b845a3934199456b8a623e7c24c45698afa16045df456387a20e142044513867a3fec6fa450d841e0bdc8388f7721ed141e95383db23bd124e28d916f0926430a282c57d0d4e406a27bc5750ade0a942c944cb9c0e16620a8c58102a10e7623e839c898f412c68b4499859a0b92245c3051eae0c1a228c2d12429113627188a688870d1c16b8cb8887f0b3c372442788d23272210c1d50d7619749118530883714642cf8fa70ae1106603e85ad0e85105636f85d6881f2b8426f8aea87db11f492341298252063432143c99e5204221dec46307aa43bc242404b8a4a01f408f8ffd04ea012a1d3c03b23950e960b18169034e13321d1cc5107da313a1d0cc931a8d0e768ca838e872b1fb41ca80e901da20921cac86301ce292a1c9c57d23dd08461088411214d0db6121922086c303748c74345a6e60c02192c1c31e950bb60ff8d5285470e648e68f46853f158c339832682cb03640b2429d817a01d214cc0d5075d0a46238846f00390a3e9768a52851b15d413f842f20f109969858217041e3082130c25504b60a942c642498c9214c2123cc330a810896128827e84370d1c18242158a8216bc176420d89ce2382100c01b021107ee2168e34801f003c65b8ca304c232ba0fbc1f719aa04cc5f641f7824e04b45eb41f3896e) (ReplayFast.packedGroup 6 0x415220ac3d50747160c2b94381993a42442d683d500fa3d7c26842f996120e04592401d802e0a443e7801c8493005c1c6874302c200720fbc5b3036b005c31d41b1895a1caa0bbc0170039058e1878a28821f0c3c50c409da546061a04dc38308fd026619781668123005c8d2403b9faa173201cc9a70636251a01bc3a3178d00b61db8e0880332fc409a8d1c802f00b400c84c9055e005c38f90a10da5005e00c809d002a02440168017007200dc04c831b062a00ec1a983010eba42ac08381f6807700dc08c909908fa00ea04cc019002e0244016809906a64264083831b0ec102660168039060218da048c019099200dc25c809106b20462048c4c90972006404e801500721c7c8508e1d1ac22dec1aa8e74805b005c048802d020e1bea016c02d09921cb401b84b719ad0246016809a8077298401d80371a32043c1da83bb181900b600c84c9055e00e40168bc306022bd419d84ed17ce1052016c6fb0f2a005c00c84c9013a041c00a865a802f0064264809d002e1cb404c8795005a005434f401789921c1400b80910f060064264809d0132005431b83150e9902661ac8018802f005c2648109013213240bb871b02c634920bbc0170992042418d84c9003200e43b890990c7a1d72048c091013505ce18d81ca82c700e4180833b099230fa04cc76f09921cb400c803921320d4c1808490812300640d884c901223d04177822f01321cb43dd877f2132045c1a98a511a85026600c81b101220bbc11782eb01320be40e68d0b1e8213240b9835302c6294438e877b0efa3b543984173803206c415f84c9055e426472087190e4e1ca428d824902e605dc66f4163806e23846258ced02661c72048c1b1007206d44af8301035e0cec0e680910fa61f243eb40918132005c0da803903620c041a38163211616d400c81af045e07341a9833b12be024400c81b1057e01cc26480370b9a30fc37886bb09f21c5c5ee8d1d02e2326a38bc0370e2b04b40958c14836b13240da87058e0a1c520dac1b5062a1ccc382c4e3005906d626480170e0a042a0d8c4c903621d5438b81b50e5d18f61a98300836b06c42648717003200e401b873f0f060c0425b81b48993132400c803706b20512307c1e11f4513262648bd50c1e12b439a460f899206c425781050c1d132631e801909920d5469644c9899244bc3b1473f83621cfa31ec63d01351cfe3a387548e630c5488787748033422400c472f862a1d2227cc73f1aee1d020f9c35106b5043e01d8037219a2e8c5e28d4e8033043c0d8803b007200dc0f9874b0e5e18f4230873109f212ac2768747047608d400c90990ee21dca00cc099012200640e284851e4214ec1c68071268244ca3a3c74706361c5a398cf410e621d2418a87168e633d0439886370e3d1cc617781df039a3d0401b848506f21cc40fb831521551cc638e88c10e4d1cbe0f9810f0362183c25b809b147e0baa307c731005a026c30784e30e5d183e17781df0c1d1d2e0f9810f036200e401b87950eaa08d432d863d0c1e077c04d465b805a00dc396844903ed07ce016810f036202640488039006e07cc3ca8755046a073432d87050c7a1cb45e18107038a1a7a32dc0e50cb61c1604d8105096e29da32dc03906020d1c3c2833b15ea1e0c276876f0932196c76685d50b7e1f5a0f9c10f007600e40f9863d08c21c143a584f9095613b43b88773063633423b9c039192a1c723b8c315061e1c6a3a5c63d0132024408381c50f061d2c3a6c71d215634623a5c02d0c7a0c5427187148e0b18f438f87770c6f0c543b841f3821e18dc04d8099012200dc0838105038a07cc38f4637805a043c04e8099012200dc04d8107020a071425b81190f4a142c8508eb4821f06c401d8039006e043c01684af0ee6065c87d900b046a1d32087c6fb0e0a06c401c8037005a043c31b874b0f1208ec11a81df0f060734805878f0ee216f42708fab0f0e1e4c78f84d90f1518de37d8705021e00ec01b8781032e43ec80582e90b6218da3c0c6fb0e0a043c25c8bd50e69043e01680e50362005c087810d037e0d6c3c0874d89be1d323c0c039006e08d40e685b70b9a1bc432e84df0ec644bc24c83470f011dce26f87888e0b1c1401b813f037e1cd639a802c8e0b06c401d8039006e12e466b87170e3e08ec11a900b032d1bee3d584c989be00b20d8c02d03621e5404e80910072115422484c906aa0c043bf86fb042e0bcc53946fb807234a417a8dfe899329a401c80371bee085c61d41b1863a1bec0d8802d0626137c3828772836306c437d8039006e13242578313028a2fbc3ba821f042e34b41a98df889931bec016831309921dde01d80391a5a1774687872186761d3a0d8c6fb189e1c8425c81b11bb2172484d46fb8eee314439081b106321bec605871a98a318f404d8313020a3d043ba463d895a18f486c4777989e00b4244809b06261cc40828f410eed313e01685bb007206c42e6830124521bba61fc72d22fa1ca260dc107147e306a5f7c037007230b45f7928304260bdc61e877506a634b2605c0390bba413a0d8c313036106d61a9811883631dfc18e871c80ff06d403f81b097cf16043eb4a69807200dc10f8a6897af0edc6db4bd5806e2e160df8b84978b0eec5f44bc3a4921dba5e0c1070909121e0838486973f154c6fd463d820a18f25c2c101027d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44e256811281db149c0764b0d89ae137c5b44b0189be13845994af79e5245224a4c9490636200a57ac46109552b8e9058b9895a343c42168a84959f13945b74a5594ca0c644cf499393260c6452a4a918372055c7ff4a8f88d2476a543c2550ae52a1623190ee94f311a42808d0e94c3445418d86d69003137c272897a87df024c1f7403994c20c7401c880094c34b944114a5188c616ca51fcb65215d28662d884aa92e71c9c240847f070618c24a3c50b034e134a473c4d909be2b8a472c103008918fe273863e82d303640b4421b85ae086a46fc0ff02ed2316162835a8333056c0cc486d90da0c6c52a48c181fa05da431c0fd002d20f627084df16611c8e07284988dff1cd43a246519202139c48c427f8dfe194413f810f107a1c8c0df8103030e06040ac813f008a4aca41ec6ff0e120c3c39dca2509be28aa384ca8b09be2a1237fc6ff0c6a016c38484e314a22302384ca3f11891bfe0878f3b1e72041c37f84df10920c5454546ff90860c54542466f81b2042a31ac71f0cde237a13fc83d0b6e043c31a883d0b6e043c13f810f107a239c3e746358dfe18d431e873a8dff16dc95f8f05039a3eac548831312e518d631a8a9084ff173413f89470dfe239213fc25110c63f7c13f88e5055e0734384494784a20b4c95f8f3919664c244fb872d02ca14a41ee808291cf16dc43188e50dfe1732472caf5151d218e95f8f3b13ed1bfe37b85e90de21aec2c08d770dfe166a41eca8d021e0c3c18a8a2d10960b4c02d8d4d11c91ede39384808cdf1c7c47345fd87ba15ba106c5fd09de13d4586416380e2060a087c10f02c623ac2718b2082c7058c0878ad315260cfc1068a33061a21440818f35037e2c440c08b211fc2052438386711fb108360b1810f15a62c94549833f020e016c4288311244e0bbc175897506f2073416a86e30a6e011435c92690cde1eda087c10f041a1c8e460830f087f22cc2718a2a821f058c106810f087e0cfc187831510323cd45138723145510fe50c8f3515162a1c2788f510b022a3a106c43f041a23023c7c24307250836106843f82c610fc2de85cd0de219c419f917d1c263f64276814921e21e22106c163107a041c1068a8b14c21384231811515061e3c548420d82c6016c083820c907b251c546443f94f2058c02d843e8c6f0afc2c39190887f0c5441e420d8dc627da0b1ca89041a058c31b8a8482c72b3c106886315a2058c19f85b7188a139470986f109da19c47ec9121029208fc2678459087e14741878a230832072a0b1c20d15a213640b14ad189be2a2a431c20d10c52b3e106810e959b15f4508420d841a2a2658488d789be2c82106c20d11ad239e2718b0291af235c4738a850bae2c1a473ca890bae139c47348e5960a139c4724a8989ce231246bcacd09ce235a106ca89041a311437886ef0ce23b345678a85067e3f6479e814909da133c2d883151a892b3e62286f10ce2137c545833f1fb244848a98149047e1c0c20c8b1e95132b3426f8ad08c7b15f431e46d3a5fa076c15f823d22b23e2a106c20d0da62c2426c8b188da72a2418a8c450de219c43698acd10863f640df810125151b4e62286f10ce22b3c7ec814909b2211c0df86d2959f1364567420d841a2bdc46f4a89950a13645444af789ce13745804af5861e28ba53bc10324a929ce18a89b8855b07fc1564a69896e1caa530ca8b09ae2a22528c315109128fe18a87e494530b1415e80a480b7041402d877e9433281418d882c93ef27dc18a83130ff127de416831d12a1259e1888a928d671ae435991ee928f0c4c4b783151096041402d48e3a2360422470c5b30a3214ba46ec4372355230646284e315151f5e07181768fa7231426e8a888f9f1f3c27484e315ed1f3e47184e111b91eee096812717b51eb60aa87708f5706d42bb47a5874204b401bc0371b5e0fa41fb8bc8813b02740c2479598d604b46b547858f0a212a3c9c3cb002917662ec8bd28f1f1d0c3c6c3d502b606d4518478ba3fa30a23c4cb1d09ae2c522ffc2390bfe08da3c3c1a524c51e1618d8a2c802f005c9224783802e44623c0c01722991d7e00b875e8e8b005c3a246cb802e1b2a3bfc0170f591a1600b86848c63005c31840e9802e03a22f9c0170be5141e00b850687db005c1f64247802e091a148c017052107ee00b81fa86c3005c1b0477d802e3e92022c01700891dee00b8d128eef005c6194775802e38fa327c0170c9d1dce00b90a28ee3005c963476f802e3f4a250c01709411d9e00b8c988ec7005c94e4761802e4a3230bc0170c2d1d7600b91be8eab005c830474d802e49e23a5c0171c591d2600b91c288a3005c2284747802e356a3a0c01722851cfe00b919a8e6b005c8c94733802e494a398c01721d91cbe00b8dd28beb005c2fa4067802e019a396c0171dd91ca600b8ed6814b005c0524727802e3b2a34fcafd05f21a7c590471f89ce137c471471d83aa15aa38dc02b09a11c6600b80711b022f4c8f1876703091c5e4b38a248e0b49b451546fb8a323a22369c10103011a7e2238e8a8ca3194432dc31b061e20b2328c9f71409043e0878a78841b1364106463b8c763e6213fc07104fd18f62f4878d0b3518ee32886c08c6f0c3c51242498706092227cc2512412020a264c0171739020600b808088bb117458b4415882a0cbc3a14491886a) (ReplayFast.packedGroup 6 0x75c8048e491a62389a6e7c3531fc639f49878e268a9b02242a882638ece23b4103c3850f21022609082df1b9e077c0f084af1bae05140e1807318d602241318e7d06b2397c10f80a9040e17bc713866b05e60c7a131ccc906a63c647ac8e5f1c92385c2a69003015102260f081c300e633240908f4101ee376404483010b163b3c6bc408986a63c6472f8e4904c602226ecccf7089d375e6e78dd383be15626e7c12105be15446e281c3095e195c10581db00e602a42f7866b063e0bc46b582f705ea389c1168e7c8caf12bc635835903ca397c058821f02420b7c12f8089040e389c14382b70cae19a418f866d85ee35aa044c0b1043e0b7c178831f0cd219b46b586571f5a022415b45f9a1f617e26e2c4af028936fe6b58e2705ee2b6a6dec67700a63bc404b80c706b640bc6bc4207840e0aa410380a322f635e2054cc6b01523322654c4250029329678282ef1e16317e02981f3812a024c06281f290cf219c26f887e94a7294c62f4c27842e38441dc8e2094a7085c5298e290abe3862612cc2b184a0ed4613402d805a0eec1dc8e04805b00b4706402199520eec65240058042007c0024d5f85ee357a6a7c3bb076e353a62fcc5f186e157c6384bcb81562f2a6dac3b91d7936be7548e970abe38da265c57d0995368623e8cd78706335a6cdc44f1b2b1c9c23f84811af70e0c46f4d799d86397c2cb8eb69abb090c4f14d5b81463f0264fc1a9010a028c1a8405b80b6327a6a9cf0d22f5354665882ee9a8f1ddc39a903098fb0e245674b4398fa2d0c26b8b4a921f138426d84e9121d23c65a48ca31675225e35d86cd2036460c508468389ba136c47844eb92f613a444b43c389d61a0c1e1491b923613745cd4d13912e13744cb4cbf85ae188c39a49bf8b76344a1f4c3e907ee32fa4ddc9bb09be26fa467c8cf09ba2ad26a2d0d319b603e43bb4d2f9532466259acb3509ca137c5a64d1981ca3462696c389002d34a61c28c529a4f078469341bd837a4c5a693c2e90b5e0b54692cb170a852dbe5b78b6709b22e6248ccb9909ba246268dc9af09be26ca50eca1d09be287a68cc3791a45344e28f82a299ef495c0bb4cd78e7e0baa484c90909ba2e0266ac4e309ce217a497c38523c1045e08b892e99a315642a24ccfa44e0e1c3a4477fa1a61dfc66d4cc79eb234c44a74cb797a61d548994cb583ca19e25eac1dd0b0d2e9e2718ac08bb317643e549bd937613644de4b838afa1f6c8a984c1174e166259acb3509c22dca5a4c449019128662248b4887d73f9c1f580c885370a6c10448ef8a864b3c3bfc5271181161e13d82811c9a161a250ccdb17aa434a23dcb8311dd11e605184a0834b16ac50c40dd88f6037202dc77f00b502660d2809887c3006c1f0443388ca3eba1f6c47907d90a36146857081c310cc070450788d2141a289c0d70a2508461dc8210995f4a9498a4cad81623a82651c5c522ad326625c84a6992f077c6588d0a84f34afc13c4c9580de4b5213cc2bf03b609ec89a81db046a194c7c58279012a0972649c2b9046d2b762148452954f16cc7da847b0715244626b84e3122122b64fc84e3115927d655384df1579277e4fa84df13bd1ede08387b69147228c27189be95b739246af8e2691cf276c56d91e70486239a56dcc9304862b6c26b8adc8fa347cc26f87d096df2d9c5b74c93a47a2dca648c2bf0479323e95f8330952320cc18d8a0e92172e24271890a8fd721e427187ea8f831f049704987837e04fa3e0c4df0f8125de0498a90900320044c384e112ed323653384df149531ee13b8d8697870c3c63d49039206137c273891a92072dc427189029707135c47848d1957a138c4684ae397062b8a4bfc15f12fe13442d88cac92ff057c2694933841208ea44ec89d126601844bf4acf8b5a2f0c3bb41ef83de13bc8b0483d907a2b3c5a44c8b92020c3c45a432d865a069469d82ea99130c3c51aca35190f291c2728a38952b2a5454d84e515492aae56084df15552a5627084df15293216399901c990716c42534c538e7e0ba2480c90109c613a454d48c998a62a9427188c89903138c270889098af40e4417434b8696253a480c8c709c2233a328c9010ca22dba449cc571126261a63fc1590ec20d5c0c04af9963a138457c4c7d89b613845cd4c7b863620da63cc7cb255902f605e827c98ef041c65a8c0b090131d61c388de98db12b4230809b0c62033a3f9cc6d061e0c543f94c738e7e237c1754c6d926e0c6c3fa4c6988c213342698a510a02333a3bfc1df0efd316e2db85d292a30c3c4a84c5789ce137c44b4c55813e0d2c5ec4c5389ce473a4cdc9a309ae266a628c6530479313e18c8a2c987f0e1c3a04c3b83fe209a4edd26113b613644f642c18582013411e4bc79dfe2f1a45bc0db021518fe31f88b709c6291a619c46d16c930361a2813e9817119c0bb456584864b64823856497df03d40cc4be7a13a13325eec29109992f6e038917096032c045a584e516e1037606e810c97ab149c46f4bc98b5e122a5e3c203053609ea4c5c9a109be262a37fc3850dfd2f163fc87a512c92f0e07e8484973b14948a4414d823244546638c691ad205346ca4b7b998e36540b88dc496d30d3c1804b658b924aea599c07504f92cc62d785a7091511460bb852708a12c7e2a28b17870a05da58acf57060922ee95886311175)) (q (ReplayFast.packedGroup 6 0x3d0407f92351c5624aa423c1db1921019602b808900ca0bbc63a85508ff7140c25a91151d69019603284528c1f0ee465e44b58892111442b445380ae12d417485af1e0a3fac13c84530eaa183c5184555875638c465344b580ae114c2aa80570ab2114c13c87fb032e12d439582eb089e17ec1d390fa8ffb212426b88468ff7015c23e80ff03c235ec3aa844f071a31ac0da83652176020c54285fa88a7156402b819708a51f761eb80a48f4b101455087a5107500860a5812d05ee1fbc42d881500c200820a5c3a111f22b644eb8b470486052c684468593ee25d44fb868510a119be5d18d4f0cdd1eae096831e8e6f22243d28b568d0b27dc4b343e994a62a7c1898311111109e602b827905de06bc7828c7307d211f41b28c750706043c227855121f50fa613c82e90b620fa402b466fa1962fa21a9c35314a62f121a9cafb0f4a213a13cc05706a609e40ef8d9b0aa2114c6358607142a42ea13cc05704f202242aac1e5070e31ca13cc05700b609e42aa860f835e3c1463981970ab2183c229810f142a0e0c22790fa8caf195c3d2889109ba25e232bc7ff09ae1ff2327c54d06b5182e3ca8dbe8aab078402b805b04f215541a98453142a181c87d84b5089d181e2c58547964e3b0a25ac38318e5114e68b8df70bf50fa623f835380ae065e02d84b68113015c02d84b70c9d01ce31984492521015e0448073032e06bc1748f0505de16ac2d78f0b116e1a3c0f9813b00ae28c41d5836707a60f6408f8453021e0a662a8876c80af015c0cb82ef00e60ba42d780890b5622dc0d78f051e160afc8c8835b21ea104c6ad84f6832f01cc02b8089044608c40ef81db1f9e065c7c58353012a025c06384b508160a641d585931c4e332475b8e8f1d4634fc761429980e6015c0cb8f8b018e076c7e7808903be0d4c2058231096a025c04a82230532164c7138eb71d1e3a8c76183e90a8d065e039805703b63f3c04481970c6917ee10685031d7d12c6203841387a61d9a0cbcef1095e08c40ef8197089e0e4475b8e8f076a3a8c7188d78832f08c40ef84af009a065c9838eb71d1e10141da83ab1d45065e22a84290b1a1d9a039c0731aa2015c0ef81db011201cc1a981970c690fde17b860a86a70e441c783670b1a006c2948575054a0d4a0cbc08905320fdc209819685330eac71882990add104e03984b487ef015c0ef906700e612c42a8907686a709540858f38865b23ac2748afc84c709fc42841759aca352c1fb8c9a80e7015c03981af011205d411e82350c7215420bac05700e606bc15e81750323082411c41758112015c03982e905aa3c1415f924b0aa2047c3aa860681571d542ba407380ae02240558175047612bc0398767003624cc72682a90fe105d6055805703be022411084af1b8a0d4c0398d2b0ece04dc0ba827f152505d687d8a151bed05c61d585748287114c214877d0f5504de227804f0b1902ae02b806583be154202bc06500aa01940a18137024218bc33b8ef10446014c06383ef095e00ce75f927f1992397c75b8e271b8e06442098057050e00cc055414380ca156c0a18137835e0bbc7828136828701943178e6b0a76098a032c14300ca35420a1c065035e0b7c1778f050ab234c2032c14302ea019479c810b01b20d5c883406582ea15640a182d301123ce407b8139036a0cb4032868502e2094c10192350b950cb62ac865702eb37140a184b5192e331c79c810b023203640ba9106843f00342b8417586aa30b40ba417180ca1494303873707564c1421783d507f63bec87d820d1d7d050e2ac8143095e31ac3ca87dd043e085c72f8ecf1c4d050e2ac84af0112050c07b81710c1e01943aa86071296329a0b8c1710ab2195a0b8c559011212bc6e2811902e2183c29280650bf60d6c1968f250c0e1cdc1d587a9260a10bc03e83fb010a2dea2fdc559011201942928e2b0c0e4c1403e88fc82e312bc6e281190ab231ac6e381711cbe087c0bac7ff09be1fea0b8cd6b031a3f94664801f03ca097c2fd817102ea365c3378cfe92571fc4254800d0a523c023f8c1b50ae11f763ee84e70ff5045e49581170fe1307e60f8de50772378a416c7f910a20c4c4164b7ba22a43ec5bd87e4815702ac7bc4d3f87ee151e2a386de985b30b41098217187930b6616821f1bf134ae69582f705e634fa695cd2b1c01309671883768e2b0afc8d94137826e317a00cc715003101ce0ed812104160b7c178831f0cd617bc054832500e500b60168c249347268c26f898c9bfb19b41ad4dfb8532285429e40898112241254fc8390f4a2a7a6fbce8f18d641dc1dd90671d6d37d61c5844f1be70d9487d4ddb8abe3b0a64bcf410cde46f2044c089192e12d42c5857d1d85325e0448551192e15626e7c7e509c621222a6c0950a9919b66ad93811eb611522a6c09f0389098e20588ec81130224131854d035e3c14177813703e6014c3368dbd86b62b6e11682368cdb153417781af1e0a04dc0f98053041604ec09082df044e0afc9288dbe8a9b048416f8ef1044612bc7138e5f042636f40ed854d06b639f478582f31e72096c56d454d9c4e3c643368ada84c71544131804701123bc4118867706b60cec8a94089811206bc2a68dcf047a375e11c82bd0411373e16f8089035e3c14177854d1a63371409081390092365c6b58c6b1bd2064c10e8dcf1cbe) (q (ReplayFast.packedGroup 6 0x12e4229402982d2113c02b805b1fc6156404282ef1e720bac7f28e2b0b5616bc16a81f100521f640f283a718d20aec2ba873f0752163c1f486568053021479c82ef0ab20bac16a81f1021e16bc0b48e2b1fca016c7f1805708c2113c0cb81e50eaa0aec33d83a506b2003405f8a53184e00a4632816f20822f3a05fc1470506319409a8dc2810b03fc04287770ab24abc0bb40858ab205a47f1844f00ae02fc2d582d305ce043c46f82650a820d940a38e2118ca3a340a182f7010902fe0b480bf01fe156402d8fe3089e015c17483a10fb20794138907b01aa0d941d48371093a12a427b832d06a50e862ac816900b63f8c227819703ca0da4138835521f6253c087416982d223b2123c97512e225944b684471b19084677a84a682d3016c0b482471a160842123c16900b6091c1738235045a193c104424780b63d34108c551112105a6227816905de3ce4108825f03c2156c08782051c2e051c72d8e2118ca33ec14380b11e063fb2108c2eb05aa0844177416987420b9c16985ab01fe113c02b88df0ab2081413285410fb20d94542824702d2043c0a38e5b1c4231946c882870162377c10e45418ab203fc23084a708fa091c0cb43a1889e015c17483a103c2156c46f82051c2e02a40a38eb708fa4a640cb43a185d203fc108c55903ca07c69588176834b12e43af40d3806e069417540379dea128a002c1f1074200dc00280d2803f007c10844879be60e3a1f8c3f109720cb2229c55b01e505c60b88b2a87e311845e043b79d5e376c724436988fa4b12163c0a3012e0b1a14dcdc3077236ea141c8030fee201c2eb87f484f343ec831832c80cb09e403283b7077639b213cce6918820ee4733421d82862fc208bc80722fa200a079c44f0722045a069c0d301e648ca0f8c3f119e233ba0ebcc0f14b61c3438041978aae113c3de827f01522a4c13381f1165105c62e184ca824b051c6328e771cb633ec6b281251c41051e224844512f5045e1968846815309fc4ba40578152015c08b8171020203ec76e81470ca6102c0bfc755080d05c6054805702e2061c0a0865282e306fc81d4147822e02a402b810101f6041c78580551dba194c7c580950126025c162835b03060fbc094823103be121c0a3834702d60ec400e876d0c0d051e02b80a91f160254049812903b636740ef8231022e0d442298c8f0eda06d40b84129835e3c141a840a98152045e0cb84ae8153015c0bf81d701520e143a440a98252015c0a38f410f2a31ac17882df022e35ac10587ab0cca19ac7c985ef1ec602a40be8d96828f09e40bf805703ae08541c7836706ca0da40a3812904c6087487d427982521e5208bc17f022e015c0eb8215071e0d9c1b48147025207948998795043b4e0430a8ebf099a445210ac10719ad045e02b81d702520bbc07d8b1f02fe015c60d812905de03ec3aa82e90b6206bc0a38f0503ae0e3c087836521f610049c08615099a05ac0c18359047a1f2c08b41d7825205fc02b8147090e31dc78e875519ca113c6fa81d7042a046413c42159e82015c0bc84d30bf5075e02b817f090e31dc0948215028e37d40ef89f703ad08560bf8057090e31dc0a38129035e37d40eb89f70bfe0a6c11e41d7889e1502094c17f0252154429d8d288253015c0a3817f089e121c63b853b07160bbc1b2821d0416075c381816d183e12d46308d61004604a46e0861906b23304558821483af082c0bf805718ee0e2c1b281af05de113c0b682df023218641ac9171046a082472682831942075c53985da83af307c10a81d71f3a183c5e6421d82fe015c2438c7707160d940a3853b035e113c3db882d183e12d4630821d10011ede02b817f090e14ec1778c7707160da478e8755023205e426987cc890f1edc1c84215987a39641dc8e5083af31840eb8e4282ff05fc243821512be2cc429e421582fe121c02b81470e92085400d925703be376419689f70a83176c42842158a82085429380908bb72c4454982670bb5121e0bf8dd30f2105fe2a88057090e2574196816d08a63d044b3840b02fa05fc6358e8f1b2e371c01281350f8d259e02b84870aa22574196870288a7043c13f845317a60cc478f85fa92bb015c3928057090e15444ae90770f2a210c26f884892bb113c1d58425081223e60368454828f04040a3484784fe114a34fcaad09be2b0a229c44f0d3d0cb67478eb7077631aa133cafd088e2c820b2c2d31e3631540b241179992397c6f48c6b1ad6099c989811684f33adc110c841088e21220a1cd650776352a042c95d06fa254a032cc43076a311a02bc05700b601947c5809300aa0b140618727096e120407f8d9508fe025c1ad8085018e0254639906b070e30a40a183511e0a08c41968ebf1d6e1114039414380ae016c03280551f160b140618727096e11fc1c3809706b602140638653035e154411180330113371c0958d6a80cb114c13c805700ca211c04482211fd606bc1748f0505de2ff411e83a70e7e043c925847d057a0b141c1814321f50886229806500ae02244278221047609e402d8c7311f22242196c27f065924ae12a857491f314a400d82d10e620bfc1ad8f0d09ed213e1b38c728443022402b822118e6006c42782d30b961cc2427c05704f231cc2948e2b0ae9050e57881428443114c15e822104f2213c02b4891847624cc116864e909f) (ReplayFast.packedGroup 6 0x342c2ac4079800a00a43a4852700ae333c08084b90ab208bc7a685ab190600de1d38542805300a400280791a9a0bac08380370972034c0bc925e81a700142a88d4d06b60d2408c8209126604ba01bc00500f20bac0838d4d0052015c2a884b9021e034c6fe917b1d92109401b40d3890e0cb203cc005170a0b4c2d585b1000a015c03c85510972326408780f3074e034c1f8407985a616bc2d582c90052001402b8107244e19e465a884f021e0de410a83a724d20734227814915ea13b42a8823b00f208b42c5835b01be06ac2b485b7188a1ce437886f90ce21ad4070809d8892145a03cd12512560aa42bb4029805201e404e81e5000a353488281cd05be082c3a482bd045e12e40778e2704fe2c9459483f9152503be88284b901e6182c26a83d3026e1634201904b21f5027601480790139038655e8fd715cd027617382d3000a015c4c3800a80f3001402b8107244e49bc65a82eb042a0e341b382bd058a0b5463d8617013900a600282e900ae19e48918f0500150086473826b13b5007e2be9196801716ac2d8810f0972326465483a70aa20cb2002c00b000a30e4010400580ae002c62c800b00ae0b44002895f003e00a42e4861d0e8a46d4021402980ae1724168895f0c3a010c3ec84130349007e005895f00ae0b447a08005206203fc0da91b50a560e0c021400b8016007c00280d300f200a2069c7d9084a3b94926407980f21f64201836520020eb40f080970d0101e63ec805705d20e9c658876707524934201400b803e002c00280299e720bac069873e8017007c014814b040a1564002800b19ee078407b84b90d0a43ec6a980a9023204ba005c14b05ce007c0148559000a04cc03c800b0e5902a616380148017015c2d38205039a15640f2825f01c2385c00580a903ae02ac62286f10dee1bbc35d89a30bd23b347cc87510ea62e0a055c98f09be2692054c6230cda3bac01b835a8017156410280e11c2e02a40f2825f00ae169c2d482e7026603dc3de90fb0eaa3bd424d8655214a002c077869d080e133402e861f0156162c06f86e913360a6c2af857f1ede38ba070c1e500ae169c173855902660aec138821f01c2005482488fc81c3079413882c305763f942d380f702fe015c94487bd23c20f2c80a834b021d01e600f814b05ce00a42ac813301ee001402b81770c3a11ac83781e50956038403c414b803e00a42ac800500ae3c1417782e90b6216ac16a8205042233dc255873f0c46052c1ad81a91ab614220a5c623021e156413281231afa163406f857d1335037e7548db518e100a600f800500ae037c7a6855102661d9c0a5823b126615ec11680a30c4600a20a5c05701be0ba41758f4d0aa204cc3b392c1057a0b147f280d3029604dc258414b97b20594824874682670bac08584b900363a8c6358795071e42f413140df85a6015c2d585b119321d9c069c62311f900a62f5835b0a12034a00fc00500ae007c01485590fb2037c09982eb074e433a099c0570fb203fc67b907b070607941d48403081201bc22a40df80b6015c78282e9074e1cfc1d484031aa600546fe4029803e001402b805b1b2a368424e90d101fe00a40bb82e701a900a602d84a10aa2375c448401f80b6001400f8029040a1a142ac805708c2037c6a981331b423b9c08c8123025d04ce6a98559003204bc7f28d35002904be70b835b0676045a070cef300de102206fd0fb1b421ef203cc7310b6605dc1ba84028053156402b8f0505d212847f5810f0b56320c0bb8da10c461ef47758af4803f001402d80571b2a368486880ff003e077c0ed81770aa2224415e82c51fca00a49c08ef30efa2bd42d39288805310143de83d307a20594087401f9b2a368402b846100b63c1417484a10b5e1cfc087855106ee22443c987bc800b001400f82d100ae172406a8f4120f647b407f846d01be129200fc005003e008662c8056803f007c02d88ec803f00144af855100ae069422780051e8204cc61c807b05a2015c81880ff00423c342a685930416015c2448177036a0d745938ccd1d523af400f8c70804300147a0844f026600646e74005889e015c0b48029057a0b1409780050042077c117807901e6037e25c849706e21d9a03cc05705a60b9c39f810f075209e405284b9037604fa010c2e903220e9c3c88550800b04bc3ec816900520afc16282bd00ae31cc1d48371014a001462a84a90add00160b48029057a0b140978057004231cc1d480a503120dc41b281df045e016c23987d9057e01e410582af089e122416f810f065a125c24e82e718d208743dd816f000a216a010c05b025e1f640b48029057e0b1403c82bd04160abc2278f0505de0ba40c88a85074e154411480e101be095408f87cf02de1e9439b85690296008417b8c3082df311437b85e90b3a112431984dd04d104be476816900520af4227805b02de06440e6910503be04bc175813304fe099c5948a93164a0fe471041338f7a0da487d412f805205a415e816f032231cc00d81df220a015c230805b057e082c22782d305ce095408787bd0eaa0e941aa8359032e33d414d8133025e12d46c84197986e30bc600843d189505be02b8461058a0af4117855105de0ba463a85ab0b5e047c39f928907c60f5c052850115e9050e2ac844f028e33147228ead02863af2014c02911d9050e2af889c810b)))) (q (q (ReplayFast.packedGroup 6 0xd861898a0686bb111493b8a2a86a7281c50d85d714790d2e287859886670014645432d9e4a492c1ad430987aa3a2404184f7086a028438d428d84a20a3217cc3d51d1213dc04a84290d01066e0cd85f685df24c426f892c85d70f3c05242e9895e156472f42e78d663e62031cc6b00c6332216ac98509be265a169c90106260b1a168c88b09c624c2164c99f09c62262163cc8109d50b0e2d6856e80c327ac0308b3e8553135c44a428392222462133c8af09c627ea132c29107a2134c2668fbf02fa098e30a840684c30e6442842579246138c5d84247888a2862099c3990265042e08582f8846307fc063422d8af2166a110c4b50441087619d8f54829b140c0a6412b836a04ac0bb4217836a17f40bb42158aa217fa108c5191461032663180c8840f146c2a54205886a13da0f9c3d1008507c621b889683cb137c57341df973613645b841db9022138c3ef41d7847e052420c41c78fb230a48f6849f1b4906ee60881a59b5a0eec5eb41978fde138c43f4191813e095c984417fa0920f5427b417580a2166a0b8c4ed0af2236a0b7c7d9209615ba0b4c57d111105968d3840881ab0354780911c8297057423783dd09a5050e7398e7907723132099c51b0a9235c429840d38266137c2be80d2826f2dfc6ae8ae0826715f48b5412f8a5204ae1308084812b025452b4129a56604f40c34117989639dc1dc8e708217042c08b8b78824b43d40e3411786f60dfc5a9410b86fa0dfc59b41079d8e099a080c4df0fcd03fe5da84f1172d03ee73a8c49077239ba07bc4e3168103ce1bf8db081df0eb418487d901462a1a05fc01b017d038691f833281bf188c0bb40d38b022eca063c255043d02fe1ee8bd0812716fc2f0408587a615d203cd043099d015e1ed8520806f2a3c3ee861680670d640c14029970e3b12005c8e90fb647da002c00500ae002c0d782d10b92088c183400b800a002c01480550c5e06fc08081868053001402b82df04161d2400d8029037e3cec026810122464bf47778ef104460d6c0c3833b1e4a4acc0c08d5b246e1c0434583d108be13b40908e130ad2392c7148d5f1add00a63a4801b000a194c81d8f8b012a024c162835b02520d440c181db066205742f281b5043d002e002800b00520154317805b00663bc4111867700a607841ad8095012e07cc3b38f390036149c09d85590e0233dc3cd8ca704ae156403c8037048d01e62ac8143006f389c1098e5e806732940024029800a015c7a681df1a161ca42d585af0d1e00a409d8037094d00a645b83870a85002e0028057001600a402a862f0ab6048403c81cd1de2088c33b805304fa0d6c06381f30c8e0cec3b382d31e7204ec04280330036025c049855b09464154835876c80f318bc7f48280805300140ed82bf0dc63c2c1ad855115b5002e00581e5000a002c778805700523ce417585b10b560b5439f807900b602fc06983a71f9e3b643ec840511d9034e6ad84ab0352142431188ec817f0d6c2f58ef9094e3d3c3ec8bd080f30014778903b1f163d741ad402980ae001400582310416088c77881cd1f9e3c2c173836106b60cec014808500f2048402d804d027603dc3b380bf1db200ce24f8032817f015c2518ef30eda0e443aa868080f30cec7858fcf1dba3e2c04b870100f212741d6801b06ca11fc0854079810a01e405f84071af64c3205fc08509124b141b4884f094613b406f8e131d8d01e62058078810b09fc59487c9164901e603c84b5010a04ac6dd83b51b6502166a583b51aa901e66b28e211b86331417b812b18ad00a6002800b00ae0d84173802902761d9c06a84a680530014005805706c20b9c2d98ef11e160d6c19d82310416088c7e78edd1f16025404b843b005231cc1d68c988053122406a8fb520de14a42018257005209fc1338171152500a601486a71b5e0ed406f4029805223dc2718b4c805305d422280d31d79002e0028f0505de3c2c62f800505de3c2c2a88dbd0aa23c14105800505de0b7c062851524963e2c090813b1b7d0016002800b1e8203ec02b845100160b4402b85c9000a249430e8f430e92362c06a85290b1612e42a890770a8d002e00280570052002c66781e1211a1ca489182e918a60d942d58c98801700a412f800502da002c79d926f257e154425c8085198e31ac7138071042e33243ca8062801700145c2810f000a00a43a480790016156c05f800503720704087802900ae006c0708fdf196e1dcc22a858d01460972070c55b0912113c04283f1020e213c30082eb0b56081457a8e17024a051c2c180df9d7a3594069ce211d5a0fdc74e40bf800a0d6c6fe874900363d6465b8e17017d002e0148079000a0d64069800b010a01c43a5400b80ae01e42ad8fe30576043c00282df01a612e40058c6b1c4e0ba410b80ee81a7041c787867880f300142a886d2805300a400287490036333c03c8f3b05a63d340694079800a00a43a4801b00ae333c03c81b9037e12e41ac80d303be3d346858235040e16ac47f8c8302f218e421891ad20a9034e25c86850ab2376467b827880f300140148749003601e41ad8dfd01a6061c3c3818106a248dc04a892f00ed034e19d8ccf020212e408c822d185a2a5c08b4079800a00a43a4801b00f233dc0698101224631ec0c340d3803637640028ccf097209e434282bd03be064203cc02900f2) (ReplayFast.packedGroup 6 0xcec19f86b506b6287c0d5809c8a57132418780050c7d132624384c9188a1bdc31e84ea899311ec24382bf07aa23248dd8c2909da05c47a8833b0af20d6c74485731df20654726916c890f0014243830f0992072c2a08463022a43bc1e0852a899311ec2648541861e18fa243c0050a82232462286f1090e228a2a0c47b09922322295cc450de21b3456644878d9a1aec24381cb0f1e280a293d0ad08ea108228ac4e3234222c227cd14106e30dc445f44eb974e234a26ad1e9039505c67aa81711c2513268db84be898b26bc26c89b08493118c1248f1e897f0f541de8379096b08442974381896e04242404377a0da0dda041c3d5010613e42d68380895b233c27184ac8553344c27182a8896312c426b84dd115512c64f684e3115112b626b88cc88f714b400288b508f60c3c54d84e3118d11ee0d781cd04fe0fa62db890685a70c6440c41af88f60b4c0d783e8895328e418c897a85a711ec16944a78a361adc35e91811aed0d861b08319061e254a252c9a10632299a251c0050eb5128618d8858893f12f4938447b88f6002c479449d9696138c47a447b88f623b41058c450de21bac24b82bf0016464487a85510479125e21286bb092e138c21e84871149125e35d89d51682121e2108d19215911ee00288b488db48448ec436186c224f2229c04d058a08f2228d13d0fe60c7489f44478902169423f40bf88c602fa21ec90f08f510ee00d8c32885f3cd48ee424185f60902212c4d70d0507860f0875c810b14a4042409b88ca026a20cc4330fad0fb607e83ec882b00140f44381882a0e020c9c1930989090614982408827179404c42a38b760a8a202c8e30e550fe607e81b487ef094427c8337259a10bc3d643eb9dfe154c6b943e19dfe2e7a1e1d2ff20d90e8665181ca86fb1d545ee436387d6147c8a0854906c612fc1e140e385ae056407a8ed101c501ce08f8b9d00e50a7668b8d230c6212da0fbd0e30601076640281ca80e70e1c6a340119a1a040c0df8caf0301002e00881f700160afc14e400b80160e84008807303ee0cc40ec82c5057a0f8462286f10d9a24745a18ad50b12147c7cb837c87c30f84231807719760fdc25b8c3f23b90fde01b8d4687bf118c0c184d303f643c20ecc3df14ee361c3438331006607640b5801b09161d042e484b687bf1d8c1c38cd0874301cc00882af0fb62cd2005c07300220abc00540ed87be2002008c07303ee03b41fb83a104f60f2c14091350022156411a8653245e1f12008d1350a7e48bc00843a187ee07dc07683a107f2150c2d68527090a477407e8d4687f329dc1c383f925663e2c0e088c1030d0fe61c38735047a14e43a09031096d0fde03983f7000a311437b85e9116a23a42be8599063608821fbc07303ee03b475585b707ee173410586f70dde1b0c2f48ecd11d21f3c375857d11e22cf43128b4a87ef00141f4c8b506320b1a192c461095a17247a7424b942a43ea086c46119ba08045b240ed80e607dc47680ed04f631e4140855906061f141ad865302f608d48de913481db01cc0768c450de21bdc36686c30bd22cd43818b0107d623c2076c1f711da0e8419284b9021a03b42a1410d87424ab40fb807311da0cc419284b9000a3c74086853904b60fa412592b31f1607040c3424b8b9208d417e824a87d30d6c93481c103721d947c59021046a23fc0ff83e389fe0292192c5c91a1a1f140df8325025204fc11a80f505fa092c3bb8542825304ec0944325837e0bb42e48725064a03b40a092b30a862a9c1c58183006e07621d0c1f7053b156414e437b863624ea181c347245d0a76598853e818f44d4917830280e707dc29283a1023e0e1c39a9031018e01cc2c08b4280e716dc2e686f70bd23d441068599007601ca063c1f70a4a0e8408f83870e6a2ff41bd867d018e118c1c3873502ee03f40ad80e2818f294414e82bf0452031a14ec3e3232243d414e823505fe0d6a1f1c231018f0c041a680c6874319f40fb88ed0f9a047c78e8525074246443d48217040a00721d0c6ab07410f7e18c8a3487af3bfc18043ad94864304523437b868e13221a9c10d030d0cce0dc843883ef0014199835306f607f40fb836907c60c64270895286f72a540fbc353066600142de8313061e07dc0e583f1079607f44a2893d1272111c19f84ca83fb164415f81fd17a907de187831306a60ccc00281f70776164415f858703fb06fc0fe8f3683ef001408f833306a60f7c1878b6b06f63c742e582dd052207da1a9c333000a0d4c1f483f7075a0f5c0e543f7952a0fa61998353000a0fc42de85cd0de219c418781cb062a0cc41fb8a3709c2118c1f4881a87ef0c3c4d9808f143d0fc60028c88874b251426f893e86a70d4c0028333074a0f8c1d6c31b1a5e118c1f491eb09790e9654a835386660e9400283ad061e0d4c270835d86ba363453343a587420014199830f0b7a17343778b6b1d9a0e921f4c1031e6604a44c343e3940e138450743ad823e0f7c1d643d7940e474c50743cb91de0e1c3a0817708fa31fa1bec37d09c2135c4e943bb927a13844a243ad870e1d040bb847d02b249a21d3cad70d262ba21d0c525023e3c7406380a307410e960a58c8505220cec6ea876a87431d54388437d93da136c4ea437b951e456402b85070ee2093c13d437592aa28221b8c4e314cd0da6974919f1289)) (q (ReplayFast.packedGroup 6 0x99613281768a93288c2728a24837b040c0de45478a5a15422a0d0010805145e1c1858d07a63092204c08507060f4c13a840887eb001462286ef1d9a1bc435d83f5190e138425a8a3c87eb0c6c58090b3096a36341fa8856820318fc18d8cd502021fa226ac1f9149512d686081f8893f1aec6bb8b428923056c07a926888170e0c1e9840286eb01c494f8d8086a3056419c414b829604ba102c2050add0cbe431817685d705643f842a799a616b424841f1800a00320d5d1e307a61d220b0c79d003902060388587254100360f881ab001a07c422882bf093e058403887cb039a0202135c09b0e8102062db85cd1f561bc426a86bb0a6e0de426b8ffd010107c60068161037e07c40818f37262e16dc09f85cd00a61bc415f86bb06b6191c13d822d839a005c1bc853683e307c451a802103e300340b081bf242e0dd40cac07103060afc2bf8582801b00340ca81ab893e48c4270881b062a281a0cac161001a29dc0068a3500430c3c54a400d801a127c0d58161004206e40e084d70a2e0206040830f24e5008600685b70b9a1bdc2f481ab004205842968195018209ac19d835b0ec20abc116858c832b00840b0800d0b6e173437b85e9093e06ac296819506b60abc2ce844904fd0656228833b06aa3d542bc81950f0e03f409541959ab63d741a8872f054e15c40ca88268357003420541538afa34dc26581f10e0d00360108161020606fc21981810356054c17b8761036a15dc19783490019054e0d5802102c216dc08181bf0302173437886bb19760bac0a9804485d714b42d283790bce12d20d5c02102c2040c0df85b708660cc40d583790b4a348c90141ab8b9a1bc435d920f0a6e072c18789c08043058401081c103720bac0d585178a8e15020d5c161004206fc1ac81ab0a92140c5308d830a2d1526244857b03f3311437b85e90d861bc435d85b70a3635dc85991c522fa16042a58549041e3ee40fc4517988a1be435a84b314c239ec7a88e5d1ad2165c17a85171521155e051855e85d7058401081bf08150086175802106f2311437886bb0a5e14642ab85a9988a1bdc2f481711d120cec2bc8fdd06b5155e62286f10d7614dc2ab82e309d5155e2d484eba30a2cba17bc15901ea0602175c02106f216dc907808783960c3c555404f830e060c07a923680430584010804f08a216dc2e686f70bd2021c17b855706b613ac15782c502aa166c2bc82ea85ef0cec0b8826ba2fa15ea043c1610042013c2db85cd0dee17a422882f706b60abc04381870302017c2ce84371e3e16ac0a982af0b6e14b42e686f10dee17a42cd859d0af21fc411f827f04d6112425e457b9786176a043c2af0b6e03942e686f10dee17a42cd859d0b0210dc78f808685ef013c2288161004214b419d82f701ca1e1c1a882a7082a085217bc5b70b9a05c48be86f1010f16a42ed404f82c20084043804f030205642bb82ab1ed1013e0438161004203d42bb8579043a1d841ad83d3009e100a155c3cf0852100a043c161004215ec0c0878d0a5a0584010857b03020aac1ad82af02420dd409f8c4504163bc411982270dee09fc95b85e90912021c2d58189034e4e0434682f70b3611242e78b2f05c637b217bcd431bc2380c17b8f948b570af4514855f84aa0f3c20184290ae5021e6738cd919da021c67142ab8f0e191c6bf8351054e0aac2b881e90abe0dd22bdc1610042039407a81b50b560d6c15784c50af5176e52f84d714cd16ae010816101ea0cec7aa85791e4a1fc22bdc52d04fe311437886f70b5217a489c8b2e8043008420541578afa15ec622402182c2055c0c3805f06ea4adc010835b0676034c7aa4021988a1bc43268331055e0a64010415782ae102e62284d50afa15ea0abc0e502c20cc40ab85ab06b60cec6ad8f5d08aa102c0be8c451c261bc42768d410b52499a2d5c16106ea0abc2d58299951e412451441578a5a09fc0b08331095e055c1ad8d5b1eba115420183ab0531055e257852d02420584198837504160abc92885ab0bb6055c0a28233044e35ac7248e272022365a2edc1451afe28a47788233044e34ac93d8dc71d7e37a428890e686eb0da426f83748b571f6c91d45a9861e10844de45a583024a94242439b816e0e6a2c3c1c103720afc7ef824f014a0f3c8f191330ede16341c743f787ee1b9a2c1c2bf06b515fe3238fde8af71bc435d901b06f21bdc2f486cd1422272c2cc45778b1a05da2afc195046d155e294876085d715c42b7876905d514262848fd125dd12461ea8e89212205744bf84908a8f16b41ea8c9d0e8605ec981454187aa3a2403e87830ee613dc26890731fe913161ea8a3084d7193413584c489d70cd416d8ec0890f0f548dd447b950a29a20b0c00508f6058418788b882c311ec2564081a482283201fc161007e020223dc4c9000a14b423d8487018213ac18781cb06460142275c47b090e132429680c10646014427540c188c632743a1824902c23bcc06080808427084c6ba452b8a56072a028cc450dee17a437886cd0b6e3eac2be87db0726166410c80508a570c3c295437586ea0c3c975452b92c2072a264c0050a822322243c00509920c3c189848706d21456271888c89930014243851506d1121e002848709920c3c29592f9039514ae296847b090e132418782bf000a0f542958c2904fe13b462281710df2) (q (ReplayFast.packedGroup 6 0x7de62286ef1d9a079e1d68a4a832731143778ecd0de2193435d85b7037e075421090ad1f5614c407284750a32061c02f826d04de08fc157807d0f8a2d846998b728317311437886bb0a5a28d438181d5215a46bc1f486de82f30bb45479049014a05ae2a8845281c700ac0df85b702063cd462286f10dde1aec766816b02f229dc47280e3002e30341bc833b1e4a483c2978e13083627944fc4179837e05ac62286f102063cd453b88e508ce30340a6833b0dae384a0b5c1bf0206060465d8f350a5a348c0ad85e718520fbc0228076829b1aec21091fb215904b623087430296056c0bb410d8d76108485680e506f2434466e40cb98da3cd420a81ae81871aec8598c8c81630f545f340ad854e0cc2053c5cd0de21aec90790ad039502662968379241e072c0a5838e811715f40e5402b800a00aa034c1e70f95016625b8ebe8057026401582af057e08dc2c085c68057026402c802b0a5a09ec1f582370b02146c0fc8f51054613c44b6405980560a0404c854718a100ae04c8287057e00ac0b680990a8e097c296820b00b20f9c038808b01024a842c5806915ee05dc25c846b196e172423c917a80d312cc72f8ec319920a2c056806881173f7c13584b701120d6c6c08347069a03f40bb840904b902261ab903b04761dec219840902f2420202cc02b0a8e02641fa808b00360164044835b068e02c44658df1012a029a058c35b069a0cec2e48333014a0ea43a78af481130ccc0e083571876141c052808b0752172439392ab1e9e2bd42168c4507da1bc435d822c80b3151c04c802b07ea1c9c02c84b70111029e2098217245d0226044844f04423ada02cc333041607041ab830103fe02942068058811705dc07e81f680b30c04111808b038218640bc83df14c2140c7318e7f199631bc6b6861305121bd2015c099050e0afc0158099020100ae0b580990a8e0a1c0e6852d0e4e00ac62286f10d7600d41ad834700b201bc122922f081205dc8a485190ada4a04299405986b60d341a38439021a0294413904905fa059c20c903104020e741e48595079e1a84687403586ae1724182877b1e2610ca015c16b0a8e0264143820b04be1c9c1c0801b016210e41ad83470056025c0538245012a0fbc1d9922f11b629840b38dcb1d8a3a9c7318d99083e0a2c01a805903163d82015c35b069a0d1c21c80990e4e0e0400d8547014a00ac25b8f8b075e120423f8c6b0f2a036456884012176140c93f884880570d6c1a3843904160bc413e922f079e3fd476e8615096e3274015814c81631c9c1c0801b07ce097c2a68f0d0346164c1d98357016201bc06580c3096e332463587950bf102c61788781099e0c0453082231d8a3a9c6378e631b3235b420f828b016204b40c94287839a46bc11bc949063a0c64412416b81320fd404c816b0b9246dc0e68531045a14647b8416b8e4e02642a381cd02d610e462286f10d7608b408480d900f2127a0fbd1b7045905ae2a68f0d0b26113c25b8d78827b06fc08180d5837a44da04cc0990a5a05ac11b813d01aa0a1c1aa81f6850f172468687c50f960d1c1a683911792456413d80a51dfe49f439a825d07b20ea494440d5827a08dc2448099035e15c41a3834d069e0a1c3b8904901aa0c640fc88bf09ba297a06ac1f901a90a1e2b8828104f601bc77f872f24fa177427d90490e6a097428483a91a1d08de09e82b902d6151c09e809902420a1c1578236850f12bc6f4825f05d20a0413d862f1dfe31ac713828719590ae615c82af013216dc0b585cd0dee17a40df859d086e03b46c085d9226603d43aa42b9813205ac3e580ec846f16dc2e686f70bd2166c2c0890282d73aac04c816b043b06fc65d810325ed05ae04c816b055e16dc2e686f70bd2166c2c08371063203520b5c099027a16dc13d852d050218bc1f085cd0de21aec0b58379216603520b5c13d013234340b583470e4e0d6c23f8139090905ae29682810c5e09ec1f082a908c6348c82b8078827b026429681e681ab226c27189a0813305ac1768547057e343410e80d5058208dc11e87cb04f6029482482b7027604f41ad834705fa026412e87450ce606d215bc5c908763d3c235817681ab08740b582ed0a8e035415f81cd235e240c0df87c51fbe01c46c08347009e097407a81b502fd08760b582ed0a8e035410e87150582141c3e6421d8b6e07342e686f10d7635dc580416b8a8e05ac06a83e70b6e173437b86c30de21aec25782bf1cbe3434105825f043a073416082b7046e09ec3e580a503da08fc20689032166192c20b820706be15e42c28d790c2a1df475f8eaf078a1a6c32c85cf0bc639f41ab8dc6843b151c0b585b701aa173437886bb095e0afc686820b0242097c6bb853706f2240c0b687c500e2478c5e9834d00c601343be416b857e03542578e5f089e3adc15c8597043a1f1206aceab02d616dc2e686f10d760afc4b980d5046e08f4393813b027a12141a2837905fe0bf447040d5857e25cc0e685310a6e1c9c28c8379090a04e495480f90c620d6c17f82fd01aa0dda0b5c2bf1a1a14b415c81bf0f8a040c0c0833b068e005c70f875502d61d3c61442b9835e07342db85cd0de21aec6bb87cf120e127211dc1ff057208ea283c507006e1d8a2b8cbc706010ade0ff8c9280d30adc7d480688abf224c18c863e860f1cd4183454ba46e) (ReplayFast.packedGroup 6 0x4e46388e911b9a009487541938892236207bc0f7057e343431892e3017e0c945c38503089e041c086c5511d75030e014802b0242082c17883210cce1a5c06880c3021a162c2b483e70a5a154490d84bb197e071c75484111d660f44318410d83b2030e01480d10056064c086921a805300ac29680c30242082c17883210cce1a5c06881db07ce10cc06785510b1615a41d78ea9005212ec691841106f21f5449441db81860766015852d01ed030e2ae802b0242082c17883210cce1a5c068852d03260f9c21980cf01860afc9718d0d02ee1c9c33f81670aa212ec64e83d50c2a142c2068435078e3acc72a85971d59030e015852d0326033c06880050aa206bc2818b871a06030c0f48dec835f118c64e83d507de3bcc340419381a200ac8fb418b9d561b2c318817988ca145a07bc58b089e154407b40298a0600a20abc4630d9604520a6c51d03aa118c877864907820b3412185350acd045664e8e8900fa1d0c1f781a70f05030e0e682e3018626da086c6cb05f103b648780ec8203118c03c40d1805614b408180d1037a06fc15f9217030210e422787c5068e0d3495280a5090a387c91b837d086a04fc10b922f04f63bbc07bc569020e3af2068c0050a5a07a40818a770056048410582f10642199c3068f3502da14b407b8503170e239406885511bda0e5c68140f7820606fc0c0815b11c9030e281852d170e15446f681d514d629d451984492225014664e83d5040900ae002802a809b217c26c88708057014402681010056014407b8a47188a1bc4061837f145503de0158051188a1bbc76684df01ee122426a40f789be079a015c051009a00ac18d80f713b6311437886bb084242b423a885d09ae217a07bc051009a1aac18d802b01ee203426f881081ef0c6c0ea80f710be311437886bb0a4d03de01584df09c2214c2db8c451f561bc443286bb07aa084429840f384d2137443840a790420c744a2405180a2013401580a701e626cc26b89b081e70c6c40784d71021038e6c68a5e814f013402880a701c6122407984d703f2299a079c48903f2297a071c04d00a2029c5308f5101c6160453340e3988a1bbc76684d7096a297a053cc450de204340a68a611c260cec0e4405188c60134015852d00a207ac2db8c450de21aec05381af01c612fc0ec80f713e2053428a8944814f01340288c450de2118c0158115014e05340794115809a0144231802b02ae076409683d5193a12dc7df917504c503ce1dd831d016b2084270881a80a30134015852d00a202d40718c450de21aec25f811503b60c6c0794115988a1bc43668463029a072c08a90ef07822b32071c0c1245502d6028804d005602d4096817903160c6c071418b82ae204a0bccc450de2118c0a680e382ae072a05ac051009a026625b826a80a300ac29680e3188a1bc436686710d7600ac3558463009a029c0a68051013202d40bc878f039505e607e86ab02ee06d41ee8a30816b14b40f4897719ba045469181cb06f249a402b852f029228a42d1832906760d6c0e087811df207fc11a40a7814e0c6c4d984e11359029e40884e11015014601586ab12ee01342db80508133287c2708a1a80a3118c29684b723ba0e343c583790a16029c051843504aa1a2a026c00500a201342af8051009a05ac62286f1009a00ac296805103d606bc2318099063205341684099988a1bc4366852d01323614060823f016905ae1548319117103de168831901e7228427189b280a3014402688fd188a1bc435d85b7041600ac07984430c7e03dc0ea816b04d2139c4ee416b89be113207bc8ed1f5614c44828519098903ce0158903188a1bc435d8d770a3616dc31f80f305c207540fc86e508b62772079c8ed188a1bbc76686f10d7616dc26f84e311f6229c31281d50af23eac29886fb120903b621e842501ed0146015804d00a222e462286f10d7612c40ea8d771236138c26b891280a3311437886cd0a5a00ac065804d00a202646c2823f03d206bc06080b58726072a04ccc450de21aec45a84bf0396045454283c109f101462318c450dde3b34378802b0a5a053404c832300a202d406080e383d206ba05ac9ff13f243044f44099988a1bc4231814d0d76082c3758497097e026468680791a7604544564099988a1bdc2f482af0fb616744fc8449139d0136026802b0132311437880b513b613ac35d8319215a108416a8475228d02d662286f10d760264026802b01da02d41d28d1b221a323205acc450de21aec2db81bf00560c6417781d5215a10847d5853108ea263428c85a881330874026c5b701c600ac62286f101320bb4221852d006e13ac3e689db0d7606fc21090ad03aa03941bc8fab130e303491d804d069e155c052403785da02d407a817703d205ac01b40b5837e261c0a0812903d205e204cc1bf01c605b4015809913b6048425780b5165e3114378842101ca050205acc450df21ad43778ecd0dee17a42db84df09ae47045ac8a3f09e61e7c3d084491c26027414b859d016a3df204cc0e3041600ac3558099188a1be435a86ef1d9a1bdc2f486f10d4616dc07989dd139a279c39e837f08b611dc17189b281e7137c4ec87590eae27144e48fe109e213cc2248343068202747b7859c8133038c2db81bf041605b4090802b05e212bc0c58193063e0264334862b03ee137c515807f01e5))))) (q (q (q (ReplayFast.packedGroup 6 0x31e00c921f16f2248c09680c6806b006401a844902022e3c6c68b928203138427184d70892170427884571a9215e42c08bb9174224845a881bf054e074201ac449003200d2024c4a116a500d626f84b70aa23adc9c08615006a14442788ae31b8e242c5ae86ab0e56012408042158a4a3a220d7c42b0be505ee29c8ace817f149452880bf0e6904f68a78bac826b0e1439a41319e1a45ec8ff406988de478430a84cc8033001400c404187ba08140b0402b8d0e343200cc02b02620064020806914d604d409e810a826301a409a8041005605ec09886ab1d4904c60208069026a05ec0df801900563c4475280ab00e236040e980e50262137c57586ed0ad6198428e86bf035e2eda098cae1026215ac330851d0d7e2dfc0d7c53706f23ff20bdd21702060064015852d0ab6041c22792cb19f60b8c6f341579da64a9209ac02b003204d40ab84e302f6249a0abc17b176901a603481570056079a0abc0690082055c01581bf003229140d78ea50d5602ac15982130b361b6c32684210d8e09ba109cea51e2215e42be87c303a30f541968572835f00ac0d1c9fb09be278a0abc0690056011a034c02b003201a4020821d23f1033e2ad8ddc80d30064034801900820874067802b003204d41338a450c9224a4159863a819f0064020821d00560064020852d0aa629140f5815701ca486c8fb80cf035d055e671921b23ee3aac0ab4135934a138c44f4041805604d400c894d03b2042c0158041026a00644a681d9034613841358a40834700ac8fc4135826a068c015813503b2010418b802b09c2065c135885a826b01040e8801900562694403852d0ab625d422484d71d6e2674227904900aa45ec63581351b8d074600c802b134a0104296899509e2156c4ba8ebf08920fbc7798eb68083010425c41a380560c5c43340699b0a0d1c1eb4041803200ac29684b70346076402084e109ae07448fc8a4100d2298a0e8c02b062e05ec44340418056068c0208a33062e2142020c02b003214b42ad81eb0346076425b8213105226dc02081d100aa3082109c4d709c200ac18b81d3032e21dc42d8193025a22220ecca6b062e21fa0d1c4b7003214b401589a50346135c4ce84e109c6260444f8069a0922a3c3b88068834726944ba8449100e253425b852d0ab607ac49a81d51bce113c6b18c21026a367c26b917b20922672059c505016615820cfc2971ef905ee2df8581094e1b742cd8219042505964ee84e7115505360b2844e826705640da4131949e1264570401b8972006a097c107089e33e2060c4b90181049e2818b8719f90456100843281bf0c0c13e406d86020d6c89a805982f609f2022cb870a0600d62a88058804b140c5c3844f020e12dc75a4019804a00ac00c80351d4a3c4402386ab008a0afc7ef913506060c02022c0471d4a1aac7888005008a412414c8a8f01320d3403680a481330d6c2c581c104b60ab4052406d9e4e0704036815b06a501160238ea50d560014022929b13c6293c5be8b6314de07540998b08808b137c5358bb715d627ec5c682cd14de177a01ac019004a00ac0ec8035243614b404c8045057e3f7c3e5808986060d6c2a88088808b48ac90d8099000a14b42c585690aa2105457b82151bde07b452e80450b7e039410382650d8a135c3668bb715d60db44fd4035803207640128005005614b4063819701de045415f855115ee037c1a391bd06b6067c01a823c822b172401591f9125214b48e4825b03d2099c32481d5029a090c67081271a3d03be25b840507de068c7c58118818f1aac04c85c9053203bc0388fdf168a1cd406340ef85321aac0b680050416096c0f4858b0ad21544732823d1bde392c14286531f3a333200dc5511d850066012802b0032006a060c55119fd006e29680051d4a3c4402380810035015e122823b0229006e355812f071e076a00cc02b004a08dc296826d0b92118400c921b23ee0f5464e80c121de31a431192ab01d20d5c09886030ca6101a00cc55100ae0a1c0ff801b00e20afc8c8827d0446022400c401b88c21724160801b05b218b48a480fd0ce603bc65c84ab04aa43a41d142c1836a0ae6906812a850f1724002821503d210241834057a44a0a0454780570b0228a422781070aa23af404a8c3b0b250a065da84e116a909b6296826d243647dc1ea80c108f509b6296809904c509965318ba915ca27cc28d871c84c7154425b844f04c3041c75b423790ce08dc230887f032e138426b885b10ee09160bf823b8e86056c0da4237910e21bc43f8261038d08d643584d710d108b643e84d710e908461e991e283f3118c534848707f204520fbc3d10e99079e535810b89be293a068cf11008e3a940f382d917dd009601580250a5a03441768443000a3c440238ea5037e0a6482480371b02164c7ef80f5042e0972068c02b0242082c17883210cd218ac01281210a5a042c06841e7808e3a940df807104ca061a085c4e709be01fc2578551008e06fc6e340d1895e15445b18b0916fa03440854029889e0e4425780288187030c5a441db9ffa155c47c8f1e838f13c4249410b895e2dd45848b6316fa0e642248df71d463b6475b40f79f6e42ca068c399142a3a8a061cf2b194500a608581071d150096014802b0242082c17883210cd617bc068852d018603dc0c5858b0ad215444b9813b08fa) (ReplayFast.packedGroup 6 0x137c04c802b008e3c4475289e3149e1aac15981cf0b3a1b6c32691a3047e04dc292807c8057004c22484e100fe118c0158019013202a4159859d0db6193432e80b123f208f452040b18566073c8d1826f047e017c6c28cbb23ee19241c48723090902a6133823d13ad0266105855b03d627f482282b31bce02a4067402b80320074015885b062e290203fc4d70416245c5318317043a21da034c20b03c63512026c463096e345c8bb8055089e1564125402b841608ea00eca71062e2212009c0190056004c4d2899f128a0c6c3ff801d112600ec4d04035988a1bc43668671017d007600e80351d56264201ac463128a26944d085bb0b9a1bc432e858100760a8c05c82c6803b08741544013805601fc009801d006a0bb4026901909da13fc28080a50386360c462404d91fa077c01dc0dd188900d607684b90b023d44276803501c23fe201ac4eb0636013200ec02b00fe004c2448eab006a03b400e84bb0d5600dc2c085b71b1a45f47a8803b074e112c220819d0f2e1e641a086ae806f2a3c3559049053204b404c833b22f90076009802b00fe3aac00e92190636394a00ec02b00fe004c00e8eab01da160401a816d0b6e11cc1c490b1159e03f46228d8d1ea2483409586f10dee110401b86cd0d8617a41b1403782e608b201ac01d1d561bac62286ef1d9a00d401b8857063622d201bceab08c20e248588131022a16548248ceb14f228a49158d3b06b61c84878403591720c6c079401d8032299418d8879019600dc5b74013805601fc01a82f1003a173437b85e900d2004c09e86ab037e0594580819101623d520c8c57903a2034a0b2c0350b9a037637b85e901b904f601a85cd0dde3b3437b85e90d86059448182690b0236348be916f09ce166c2258441033a1e9c3d18b5b05623ef415181b31f92148c0fa401380d200d400980ed90f60c6c5334013897617343778ecd0dee17a42c08d8d22fa45bc009859b089611040ce87b313ce1ebc15886ae8027173437b86c30b0245f40d9833b002501a601a85cd0dde1a9437b85e911fa01a40ef80dd8b0245f4058c59b06760abc3e2406989d60c6c530885f046a42a443d401d816201fc01580dd08c603b4034800b003a47742488774803b1bac24e8b3b0b023d5415189bf1ea20cec28c88e909da00748a28231060101a61c4828501560a7416b819107a201a2076c4b70136345c005844f070e14ec3a08eb701de088206ec0b100fe00ac06e813d14ee03b209ec035071202ac2e687270dee477436189091236328c48a40dd896e026c227921906361fea058c07f005600640588b88817f45542be84ed0ac902c600c85bb0b9a1bbc3528ecd0dee17a43618bad027a0e64651848f238a16048b7833b0a9e2ebc5cc824709da07b4058407f805600645d8807f13f602fc0238f111d4a11a43558aeb01ba13b468780e18fb2117a06ecbb50b0216fc2e887070d9a0db402b8bb6817f08dc5da85810b7e27ec5358aeb01ba02fc08391f70b32115c36d84ed0ce21b342b2845f0f3a2edc1ee8d46817f172404d80bf1b4e403a05fd0b1071202fc56781f707d902fe85884610b7e172405f90ef12522bd41e0851f09da401206ecaeb13f6486c9128389216231f42a180e501fa073409586ed176e1984364836c80ff00ac5da8b8d073200645d88bb505e2160406e8121064219a4315812101c212bc023816d037e01fc6dc8e311b910386132826d08c60a1c1c48485050a02ac09c82d7068e0382143c121020e113c8fa91f700fe06fc8ee8a151b6d0a162318389090a4774311863084db486c91280eb820634b206ecbb5171a1714535887f096e09940238f111d4a2dd4355845b01d62bac166861b0a32147c5db855503b6014406e8cf284cb026c083844f244a3ae42638e9884b7336c00540ab8a4a0e2439380170a2e18c201ac5bb0b722e2a015c019006a138405584490056096c6c6898a84b7096c0f1800b0712334212dc019019600e2015c019006a138405584df089200ac4c18c4509e21bdc04e85e91a0d00ae0158019006a1384055825b03c6002a12dc035047600ae00c803509ae138405584df00720b244cc898912fa00ac65d846300f218bc30488e48157269c055898104770e240f18cd0843307b40d94035806a112426b84e1047608646228d8d01c61bdc3778c8d147a17a476684630b3233ac045421989c2137c26b844914ea47e45318a41149e086404986ab151e412409682990676026211dc23b063607ba11ec389085d07be27084e309ae11246228d8d0dee17a42cc859d051615f4157809d09da13c42e781ef2032135c5868b43022621ca0f7c1ef167a05c45ca409d988a1be435a8e131cae02720f7c5b7188a1bbc76684f30df21ad435481ef13de1efc709809d056a3df211dc4df09c6135c10c823b1752249c1408b7d151e42c41c48c7d0e9a47841e8856302fa49d211dc5c9089216fc2c08eb10b3213b436d865d201e088a11bd22b0a4a4832111c4e109ae3a9448b8b4721620e2456780e50a8648340e6849915c9086627084df09c6135c2248a6f04323ac45d48927050204045be4219970e13c459f890d16c60406231838923b9026e04d8c0b22ed00d62248019006a29c4063cd8d14d900d601a8019018e3aac5b38037806e1942063c4e109be138c22480190092031c18d8d8d1101)) (q (ReplayFast.packedGroup 6 0x7201dca55176100e60708b78803b00e400e4025802200640128a55132613c462286f70bd200ec020c09d0892341a012c01904ad00460208013002200940ee80670015009600c8011004a012479a80451079012603a804580220094009804900e20afc221804480930064008802518da1942012c0410032009402884e10091009600c85b7004a01cc2be80510f0a112486485cc80e705cc4414025802600440398025010101ce00c80b100a101060098011008217242c8806700e60bb42218eab04ba14945ce86fd02de0e2c3aa846b040a12aa039c067057e07742c8844f020e18dc0ff808906664564283807309720ada039c07307960972044c1dd0c6e07fc04480e70972044467c40898b2207742e4807304360972033c59105da110c12e85250dfe1bf2020c0190082018a027c5c90c2101160df87c51fbe013c917846904890106009801100322ec48b18c6d00320afc27189230f963f7c0448025857e1f2c1358409065e1cd49808cb906ae360200dc7cb0015004604c8041004a12bc009801103ba006c105825f188a1bbc766806703ba002c02284df09b22e041488cea80cf162c0338c450dde3b3437b85e9172a1aa43da8b8280cf31143778ecd00ce45f2022c1dd00162d7c2c0916f147e13b40224099808200945b184df171901161488c9c808300940098011008207740058f108083009425780130022077400d80410b16034c0688f51008a3d52033c58122de011676184ed1bd60cec090825f057e0c04730822b051232b40d04041802629bc012801b01a2173437b86c30082011448140418b0245f48948f51067613b427a83010392327410c8b12804b006c009801103ba35140058025167e13845c6402594de07746a2800b020e113c012858b0ad2115c5c384f101fe04f474f8b20804b45c40ee8d4500161bf41c3872702ee18c439a867f0be204fc87a819904d900460088025003220f2008c0250026006c04c81bd00320afc0df87c51e6e0d1c0ab8011085e387c3aa92371852019c10b80408133006447980258036004c012804580e20afc0df87c51b02060c1a380f50a95009600c86510026006c0128019057e25cc020c0410b16154409091a90b9a1bdc37785e91d9a02648be916f06762b8c1ad84bb027a04e40224099975a2e3c59184f1013901162c0916f1d5235bc682841d091a066c5878b49172101065d88b93164a2eec0618bbc804b0afc68692e30e4e00640c58433075e05dc33f81670612327495586150a1610d419d817117622e4c59291311775006e009801b013201140ee800b057e164431b8025066607fc355829100f209740ad8525008205da04cc01300362f6c022405194ca21e418d8bb08037006400d805080c72d4c2708bb080a3113c25b855104c63adc12387848037004c25b804502da082c12f807104d60204950858b2076154400d806301ba15a2022c013008a0144259811100ea077400580e7025d01d600c88f280a30114009805103ba45c400584b7004a10141f7807480a3011425b8727088d0116022801309660afc04c81dd0b22325431b81ff013631143778ecd01820a4465f80510606097427e835b02be0712060c11114c2140c67e916f0729026e08884b301ce049c065829100a3149402840998222006443080c0808b026c0098019008a1e144368c45096e1bdc361816525c607e414140458032026402241658b6e059418d83a114d905964419157110104f66d283ab075e0dbc26641318a4a0be2065c5690b163402055d1c50a1e45ba01bc1d91349007600e89a6802700dc00980cb015604dc098870509be3aac38b4137863a0dea098c2d30ff1032e00980370156032c38240f392d20c64513403b989e25ba01bc0f3006e02ac0098a2b0636212458e81311d562c0c01d871e82632c742c0803b1ea21f3c31a80a9041903ce01b801300322c6a01bc0ab002600dc51785811b1a143c7a84037819602ac009831b09c2137c27180370c6a03cc01d8b06806f3aac42687fd0fca00dc42040f389be210a065c0cb0156004c079412d8b9a1bdc2f480c8825731f495a40f389ae137c27080f322562c2c57f80a915e503ce57c878901522c1a076c5b70b9a1bbc76680ed0636289c8608a2e81db2114860884c8197006400980ab145a0c6c42584df160a032c58784f11ea2160459140ab80262c840098a330026274407980ed0b922ca40558b2b02564724569412b8a3e16fc2c082cd06da1b4436786c90292197c385822324b61742055c4d709be2c640558b0881e703cc009811589c2135c26f8afd163202a458440f3802603b600c8b24814f029c18c831b0ffd03864c483191491037618d808a819f149410f40bf8b12072a024c049147502c627187eb063622f204dc4b7013502ae2928b9d241a28c41ee81768153118c04d8389096e10bc0f9829c813303bc442407f852e1882034c113015500ae292809b096e2e7415c40138032004c105802b063201a40538a65136601fc1598319041631143ed86f7039617a42ce896b088a15e410a84a880ff05ac10e84ea80d3004c015844906320c7400c81ef0f7226d2015c013003200ac0ec8bb114d627ec0e782b300d2011c75286ab037e2bac109859b0db6193432e826f0d8e1262034c2b300d2041c8fb859d19761b6c02f864d04dd00ae00980190892) (q (ReplayFast.packedGroup 6 0x89c15f8005145206a40d38b690066060403b80f502762c7c6958eb7013237a2001cef104660af41628123000e0afc01e400186aa009c091812102da082c032840d086210d4004802f015e01740c781ad0c8618ac31380010006008c7d08695052e0cf40688d6680bb00240178065086a10c40df80270246001c090816d028603ec09f8103095e1224069818d1a7a0ee469c400980ca10d4218840d037e0af40138123000e0afc090816d027e051432a8103095e12240048c6718ba311c06a805d052e05f45e58f7c8013195405b807f031a3d9c31586271f42046c08e80090d2a032c17a814281970a5414b8c230452045a03fcbeb17e62f9402e819e80cb06fc15e82c5004e048c003812102da0afc10581b7014a06240d3802d028a195425784891afa019406980d5016e3d9c31380cb17d601fc5f240cb8c563e8408e80cb05ea2fea06acc4717da2ffc2898da9186a0c8c12a40d38416190c0578003004606b431586271f421b840688d3d00fe3562068c3b91a4208bc6aa40658286019432180af000606b431580d11f420ee419e8d5681a3359c0658d9280cb319c5f980d3180500f621881bf014a06dc0d38033030201dc07a8b1f0a8100b600381bf057e0b142188a29034e0514019906501e1001e0df8121057e0b14105842d145206a40d38033000e0ff4068803d028a03541148027007a4b440d2802d0cde190403240d5885a28a40d382bf037e0b14019800701a2060407a80d501ae0af4008820881af00f400281e9047103460df842d1452069c0d4818100660ff415f82c5000e00140c4812102da082c00880d101ae08cc778813b0a8a037473a8e1d1ac2363c9878de481bb37a46958099a1ce112404c8a8c81af05b40df842d145206240d481a700660ff406881210416035c06e80df17ca2f8c5ef80e1841e3dfc7b340df81be2fd45fd8bf91ece090431540df81963d9c604930f180d03766158c4717da4c3c5ff40d7837e10b451482bf02da06240d481a7058a00cc00383fd030203d4068812101ae30741178c6481af05b406e822f01ad037660c8c1717c22fdc1cd8c0481af08e420a80d58eee14f2068c121044e08a406840d381963d9a068cc6501a23d9c60a40d18c563e846258bf11802035c19e40cb8c523e143158fa101ae17b40a78489018712ec28140bd83820292013c011017a009c061830f1506138454540c58b2245c415f81dd03fa0492061c02715fa138459040a9837e0652013c0bd0022009c13f810f0182235c5848b2109c6135c4758b19037e040c8474027804e004405e80a9061e1c22054ca89004f001405e80890182351408980eb03ba02a40618115004d030e008830f0fa50306008865b00222a4c1868850817b00140088a0514660c4c18a827f0b7a24ec40c8a2f0182030c06280bd00d20e2406481ca818b001439d40c3800a28cc459801b103229dc2a440c182da001421f40bd8e2628ca058c5810b863b34358914f05e6081a053c1a90e5d027619f829e80370afc0ee801a8137023c19f912c813328140ea89b881130264008808881330c640088950811b00445024089952625d41858a328103258c596894c80eb0cfc41f40398662096201bc03700722aea01bc019006d014e3a38334806f270c19880531501006600c8ac309be00dc556407389be2ab200cc06b11aa0f5400c406d81ee45ba035c4e31585015615f8bd480a72b2c121857d15262b0c22485990afa1b6c36c86710d9a3b349498d892486168c27684ef15660cac8d88aba80a301c42b18049918234b2022c005142d00e626b8ac2806f0de41c48a93158a11240a88ac880572054121883e804f0014535802b039a009a015c389000a29ac01b86fd00d221fc0158854806f2ed40028a6b006e009e6a28026806f0e240028a6b03ba005c07280390d9e197c01b403993f62edc1c48fe706da0f045758331008500de00882e505962b0a013c87f004b004442a401d86162b0a00cc2a723c6076a009d2df10290046002801d006e004c00c8039002247c42d880251e6a2cc429e85c90a7e009c1b28d0f00921e6c16b8045040a1f3429090530ee201b406f834d00d6141a022cd0d034e09dc01940378072004400c801d008a12e421d817724ae113c01b8eb6807300442ac4037806e08840838449026d007600c80250026004400e84af007206fc392862f00a603140c381831be202543e280df01ea085c209403ba4ae02340bb4039895e156401b80550072113c13c80ed04c100e603892a106ae0d641eb8fde803b1564958874102ee12dc07c81bf01a900660088019003a00e426f803a803b0064008801d043a0092013c735004d01261c28135004d009601280110091013679884988093157c023402782ee2c543084025804a004401380458ab24ac40bb804f01d2080a013c04900260094022801104be0bc42ac92b111760a74318844f06f21cd424585b5009a44dc09f83ef007a18bc02880730b9a009c37b869100ea1c1427880f280eb051c1df8319051e0e6427884a480e7113c2ac8107004f009c6b2405185e21fb2026c35706b20c0477f8050809300440244045804a0044022804d006e03bc076885080cf080424140458022011425b85030ab23afa01bc0a7006d014605e8b32809305ac90d404594c22e1a012c0250032194400880191d56) (ReplayFast.packedGroup 6 0x449028a4080f30044228923900221144040406580ca0c3418a80051185019600888d506360014458405d802211444148605107501661268349066d015e2e680110b7a205a028c0d902fa0422023c011154a0014523830f16e900ee12182cf01390076535801d134900e64a3850280671474038925d086e02ca018c3d5067e00cc2bc88db0ae613b411f8f3d1fe24482010c0110062001451a802100a100d600881f08063004401d80310072097c01a814b008e05da01ac05103e2015c01a806513e9015e02880050afa021a026c057157d00d602c80310072097c01d8051015a001402e804d006a2aaa02cc03b00a2001418780310072097c0568a1d067e016416781cb00ef090c03b4065806200ec01c825f015a019419f805118b600cc38380790ce2023a006c011001a11b2028c051000a079a02eca0f09be2822028c03b00a200e412f80311e2202b4207405180760144788807d0f86016402e407d8072090c166807d00ed014602891c680ef15f4193829f0cea167c03b4079975e137c5bb4051807600c401c825f1e2202b4028840f00721f0c121807f0daa19d4890807880ff1f0c207878f007101f619f807980221a7a02ec01100310146018803b1e22011c0da8e8900fa00c401d8f110072097c056894a809b29ec26f8a7c807700142758ea5061e00443e840398022014401c8031009a00ec1ea913300f210a40388ffd008e017427b407980e23ff40238e8900bb16bc2d38730809b00c40288039002a3a940f88b6e807700ec0f8869f0b861f0c02e840f067e01340a48fd90cea01de3878d3680bb00c40ae804d8d3e00c4028803900e2058c4658185037e06e4072805d00ee028c15d90551fbe1f2c1e8823f049a0734048840f03ce0134890407783f617d4899403b8062014401c8015007627d2032c1e515bd017601881b90382014401c84d11a820f34259835906ae029469582a11fbd00ee0188051007200548e380050f8100e6028803113b6068c0568039002226ec0f885bd13be0cfc02c803b099610dc187892f0e92346a02cc2150af200ca02bc57d06961302028cf1100220fc454a404f8522457c0bb404782b611c43a1403b93f2137c4f04039938a137c4e340338b860cfc2e987070ce244840eb8fd88063011c00884c8802b00c4019853b23c62f4c211917b00e200cc6c0816301b205dc2b180310a76478c0b18bd3084600547ef845508260d6a019c7cb06b236040b180d90eee3492018c03300e2078492b803100721dfc95e876106ae0dd201cd25702ee00e46c080d902c500e601c83591fbd00e60188bdb1c3606e40e0925702ee0784019823f04e200e405182a1054a385c01d83e500a20a440ad879d00f213b40278057097235e202bc3fb0a7a146422889ab252a258a01dc455226500e612e83570ec100ce03885251a4e00cc95a803125420d640e081b91fbe093c05283cf1fea0e7c6534033806636040b180d900722c5c08f40398a7608440bb403386b207040dc87cb1fbe14ec12791e30efa2f4a018c1bf007500b60198031005a2bbc02e8039049a0aec19b80590062017401c82bb06b500e6018802d15de017459480390142055419b8bb527020944224858f00ba00b4577803102aa0cdc12880111c9a2b242b48e231cf20bec6b34039806200b4577805d176a135c5d4901d02ba16c4465807907c61daa018c02d15de01740088ac906760d242e18031177600e45df85691a6e1c2c2f48bb522e62ca201cc251019d00c60168aef069201740188251043e16bc19c8133006500c601680111592170c19d800514ea2efc2b48d370e0e1aec8888d370e1617a48a8928502ea132a016c03300ba00b40328b7d176a13845aa805109ae2ea2016c02d1752135c5da402d976a00c40168b7d00ee118c02b8280805b00b403f82df00ee004456485c3067e026433a80391fb2039494b92da81331c3c2e985d509ca15e427688db16a900e65dd801115920b3c01c805c80ff139c49340398cc619d41728039224101de5dd8bbf0a3a004456482cf0ad2170c19f85d30e0e19c436686e5142211641e084c31752134c0a48d150059019626f8bb480bb0174019c033124d01761408bb509ae137c5d48b7d00ba118c02b405d940200445648bbf06622bbc2b4803d8b86026a01cc23f039a074c13d82bf135100ce2718bb48063138c493402d800a29d2011c0110eb5002618c8a0a800f0c2c1898a5880072654187894080030024119800700020af416281bf004e048c27682bf0006008c0168f350c2e126c24a813f01ea00c42bc8f511d4900c60dd8011000a1544653853906620b742d9402d930e040c25740239b72304c1dc8dc0801306fc01381230002000c14d8c151b8e089c778813b06aa368c6cf8d1d19be14346d54003800600b2000cd7d000208cc0918009044e3bc4090816d1bd2389c011823306aa39f2011ceb7031e0382004c005057e009c09180010466089c004840d1de204840b6813b0252008c58f8355060200c4346802f016e02642248de11ba21de41498f7c80470af415f8007004e08cc00180090246089c011815b06aa0c042818f350fa200be526869880473bc40df802302760602011c1bf02821db407a81031e020dac011853f0721008e2c6833100720d5418091791a560edc53f4009858a06fc09182331de2)))) (q (q (ReplayFast.packedGroup 6 0x2e940198079002a0cc40198bab0afa01e40078ba5002a27cc5728011007a2aea019c079001e2e94019852500aa149427b83d300920082019c00f01822e92007c00f0d7600cc572805d00e60de429785370a32073402f828d13e501ce02e803315ca01e403989f300e22f4c37380cd029901ce00786bb00be35dc016405d80662b9403c8077175500ce00786cd00f201745d5878f006627ca02ec00f0ce2197435d8079004e01744f9805f0a6e0de41bf8b6d244e298c2108011004a039455d8013252e3f6202fc1d50145017602e80a3039a074c042899c80bb01e4038805f0a6214dc531851906f21264039805c810b01e4038919080bf14dc1bc81aa801f003c5728707011a033c045400f8db601e4044809b001e017c03883ff13e60cc405780850aea1ccc1a881b4815f0de411f91d501470014531400f8136028c03c925d080e2eac0578ff5001e094c04e80a4801f026c051925d175608944f9852d011a166c1578551001d02be03c8f2702b241aa051c379086e0544016409b80f21764198808d013502760dc9186813701e42cc84371e92100c1e983cf0e8e1d82046c5810059022636d852d082a01e40388033175609443738085055e1ccc2cd8cb30af20baa03cc011243601e418784ac80f3001445c407780660cc203ac37f004d01ce127924f04f90176072871880330064565405b828e022201bc0b10042138427184d7147a22fc52f838908c610bc01b404588ca1912003c005041601740038311008a015c10e805a80bb0114058800706260114085405b800e0c4c02291f8800f001400380450119001e00380458632016a003c20b000a0174224800700e6004402285b70b9a0fcc37b86ef039617a4766804109e2000c2348ceb09c20d82039c20b002200140068a1700b70b7c1058011003a00441858317107601cc185820b0022016c10e88d480b7016c105801109c60072035cf350041001e003820b09ae0172032c4d7016d017600880b71585001e02e8313000a001a02ec01115760c640028a0c80a3004418c830f12b1013e00887b0801302d449f40078022027455d40038012001c0014009802200244ab402b804a004e43f801309c2216a009c19700a222140278169111200140198331002600ac1734051809e22240028057032e005440a833101720b3403b807500b9013e0cb80d510b60014010887f09ae21dc1ea80510706013a02ec011107501561e782ab0add00de0128056806b0014012c025061a0c5403c4025806a0c6c0168011006a0c6c012806b00c9009601a831b00220374540812100ba028c02a80af004e00440908037004a008404d80c909c2135c0bd80d91595037600880350636048402e80370146015401380d700ca009401083310192138426b817b01b32acc550817f1575035e008806a814704842a88036806b02c4008803509c622c201ac0a3002224dc09080790122006c5028a131b1a112401a40a38242028a06ac4e110fd025604a8adc81a7004456240d18892009a004c01100122aca05cc83f00220344415409980ba0154011408f8132001406886ad011e004402e80551011023e32e86710d9a034c121808f0042138426b801103e220bc4188005106a118c02b80b92525034e00884e304be157406887e3066220aa068c30f000a015a067c33f1551032622485c109e23ac205ac011250d02260028089127502c605a80b114ce29ac00885d7141d02d6535801103e2299406481cb016a09442c883688193004405a80c914ca29ac06789450b22299c11f864a819f459453540c983e229aa05aca6b006b02d40088035141e299418a8821004203ac53b40b5806a299445a88b9026202d406440cb867e01da064c0c9006a2992064c0b11366008445c88b50396090c6968a850782311437886cd195502d60e580b50b6e0cc445a812d14cd02d605a8a3901830e2401040b587ce02d205bc01106d102d61ae8a388167118c6918ffd077a05f43a14025804a01e2058c01114fa001450f830f15d50186030890c815f0044344408b80222aea02bc829015e208c05a8057011501467fe84631a4601443a140af8a5a0242045c7e109c6208202bc81900ae1bdc2f480af103a02c42bc808b042a136440f40b18b32112441040af8712209406481cb002e03f40bb857711ba102a051c20b00b9021e00889ab010e072a04ec30b14c5021e1858aca80ff0044565405d80fe017203ec02d132a0e644ba40338afa00ca022c011008901e6090807d00f101fe0908079800a01e203ec005024201f4051809d005a01fc0088a170b8629ac2248eb109de298c05680868147001451080050022285c19f812100fe00b4049844914d501f6002807d09c229aa04ec00523f20014535812100aa29c415f8011142e00b405885810de61b640e6926b0f9601f204dc36d23122d2202ac01100a90206008887f097a001441040378022020401b8ac300220c6c0028a0e81330014048401980322aea048c01103e21d6a043c4e300c900de04084e109c60084043803709c613840328ccf025601f201bc02101021384271808709ae138c270801100ca2a8455d8ac5006e001400c807100f22b2c8c881cd032601fa043c08100220c6c03281f109460044667812b140d02060088833004220ec0f8883509c2138c417812b0fc501fe0608a3280fb) (ReplayFast.packedGroup 6 0x21c1d5802d00f6022c74d801d1985001e1e9844e8007000c01080130ab237ec003401d81220182003c01d000e00b42ac80210026160403e805b1d52025474e401d804222ec0124003800a00b400480210026001c001801d00fa071a00fc09f1e7d006e0428099011a16b41024015810a100a009c0231e6a0092007c00b00450036000805d009a017c05f803a80170084006800f0662002c00a400d803e003c16f81e90026006c00f800d010e002406181d50aa237b200fc01f002a008200fc00f06620014018400d800a01ac0064015801e0cc404d80148037003c02a801b09c201da00ac063002a2304934401b801e0cc4008804f00aa004c00d80d109de05642e184570af215da009c0630025006e00d8181004a040c010401b837e0092009c00f0662006c0098083011e023421a82c280371da419c83370b5e4bc2009c00f0662005400d818303021d8439981770672010402582f7014e0fbc0468013017615b406d849b0231006e0dc80bc802b014403f808c801f007c00d801f00c601e4007801f00c601644658049002a1d1c216802b0051003e00f8063066a16c4007401f89ae019426b800700ae0afc00a800900a600d47ef8001008e08fc03a801e801f0164465808d001e07ec21681830e8e09cc19b4049809201bc007405384a201c47ef835507ed005600a80630142014c2168079811a0144025817680a7018c02c88cb014a014c3a3809d0b6216bc16d833704ea02343aa854280df01bc03c80a4802b005404d40a180c6023c020800f06e605da047c063011d025e0508097035d026e26b806589b60192019c03d00650266042808e804f0ed401340918732009a007c4cf001d023e268800e811b134c007408587aa003a041c3db001d01fe1ee800e80f313fc007406f8a02003a031c15d001d0146237800e809711c4007404988d2003a022c52902f10076008801c807f0e1c0224031816200c427684ef09e2003c213807e806302c40138449222600b2011c03100f202140108389009600042318d1101ca15f401281051a8a02440e6803f0b321b6c32e82e500220b2c011403f88c610dc497806e806300140068079010a00c4010803f000215f4004851d004e012469181b106f214142978ff308921ae41e080811d9a30a42e08ce8809301e4010808501ca03e4028808d009205da028c079010a00c40108005007e00040488009004e07540c98f9900c61b0433182e50596026201fc46301061d0c01f82488063023c00480110046021403c803100020cfc2e181528047008c028406f8c623442024c3d1168a0e0c614806f1de64782011c4e30091002600480228033002400c40138012004a04cc00901ad01860048060803b002400e407d801201f2016c009005900a60048028812300248fc408f80121922046c00904cd022e0048106811300242b4408780124872042c00923ed02060048b8c80ff002452c40778012275a039c009167d01960048b4e80c7002448f405f8012288202ec009142d015e00489a480ab00244fd405180122b0a027c0091385013600489b68093002446a4001804200240248bb7245a000401ac005002a485c0064001809200240028087001201fc0048bb7000a00d417884d7001e0034010800114ed00d6024803500122edc01084d709c2003c0808b56806b0124004803500d6004a024c00912510096004802480831e74007403d88c6003a01bc5cb07850026008800880671334007402ba1e2003a011d21f0046095a012c0350025008e00280d30046018c0568aed14e20b344fe80cb00622ef2011c063000a003400880070152269a00dc071001e02740ae80591196058c0528357079a1172006c0910055002e1c48acf00aa01241e984f680130084002801b188a1bdc37785e91d9a00240e5830f158202ac5634009801200342db8389000a002c187812d006d002e004800d071231143778ecd0dee17a42db812d00990026002800900360034010800b03ba00940118c8b14ee0204047883880470094187805714ee322a00dc00d000a006c013830f016211246c68036803700840068005004a009c00d8069010220dc2248d8c8037002400680050a4a096c0ee8c8b1a5e05842768f510af2329c10b90e901fa49a2004c005001216dc00680270b9a1bdc37785e91d9a006c011852b061e02dc003804109da13c44ad800308d2382c675888f09d20d82011c00d000a006c0e585b70b9a1bbc76686f70bd2002401380b7008213bc27884ed001e000c2348e0b19d622d200dc005004e006c1f94009800a16dc01380090b9a1bdc2f4852b1672006e22480b6801300142db800d0b9a1bdc2f4801b0012008c1c480b300ca003a011c00506c2001c01385a1009d002600380088037001426f80b6801b00140f8802303e200f4028800d0066008400d8001001e0c3c0f884d71579000665d81031e6a06fc0568d230bce30a40008c9f06b50146006805114ee0082028c1f111e5003600681f1007b00cc18788d0801b00cc00281f1001a026418780a9157a138454e403383e2001401380b10892031a00dc0050019003e0078079002207c40198005004a00f44188ab70036014455c857d156a137c8948aa3155e044c53b405183e22adc55a8a9900d2008201ec30f004e0014058844901c500ce0038051000a250a007d225001e)) (q (ReplayFast.packedGroup 3 0x7401c801f086a15cc1048647005d0056004802d0042004c01583ef01863bcc00a837902a100ae0168021002600740439112803b0214019400b8042004c00383af0016000c00e82bf005329dc011401d8042004c00383af001600740df8022803b022c016835b0676024a005c02d0042004c25b844f01163a64048807309c20202003c021002614a40038045001600fc2b784f70042004c21484350116154401980871d75002e0108013012e0ec2003c021000a004c1b380070022172c1e1800b096e019a003c02106ce001c00983d300fe030c043801d0dfa022c086401d86ce0084232842f000e004c1e9807f0186) (q (ReplayFast.packedGroup 2 0x8c0548103001a341417184151bdd002e0108013071235140ee8017020618c400880370085002601080030012004406280288013001c044858b089e022c2a88ebc800f00940088021001601a40098007075e1544004802d0042004c00a8019010e030c753802700d90066010855d002600f400d80850032) (ReplayFast.packedGroup 0 0x12800f000600b400380010a3e0014010858b0112002400585510022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34000 : (runProg 6 (evenMask 217) (s34000,get4 s34000 0) p34000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h56 h63 h64 h66 h69 h75 h81 h94 h96 h100 h115 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s34000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u81 81),(R (R Z5305 u115 115) u124 124),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1963,(R Z6777 u52 52),Z1963,Z1963⟩,⟨Z3384,(R Z7601 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z305 7),(R Z4889 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5429 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6892,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3613,(R Z7799 u44 44),Z3613,Z3613⟩⟩,⟨⟨Z478,Z5015,Z478,Z478⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5664 u100 100),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2440,(R Z7169 u44 44),Z2440,Z2440⟩,Z3875⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5146 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1729,(R Z5789 u112 112),Z1729,Z1729⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7371,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4382⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4792 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,(R Z5338 u124 124),Z997,Z997⟩,⟨(R u7 Z1997 7),(R Z6804 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3446,(R Z7625 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z331 71),Z4921,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5462 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2236,(R Z6955 u44 44),Z2236,Z2236⟩,⟨Z3707,(R Z7827 u44 44),Z3707,Z3707⟩⟩,⟨⟨Z546,(R Z5042 u115 115),Z546,Z546⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R (R Z5691 u100 100) u112 112) u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u57 Z2521 57),(R Z7208 u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4014⟩,⟨⟨(R u71 Z739 71),(R (R Z5173 u112 112) u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,(R Z5823 u115 115),Z1787,Z1787⟩,⟨(R u57 Z2945 57),Z7417,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4559⟩⟩,⟨⟨⟨Z161,(R Z4838 u100 100),Z161,Z161⟩,⟨Z1025,(R Z5371 u124 124),Z1025,Z1025⟩,⟨(R u56 Z2036 56),Z6848,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3506,Z7677,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z364 71),Z4948,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1220,(R Z5490 u112 112),Z1220,Z1220⟩,⟨(R u46 Z2299 46),(R Z7027 u44 44),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3783,(R Z7850 u44 44),Z3783,Z3783⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z5079,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u63 Z1568 63),(R Z5725 u112 112),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2610 u122 122),(R Z7262 u75 75),(R Z2610 u122 122),(R Z2610 u122 122)⟩,(R Z4102 u115 115)⟩,⟨⟨(R u96 Z798 96),Z5218,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1871,Z6713,Z1871,Z1871⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7479 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4631 u115 115)⟩⟩,⟨⟨⟨Z267,Z4862,Z267,Z267⟩,⟨Z1077,Z5393,Z1077,Z1077⟩,⟨(R u121 Z2112 121),(R Z6874 u44 44),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3568,(R Z7729 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z431 65),(R Z4994 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1290 28),(R Z5549 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7083,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3830⟩,⟨⟨Z644,Z5098,Z644,Z644⟩,⟨(R u1 Z1666 1),Z5757,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7283 u44 44) u75 75),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4266 u100 100)⟩,⟨⟨Z908,Z5273,Z908,Z908⟩,⟨(R Z1920 u69 69),(R Z6750 u75 75),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z3322,(R Z7537 u52 52),Z3322,Z3322⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4769,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z969 u81 81) u115 115),Z5317,(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6784,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3390,Z7607,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z314 7),(R Z4899 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z5446 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z6896,Z2189,Z2189⟩,⟨Z3645,Z7807,Z3645,Z3645⟩⟩,⟨⟨(R Z487 u66 66),(R Z5022 u112 112),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5670 u100 100) u124 124),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7176 u75 75),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3883⟩,⟨⟨Z705,Z5151,Z705,Z705⟩,⟨Z1755,(R Z5796 u112 112),Z1755,Z1755⟩,⟨(R u63 Z2836 63),Z7385,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4797 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,(R Z5355 u100 100),Z1003,Z1003⟩,⟨(R u71 Z2013 71),Z6812,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3470,(R Z7632 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z335 7),Z4929,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z5468 u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2240 u75 75),Z6966,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3735,(R Z7832 u52 52),Z3735,Z3735⟩⟩,⟨⟨Z551,(R Z5052 u124 124),Z551,Z551⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5700 u100 100) u115 115) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),(R Z7222 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4030 u115 115)⟩,⟨⟨(R u71 Z751 71),(R (R Z5185 u115 115) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1802,(R (R Z5830 u115 115) u124 124),Z1802,Z1802⟩,⟨(R u121 Z2956 121),Z7455,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4571 u115 115)⟩⟩,⟨⟨⟨Z165,(R (R Z4842 u100 100) u112 112),Z165,Z165⟩,⟨Z1047,Z5376,Z1047,Z1047⟩,⟨(R u56 Z2047 56),(R Z6852 u44 44),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3522,(R (R Z7683 u44 44) u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z368 71),Z4956,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R (R Z5501 u115 115) u124 124),Z1235,Z1235⟩,⟨(R Z2321 u61 61),(R (R Z7032 u44 44) u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3789⟩,⟨⟨Z599,(R Z5083 u115 115),Z599,Z599⟩,⟨(R u96 Z1581 96),(R Z5732 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2634 u52 52),(R Z7267 u75 75),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4130⟩,⟨⟨(R u1 Z817 1),(R Z5248 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z6725,Z1897,Z1897⟩,⟨(R u121 Z3060 121),(R Z7485 u44 44),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4654 u112 112) u115 115)⟩⟩,⟨⟨⟨Z271,Z4868,Z271,Z271⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5399 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),(R Z6878 u44 44),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3583,Z7771,Z3583,Z3583⟩⟩,⟨⟨Z453,(R Z4998 u100 100),Z453,Z453⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5567 u112 112) u115 115),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7112,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3839⟩,⟨⟨(R Z650 u69 69),(R Z5129 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1694 65),(R Z5763 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2758,(R (R Z7287 u44 44) u75 75),Z2758,Z2758⟩,(R Z4286 u112 112)⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5281,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z1925,(R Z6757 u75 75),Z1925,Z1925⟩,⟨Z3335,(R (R Z7562 u44 44) u52 52),Z3335,Z3335⟩,(R Z4744 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4777 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,Z5321,Z973,Z973⟩,⟨(R u7 Z1984 7),Z6788,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3424,(R Z7616 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z319 71),Z4910,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5450 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2212 u44 44),Z6900,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3656,(R Z7817 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R Z492 u66 66),Z5030,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u28 Z1402 28),(R (R Z5678 u100 100) u124 124),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u46 Z2458 46),(R Z7185 u75 75),(R u46 Z2458 46),(R u46 Z2458 46)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u7 Z714 7),(R Z5158 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1764 u66 66) u100 100),Z5803,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7390 u52 52),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R (R Z4495 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4805,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1012,(R Z5359 u100 100),Z1012,Z1012⟩,⟨(R u71 Z2021 71),Z6817,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3489,Z7654,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z340 7),Z4937,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1186 56),(R Z5474 u112 112),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6986,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3756,Z7841,Z3756,Z3756⟩⟩,⟨⟨(R u28 Z558 28),(R Z5066 u112 112),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1490,Z5711,Z1490,Z1490⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7231 u75 75),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4058⟩,⟨⟨(R Z781 u32 32),Z5200,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5841 u112 112) u124 124),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u121 Z2963 121),(R Z7464 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z4847 u100 100) u124 124),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1058,Z5382,Z1058,Z1058⟩,⟨(R (R Z2078 u100 100) u112 112),Z6858,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3534,(R Z7714 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z387,Z4960,Z387,Z387⟩,⟨(R u121 Z1265 121),(R (R Z5525 u100 100) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7046 u75 75),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3806⟩,⟨⟨Z625,(R Z5090 u100 100),Z625,Z625⟩,⟨(R Z1605 u127 127),(R Z5738 u115 115),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124),(R (R Z7274 u44 44) u75 75),(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124),(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124)⟩,Z4165⟩,⟨⟨Z877,(R (R Z5256 u100 100) u124 124),Z877,Z877⟩,⟨Z1902,(R Z6731 u75 75),Z1902,Z1902⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7499 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4675 u115 115)⟩⟩,⟨⟨⟨Z293,(R Z4876 u112 112),Z293,Z293⟩,⟨Z1103,(R Z5406 u124 124),Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R Z6883 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3591,(R Z7780 u52 52),Z3591,Z3591⟩⟩,⟨⟨Z462,(R Z5005 u112 112),Z462,Z462⟩,⟨Z1341,(R Z5653 u100 100),Z1341,Z1341⟩,⟨(R u63 Z2407 63),Z7147,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3859⟩,⟨⟨Z654,(R (R Z5133 u100 100) u115 115),Z654,Z654⟩,⟨(R u65 Z1701 65),(R (R Z5769 u112 112) u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7301,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4322 u100 100)⟩,⟨⟨Z926,Z5288,Z926,Z926⟩,⟨Z1931,(R (R Z6762 u52 52) u75 75),Z1931,Z1931⟩,⟨Z3357,Z7572,Z3357,Z3357⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4787 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z981 28),(R Z5328 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1992 7),Z6797,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3430,(R Z7621 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z327 71),Z4915,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5456,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2220,(R Z6912 u75 75),Z2220,Z2220⟩,⟨Z3665,(R Z7823 u44 44),Z3665,Z3665⟩⟩,⟨⟨Z514,(R Z5036 u112 112),Z514,Z514⟩,⟨(R u28 Z1409 28),(R (R Z5685 u100 100) u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2507,(R Z7197 u75 75),Z2507,Z2507⟩,Z3982⟩,⟨⟨(R u7 Z722 7),Z5166,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,(R Z5817 u112 112),Z1773,Z1773⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7395 u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4527 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4809,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1020 u92 92),(R Z5366 u112 112),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2031,Z6833,Z2031,Z2031⟩,⟨Z3500,Z7673,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z344 7),Z4944,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1209,Z5484,Z1209,Z1209⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z7003,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3775,(R Z7845 u44 44),Z3775,Z3775⟩⟩,⟨⟨Z585,Z5074,Z585,Z585⟩,⟨(R (R Z1498 u94 94) u125 125),Z5717,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2589,(R Z7258 u75 75),Z2589,Z2589⟩,(R Z4093 u112 112)⟩,⟨⟨(R u96 Z787 96),(R Z5210 u100 100),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1825,(R Z5853 u115 115),Z1825,Z1825⟩,⟨(R u57 Z3020 57),(R Z7470 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4603 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4853,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u69 69),(R Z5388 u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2083,Z6866,Z2083,Z2083⟩,⟨Z3550,(R Z7723 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z418 65),(R Z4972 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5540 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z7051 u52 52) u75 75),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3826⟩,⟨⟨Z631,Z5094,Z631,Z631⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5753,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124),(R Z7278 u75 75),(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124),(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124)⟩,Z4215⟩,⟨⟨Z887,Z5268,Z887,Z887⟩,⟨Z1909,(R Z6744 u44 44),Z1909,Z1909⟩,⟨Z3317,Z7516,Z3317,Z3317⟩,(R (R Z4703 u115 115) u124 124)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4883 u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1123 u94 94),(R Z5419 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2166,Z6887,Z2166,Z2166⟩,⟨Z3608,Z7790,Z3608,Z3608⟩⟩,⟨⟨Z470,(R Z5010 u124 124),Z470,Z470⟩,⟨(R u28 Z1350 28),(R (R Z5658 u100 100) u115 115),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u63 Z2418 63),(R Z7163 u44 44),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3863⟩,⟨⟨Z679,Z5140,Z679,Z679⟩,⟨Z1712,(R Z5777 u124 124),Z1712,Z1712⟩,⟨Z2825,Z7337,Z2825,Z2825⟩,(R Z4343 u112 112)⟩,⟨⟨Z941,(R Z5294 u112 112),Z941,Z941⟩,⟨(R u46 Z1942 46),Z6766,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3375,(R Z7584 u44 44),Z3375,Z3375⟩,(R Z4756 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4763 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z966 u81 81) u115 115),Z5313,(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6778,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3385,(R Z7603 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z306 7),Z4890,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R Z5443 u100 100),Z1129,Z1129⟩,⟨(R Z2186 u122 122),Z6893,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3620,(R Z7801 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z479,(R Z5016 u115 115),Z479,Z479⟩,⟨(R Z1389 u92 92),(R (R Z5665 u100 100) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7170 u52 52),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3880⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5148,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1743,Z5790,Z1743,Z1743⟩,⟨(R u56 Z2831 56),Z7377,(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4394 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R Z5352 u100 100),Z999,Z999⟩,⟨(R u71 Z2007 71),Z6809,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3447,Z7626,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z332 71),Z4922,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5465,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2237 u75 75),(R Z6957 u52 52),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3708,(R (R Z7828 u44 44) u52 52),Z3708,Z3708⟩⟩,⟨⟨Z547,(R Z5045 u124 124),Z547,Z547⟩,⟨Z1447,(R (R Z5693 u100 100) u115 115),Z1447,Z1447⟩,⟨(R u57 Z2522 57),(R Z7209 u75 75),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z4018⟩,⟨⟨(R u71 Z740 71),(R Z5174 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,Z5824,Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R Z7421 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4561 u112 112)⟩⟩,⟨⟨⟨Z162,(R Z4839 u100 100),Z162,Z162⟩,⟨Z1032,Z5373,Z1032,Z1032⟩,⟨(R u56 Z2038 56),Z6849,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3517,(R Z7678 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z365 71),(R Z4950 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1222 96),(R (R Z5492 u112 112) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u46 Z2300 46),Z7028,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3784,(R (R Z7851 u44 44) u52 52),Z3784,Z3784⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z5080,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u63 Z1569 63),(R Z5727 u115 115),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7263 u52 52) u75 75),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4103 u115 115)⟩,⟨⟨(R u96 Z801 96),(R Z5220 u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1893,Z6715,Z1893,Z1893⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7481 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4634⟩⟩,⟨⟨⟨Z268,(R Z4863 u115 115),Z268,Z268⟩,⟨Z1079,(R Z5395 u124 124),Z1079,Z1079⟩,⟨(R u121 Z2115 121),Z6875,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3570,(R Z7730 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4995 u100 100) u112 112),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u28 Z1302 28),(R Z5559 u112 112),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7093 u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3833⟩,⟨⟨(R Z646 u69 69),(R Z5100 u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u1 Z1672 1),(R Z5759 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7284 u75 75),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4274⟩,⟨⟨(R (R Z911 u66 66) u81 81),(R Z5275 u124 124),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨(R Z1921 u69 69),(R Z6751 u75 75),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z3325,(R Z7548 u44 44),Z3325,Z3325⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4773,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,Z5318,Z970,Z970⟩,⟨(R (R Z1976 u110 110) u118 118),Z6785,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3412,Z7612,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z315 7),Z4904,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5447 u100 100) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2204,(R Z6897 u44 44),Z2204,Z2204⟩,⟨Z3647,(R Z7808 u44 44),Z3647,Z3647⟩⟩,⟨⟨(R Z488 u66 66),Z5023,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u28 Z1396 28),(R Z5672 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7179 u75 75),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3884⟩,⟨⟨(R u7 Z707 7),(R Z5152 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1760 u66 66) u100 100),(R (R Z5797 u112 112) u115 115),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),(R Z7386 u52 52),(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩,(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,(R (R Z5356 u100 100) u112 112),Z1006,Z1006⟩,⟨(R u71 Z2016 71),Z6813,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3471,Z7637,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z336 7),(R Z4930 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5469,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2241 u75 75),Z6976,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3739,Z7834,Z3739,Z3739⟩⟩,⟨⟨(R u28 Z552 28),Z5058,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5703 u100 100) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2556 u81 81) u115 115),(R (R Z7223 u44 44) u75 75),(R (R Z2556 u81 81) u115 115),(R (R Z2556 u81 81) u115 115)⟩,(R Z4031 u115 115)⟩,⟨⟨Z758,(R Z5188 u124 124),Z758,Z758⟩,⟨(R Z1813 u100 100),(R Z5833 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2957 121),(R Z7459 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4582 u124 124)⟩⟩,⟨⟨⟨Z166,(R Z4843 u100 100),Z166,Z166⟩,⟨Z1049,(R Z5377 u115 115),Z1049,Z1049⟩,⟨(R u56 Z2049 56),(R Z6854 u52 52),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3524,(R Z7687 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z369 71),Z4957,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R Z5504 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,(R Z7034 u52 52),Z2336,Z2336⟩,Z3801⟩,⟨⟨Z609,Z5084,Z609,Z609⟩,⟨(R u96 Z1582 96),(R (R Z5733 u112 112) u115 115),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2635 u52 52),(R (R Z7270 u52 52) u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4142 u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z5250 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z6726,Z1898,Z1898⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z7486 u52 52),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩,(R (R Z4655 u112 112) u115 115)⟩⟩,⟨⟨⟨Z287,(R Z4869 u112 112),Z287,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5401 u112 112) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R (R Z6879 u44 44) u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3585,Z7776,Z3585,Z3585⟩⟩,⟨⟨Z456,(R (R Z5000 u100 100) u124 124),Z456,Z456⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5570 u112 112) u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u46 Z2370 46),Z7139,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3841⟩,⟨⟨(R Z651 u69 69),(R Z5130 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1695 65),Z5764,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2761,(R (R (R Z7288 u44 44) u52 52) u75 75),Z2761,Z2761⟩,(R Z4295 u115 115)⟩,⟨⟨(R Z916 u66 66),(R Z5283 u124 124),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u46 Z1926 46),(R Z6758 u75 75),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3351,(R Z7563 u44 44),Z3351,Z3351⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z975 28),(R Z5322 u115 115),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1986 7),(R Z6789 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3425,Z7618,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z320 71),Z4911,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R Z5452 u100 100) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2213 u44 44),(R Z6909 u75 75),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3658,Z7818,Z3658,Z3658⟩⟩,⟨⟨Z499,(R Z5031 u115 115),Z499,Z499⟩,⟨(R u28 Z1403 28),(R (R Z5680 u100 100) u112 112),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2463,(R Z7194 u75 75),Z2463,Z2463⟩,(R Z3947 u112 112)⟩,⟨⟨(R u7 Z716 7),Z5159,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z5805 u124 124),Z1765,Z1765⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z7391,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4806 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1015,(R (R Z5361 u100 100) u124 124),Z1015,Z1015⟩,⟨(R u71 Z2022 71),Z6823,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3491,(R Z7665 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z341 7),(R Z4940 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 Z1195 56),(R Z5479 u124 124),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6987,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3757,(R Z7842 u52 52),Z3757,Z3757⟩⟩,⟨⟨(R u28 Z560 28),Z5069,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5712 u115 115),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7232 u75 75),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4062⟩,⟨⟨(R Z783 u32 32),(R Z5201 u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1817 u115 115),(R (R Z5843 u112 112) u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7466 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4595 u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4849,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1064,(R Z5383 u112 112),Z1064,Z1064⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6859 u44 44),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3545,Z7718,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z389 1),Z4962,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z5530 u100 100) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7047 u75 75),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3808⟩,⟨⟨Z626,Z5091,Z626,Z626⟩,⟨(R u96 Z1640 96),(R Z5741 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),(R Z7275 u75 75),(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩,Z4167⟩,⟨⟨Z879,Z5260,Z879,Z879⟩,⟨Z1903,Z6732,Z1903,Z1903⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7506,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4878 u115 115),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1105,(R Z5408 u115 115),Z1105,Z1105⟩,⟨Z2136,(R Z6884 u75 75),Z2136,Z2136⟩,⟨Z3594,Z7781,Z3594,Z3594⟩⟩,⟨⟨Z464,Z5006,Z464,Z464⟩,⟨(R u28 Z1346 28),(R Z5654 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2409 63),(R Z7154 u44 44),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3860⟩,⟨⟨Z657,(R Z5134 u100 100),Z657,Z657⟩,⟨(R u65 Z1703 65),(R Z5770 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7305 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4330⟩,⟨⟨Z935,(R Z5290 u124 124),Z935,Z935⟩,⟨(R u46 Z1933 46),(R Z6763 u75 75),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3359,(R Z7576 u52 52),Z3359,Z3359⟩,Z4752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4788,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z5329,Z982,Z982⟩,⟨(R u7 Z1993 7),Z6800,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3441,Z7622,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z328 71),(R Z4916 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5457 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2221,(R (R Z6915 u52 52) u75 75),Z2221,Z2221⟩,⟨Z3668,Z7824,Z3668,Z3668⟩⟩,⟨⟨Z515,(R (R Z5037 u112 112) u115 115),Z515,Z515⟩,⟨(R u28 Z1410 28),(R (R Z5687 u100 100) u112 112),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u57 Z2509 57),(R (R Z7198 u44 44) u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3986⟩,⟨⟨(R u7 Z723 7),Z5168,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1776,(R (R Z5818 u112 112) u115 115),Z1776,Z1776⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7396,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4535 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4811 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1021 u92 92),Z5367,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2032,Z6834,Z2032,Z2032⟩,⟨Z3501,(R Z7674 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z361 71),(R Z4945 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1210 96),(R Z5486 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2295,Z7015,Z2295,Z2295⟩,⟨Z3776,(R Z7846 u52 52),Z3776,Z3776⟩⟩,⟨⟨Z587,(R Z5076 u100 100),Z587,Z587⟩,⟨Z1553,(R Z5718 u112 112),Z1553,Z1553⟩,⟨Z2602,(R Z7259 u75 75),Z2602,Z2602⟩,(R Z4094 u112 112)⟩,⟨⟨(R u96 Z790 96),Z5212,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1831,(R (R Z5855 u115 115) u124 124),Z1831,Z1831⟩,⟨(R u57 Z3021 57),(R Z7472 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4857 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z5390 u112 112),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u57 Z2086 57),(R Z6867 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3563,(R Z7725 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z421 65),(R Z4977 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z5543,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7062,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3827⟩,⟨⟨Z632,(R Z5095 u112 112),Z632,Z632⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5754 u112 112),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R Z7279 u44 44) u75 75),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,(R Z4246 u124 124)⟩,⟨⟨Z901,Z5269,Z901,Z901⟩,⟨Z1911,(R Z6746 u52 52),Z1911,Z1911⟩,⟨Z3318,(R Z7518 u44 44),Z3318,Z3318⟩,(R Z4714 u124 124)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4884 u112 112) u115 115),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5421,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2171,Z6888,Z2171,Z2171⟩,⟨Z3609,(R Z7791 u44 44),Z3609,Z3609⟩⟩,⟨⟨Z472,Z5012,Z472,Z472⟩,⟨Z1358,(R Z5659 u100 100),Z1358,Z1358⟩,⟨(R u63 Z2420 63),(R Z7165 u52 52),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3864⟩,⟨⟨Z680,(R Z5141 u112 112),Z680,Z680⟩,⟨Z1723,(R Z5779 u115 115),Z1723,Z1723⟩,⟨(R u56 Z2826 56),Z7347,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4346⟩,⟨⟨Z942,(R (R Z5296 u112 112) u124 124),Z942,Z942⟩,⟨Z1951,Z6770,Z1951,Z1951⟩,⟨Z3376,(R Z7586 u52 52),Z3376,Z3376⟩,Z4758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z967 u81 81) u115 115),(R Z5315 u100 100),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨(R Z1973 u118 118),Z6779,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3386,Z7605,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z309 7),(R Z4892 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R Z5444 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6894,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3642,Z7803,Z3642,Z3642⟩⟩,⟨⟨Z482,Z5017,Z482,Z482⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5666 u100 100),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R Z2449 u112 112),(R Z7172 u52 52),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3881⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5149,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1744,(R Z5791 u115 115),Z1744,Z1744⟩,⟨(R u56 Z2832 56),Z7383,(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4794 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1000,(R Z5353 u100 100),Z1000,Z1000⟩,⟨(R u71 Z2010 71),Z6810,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3449,(R Z7627 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4926,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1171 71),(R Z5466 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2238 u75 75),Z6963,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3716,(R Z7829 u44 44),Z3716,Z3716⟩⟩,⟨⟨Z548,(R Z5047 u115 115),Z548,Z548⟩,⟨Z1461,(R (R Z5696 u100 100) u124 124),Z1461,Z1461⟩,⟨(R u121 Z2538 121),(R Z7220 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4022 u112 112)⟩,⟨⟨(R u71 Z745 71),(R (R Z5176 u112 112) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,(R Z5826 u124 124),Z1790,Z1790⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7428,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4562 u112 112)⟩⟩,⟨⟨⟨Z163,(R Z4840 u100 100),Z163,Z163⟩,⟨Z1044,Z5374,Z1044,Z1044⟩,⟨(R u56 Z2042 56),Z6850,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3519,(R Z7680 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z366 71),(R Z4954 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1225 96),(R Z5497 u124 124),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u46 Z2304 46),(R Z7029 u52 52),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3786,(R Z7852 u52 52),Z3786,Z3786⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z5081 u112 112),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R Z1574 u32 32),Z5728,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7265 u75 75),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,(R Z4114 u124 124)⟩,⟨⟨(R Z806 u112 112),Z5225,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1894,Z6716,Z1894,Z1894⟩,⟨(R u57 Z3032 57),(R Z7483 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4642 u124 124)⟩⟩,⟨⟨⟨Z269,Z4864,Z269,Z269⟩,⟨Z1082,(R Z5397 u112 112),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R Z6876 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3581,(R Z7732 u52 52),Z3581,Z3581⟩⟩,⟨⟨Z440,(R Z4996 u100 100),Z440,Z440⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5564 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7101,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3835⟩,⟨⟨(R Z647 u69 69),(R Z5127 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1689 65),(R Z5761 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7285 u52 52) u75 75),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4278⟩,⟨⟨(R (R Z913 u66 66) u81 81),Z5277,(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨(R Z1923 u69 69),(R Z6755 u75 75),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z3326,(R Z7557 u44 44),Z3326,Z3326⟩,(R Z4739 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4774,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,Z5319,Z971,Z971⟩,⟨Z1977,Z6786,Z1977,Z1977⟩,⟨Z3413,Z7613,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z316 7),Z4905,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z5448 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z6898,Z2207,Z2207⟩,⟨Z3649,(R Z7810 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R Z490 u66 66),(R Z5027 u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u28 Z1397 28),(R (R Z5673 u100 100) u112 112),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2453 u127 127),(R Z7181 u75 75),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3885⟩,⟨⟨(R u7 Z710 7),Z5153,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1761 u66 66) u100 100),(R (R Z5800 u112 112) u124 124),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),Z7387,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩,(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4801 u100 100),Z88,Z88⟩,⟨Z1008,(R Z5357 u100 100),Z1008,Z1008⟩,⟨(R u71 Z2018 71),(R Z6814 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3472,(R Z7639 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z337 7),Z4933,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,(R Z5471 u124 124),Z1177,Z1177⟩,⟨Z2272,(R Z6978 u44 44),Z2272,Z2272⟩,⟨Z3742,(R Z7835 u52 52),Z3742,Z3742⟩⟩,⟨⟨(R u28 Z554 28),Z5063,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1485,Z5709,Z1485,Z1485⟩,⟨Z2560,(R Z7224 u75 75),Z2560,Z2560⟩,(R Z4042 u124 124)⟩,⟨⟨(R Z779 u32 32),Z5197,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5838 u112 112) u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u121 Z2961 121),Z7461,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4590⟩⟩,⟨⟨⟨Z184,(R (R Z4844 u100 100) u115 115),Z184,Z184⟩,⟨Z1051,Z5378,Z1051,Z1051⟩,⟨Z2052,Z6855,Z2052,Z2052⟩,⟨Z3528,Z7699,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z370 71),Z4958,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5522 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7036 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3803⟩,⟨⟨Z620,(R Z5086 u124 124),Z620,Z620⟩,⟨(R u96 Z1584 96),(R Z5734 u112 112),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2637 u52 52),(R Z7272 u75 75),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4150⟩,⟨⟨Z864,(R (R Z5251 u100 100) u112 112),Z864,Z864⟩,⟨Z1899,(R Z6727 u44 44),Z1899,Z1899⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7488 u52 52),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4658 u112 112)⟩⟩,⟨⟨⟨Z288,Z4870,Z288,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5403 u115 115),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),(R Z6880 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3586,Z7777,Z3586,Z3586⟩⟩,⟨⟨Z459,Z5002,Z459,Z459⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5575 u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2401,(R Z7143 u52 52),Z2401,Z2401⟩,Z3854⟩,⟨⟨Z652,(R (R Z5131 u100 100) u112 112),Z652,Z652⟩,⟨(R u65 Z1698 65),(R Z5766 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2764,(R (R Z7290 u52 52) u75 75),Z2764,Z2764⟩,Z4298⟩,⟨⟨Z917,(R Z5285 u112 112),Z917,Z917⟩,⟨Z1928,(R Z6759 u75 75),Z1928,Z1928⟩,⟨Z3353,(R Z7564 u52 52),Z3353,Z3353⟩,(R Z4746 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4782 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,Z5323,Z976,Z976⟩,⟨(R u7 Z1987 7),(R Z6791 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3427,(R Z7619 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z321 71),Z4913,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5454,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2216,(R Z6910 u75 75),Z2216,Z2216⟩,⟨Z3661,Z7820,Z3661,Z3661⟩⟩,⟨⟨Z500,Z5032,Z500,Z500⟩,⟨(R u28 Z1404 28),(R (R Z5682 u100 100) u115 115),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u46 Z2469 46),(R Z7195 u75 75),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3974⟩,⟨⟨(R u7 Z719 7),(R Z5163 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1768,(R Z5807 u115 115),Z1768,Z1768⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z7392 u44 44),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4807,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1017 u92 92),Z5363,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2023 71),Z6824,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3495,Z7667,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z342 7),Z4941,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1198 56),(R Z5481 u112 112),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6988 u44 44),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3762,(R Z7843 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R u28 Z563 28),(R Z5071 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5713,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7241 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4082⟩,⟨⟨(R Z784 u32 32),Z5202,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1819,(R (R (R Z5845 u112 112) u115 115) u124 124),Z1819,Z1819⟩,⟨Z3018,Z7468,Z3018,Z3018⟩,(R Z4601 u115 115)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4851,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R (R Z1070 u69 69) u81 81),Z5384,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6861 u52 52),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3546,(R Z7721 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z392 1),(R Z4964 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5534,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2347 u125 125),(R Z7048 u75 75),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3809⟩,⟨⟨Z628,Z5092,Z628,Z628⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5745 u115 115) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R (R Z2715 u100 100) u115 115) u120 120),(R (R Z7276 u52 52) u75 75),(R (R (R Z2715 u100 100) u115 115) u120 120),(R (R (R Z2715 u100 100) u115 115) u120 120)⟩,(R Z4182 u124 124)⟩,⟨⟨Z882,(R Z5261 u112 112),Z882,Z882⟩,⟨Z1905,Z6733,Z1905,Z1905⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7508 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4695 u115 115)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4879,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1108,(R (R Z5410 u115 115) u124 124),Z1108,Z1108⟩,⟨(R u46 Z2154 46),Z6885,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3596,(R Z7787 u44 44),Z3596,Z3596⟩⟩,⟨⟨Z467,(R Z5007 u115 115),Z467,Z467⟩,⟨(R u28 Z1347 28),(R Z5655 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u63 Z2413 63),(R Z7156 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3861⟩,⟨⟨Z663,(R (R Z5136 u100 100) u124 124),Z663,Z663⟩,⟨(R u65 Z1704 65),(R (R Z5772 u112 112) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7314,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4334⟩,⟨⟨Z938,(R Z5292 u112 112),Z938,Z938⟩,⟨(R u46 Z1935 46),Z6764,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3372,Z7582,Z3372,Z3372⟩,Z4753⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4789,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u28 Z984 28),Z5330,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1995 7),Z6801,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3443,(R Z7623 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z329 71),Z4917,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),Z5458,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2223,Z6926,Z2223,Z2223⟩,⟨Z3670,(R Z7825 u52 52),Z3670,Z3670⟩⟩,⟨⟨Z518,(R Z5038 u112 112),Z518,Z518⟩,⟨(R u28 Z1414 28),(R (R (R Z5688 u100 100) u112 112) u115 115),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u57 Z2512 57),(R (R Z7200 u52 52) u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3990⟩,⟨⟨(R u7 Z725 7),(R Z5170 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1777,(R Z5819 u112 112),Z1777,Z1777⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7405,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4546 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4814 u100 100),Z141,Z141⟩,⟨(R Z1022 u92 92),(R Z5368 u115 115),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u56 Z2033 56),(R Z6835 u44 44),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3503,Z7675,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z362 71),Z4946,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1213 96),(R Z5488 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u46 Z2296 46),(R Z7018 u44 44),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3778,(R Z7848 u52 52),Z3778,Z3778⟩⟩,⟨⟨Z590,Z5077,Z590,Z590⟩,⟨Z1565,(R Z5720 u115 115),Z1565,Z1565⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7260 u75 75),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,(R Z4095 u112 112)⟩,⟨⟨Z795,Z5214,Z795,Z795⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5858 u124 124),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z3022 57),Z7474,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1075 u69 69) u81 81),Z5391,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u57 Z2095 57),Z6869,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3564,(R Z7727 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z422 65),(R Z4991 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u81 81),(R Z5544 u112 112),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7076,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3828⟩,⟨⟨Z635,Z5096,Z635,Z635⟩,⟨Z1659,Z5755,Z1659,Z1659⟩,⟨Z2719,(R (R Z7281 u52 52) u75 75),Z2719,Z2719⟩,Z4254⟩,⟨⟨Z903,(R Z5270 u112 112),Z903,Z903⟩,⟨Z1914,(R Z6748 u75 75),Z1914,Z1914⟩,⟨Z3319,(R Z7520 u52 52),Z3319,Z3319⟩,Z4733⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4885 u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5424 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2177,Z6889,Z2177,Z2177⟩,⟨Z3610,(R (R Z7792 u44 44) u52 52),Z3610,Z3610⟩⟩,⟨⟨Z473,Z5013,Z473,Z473⟩,⟨Z1378,(R (R Z5661 u100 100) u124 124),Z1378,Z1378⟩,⟨Z2423,(R Z7167 u44 44),Z2423,Z2423⟩,Z3866⟩,⟨⟨Z683,Z5142,Z683,Z683⟩,⟨Z1724,(R (R Z5781 u115 115) u124 124),Z1724,Z1724⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7364,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z4350 u115 115)⟩,⟨⟨Z943,(R Z5301 u124 124),Z943,Z943⟩,⟨Z1954,Z6773,Z1954,Z1954⟩,⟨Z3378,Z7599,Z3378,Z3378⟩,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4766 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u115 115),Z5316,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6780,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3388,Z7606,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4896 u115 115) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),(R Z5445 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6895,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3644,(R Z7806 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z485,(R Z5019 u124 124),Z485,Z485⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z5667 u100 100) u115 115),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7173 u75 75),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3882⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5150 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1746,(R Z5794 u124 124),Z1746,Z1746⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7384 u44 44),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1002,(R Z5354 u100 100),Z1002,Z1002⟩,⟨(R u71 Z2012 71),Z6811,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3469,(R (R Z7628 u44 44) u52 52),Z3469,Z3469⟩⟩,⟨⟨Z334,Z4927,Z334,Z334⟩,⟨(R u71 Z1172 71),Z5467,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2239 u75 75),Z6965,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3722,(R Z7830 u52 52),Z3722,Z3722⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z5049 u115 115) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5698 u100 100) u115 115),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z7221 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4026⟩,⟨⟨(R u71 Z746 71),(R Z5181 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R Z5828 u115 115),Z1791,Z1791⟩,⟨(R u121 Z2955 121),Z7438,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4563 u112 112)⟩⟩,⟨⟨⟨Z164,(R Z4841 u100 100),Z164,Z164⟩,⟨Z1046,(R Z5375 u112 112),Z1046,Z1046⟩,⟨(R u56 Z2044 56),Z6851,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3521,(R Z7682 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z367 71),Z4955,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1231 u120 120),(R Z5499 u115 115),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2310,(R Z7031 u44 44),Z2310,Z2310⟩,Z3787⟩,⟨⟨(R Z598 u92 92),Z5082,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 Z1580 96),(R Z5730 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2632,(R Z7266 u75 75),Z2632,Z2632⟩,Z4126⟩,⟨⟨(R u1 Z814 1),(R Z5228 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,Z6723,Z1895,Z1895⟩,⟨(R u57 Z3034 57),(R (R Z7484 u44 44) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4650 u112 112)⟩⟩,⟨⟨⟨Z270,(R Z4866 u124 124),Z270,Z270⟩,⟨Z1088,(R (R Z5398 u112 112) u115 115),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6877,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3582,Z7769,Z3582,Z3582⟩⟩,⟨⟨Z452,(R (R Z4997 u100 100) u115 115),Z452,Z452⟩,⟨Z1322,(R Z5566 u112 112),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7105 u52 52),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3837⟩,⟨⟨(R Z649 u69 69),(R Z5128 u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u65 Z1692 65),Z5762,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7286 u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4282⟩,⟨⟨(R (R Z914 u66 66) u81 81),(R Z5278 u112 112),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨Z1924,(R Z6756 u75 75),Z1924,Z1924⟩,⟨Z3328,(R Z7559 u52 52),Z3328,Z3328⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z972 28),(R Z5320 u112 112),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1981 7),Z6787,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3422,Z7615,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z317 7),Z4906,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z5449 u100 100) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2210 u44 44),(R Z6899 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3651,(R (R Z7813 u44 44) u52 52),Z3651,Z3651⟩⟩,⟨⟨(R Z491 u66 66),(R Z5029 u112 112),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u28 Z1398 28),(R Z5674 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u46 Z2456 46),(R Z7182 u75 75),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3886⟩,⟨⟨(R u7 Z713 7),(R Z5155 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z5802 u115 115),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R (R Z2874 u115 115) u120 120),(R Z7388 u44 44),(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4802,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1009,(R (R Z5358 u100 100) u115 115),Z1009,Z1009⟩,⟨(R u71 Z2019 71),(R Z6816 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3473,(R Z7641 u52 52),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z339 7),(R Z4935 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5473,Z1182,Z1182⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z6980 u52 52),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3754,(R (R Z7838 u44 44) u52 52),Z3754,Z3754⟩⟩,⟨⟨Z557,Z5064,Z557,Z557⟩,⟨Z1487,(R Z5710 u112 112),Z1487,Z1487⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7225 u52 52) u75 75),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4050⟩,⟨⟨Z780,Z5198,Z780,Z780⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5839 u112 112),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u121 Z2962 121),Z7463,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4593 u112 112)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4845 u100 100),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1053,(R Z5380 u124 124),Z1053,Z1053⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6857,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3530,Z7712,Z3530,Z3530⟩⟩,⟨⟨Z386,(R Z4959 u112 112),Z386,Z386⟩,⟨(R u57 Z1248 57),(R Z5524 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7038 u75 75),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3805⟩,⟨⟨Z621,Z5088,Z621,Z621⟩,⟨(R u96 Z1585 96),(R (R Z5736 u112 112) u124 124),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2638 u52 52),(R Z7273 u75 75),(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4162 u112 112)⟩,⟨⟨Z875,(R Z5254 u100 100),Z875,Z875⟩,⟨Z1900,(R Z6729 u52 52),Z1900,Z1900⟩,⟨(R u63 Z3231 63),Z7495,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z4666 u112 112) u124 124)⟩⟩,⟨⟨⟨Z289,(R Z4874 u124 124),Z289,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),Z5404,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z6881 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3589,(R Z7778 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z461,Z5004,Z461,Z461⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5579 u115 115) u124 124),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2404 63),Z7146,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3858⟩,⟨⟨Z653,(R Z5132 u100 100),Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z5768 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7292 u52 52) u75 75),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4306 u124 124)⟩,⟨⟨Z924,(R Z5287 u115 115),Z924,Z924⟩,⟨(R u46 Z1929 46),(R (R Z6760 u44 44) u75 75),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3355,(R Z7566 u52 52),Z3355,Z3355⟩,(R Z4749 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z978 28),(R Z5325 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1990 7),Z6793,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3428,Z7620,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z322 71),(R Z4914 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5455,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2217,(R Z6911 u75 75),Z2217,Z2217⟩,⟨Z3663,(R Z7821 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z503,(R Z5034 u124 124),Z503,Z503⟩,⟨(R u28 Z1408 28),(R Z5683 u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7196 u75 75),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3978⟩,⟨⟨(R u7 Z720 7),(R Z5165 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1771,(R (R Z5809 u115 115) u124 124),Z1771,Z1771⟩,⟨(R u56 Z2888 56),(R (R Z7393 u44 44) u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4525 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4808 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1018 u92 92),Z5365,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2030,(R Z6827 u52 52),Z2030,Z2030⟩,⟨Z3498,(R Z7671 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z343 7),Z4942,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u32 32),Z5482,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z6990 u52 52),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3763,(R (R Z7844 u44 44) u52 52),Z3763,Z3763⟩⟩,⟨⟨Z583,Z5073,Z583,Z583⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5715 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7242 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4086⟩,⟨⟨Z785,(R Z5206 u124 124),Z785,Z785⟩,⟨Z1822,(R (R Z5848 u112 112) u124 124),Z1822,Z1822⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7469,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4602 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4852 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1072 u69 69) u81 81),Z5386,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6865 u44 44),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3547,Z7722,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z398 1),(R Z4967 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R Z5535 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z7049 u44 44) u75 75),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3823⟩,⟨⟨Z629,Z5093,Z629,Z629⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5748 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R (R Z2716 u100 100) u115 115) u124 124),(R Z7277 u75 75),(R (R (R Z2716 u100 100) u115 115) u124 124),(R (R (R Z2716 u100 100) u115 115) u124 124)⟩,Z4213⟩,⟨⟨Z885,(R Z5266 u124 124),Z885,Z885⟩,⟨Z1908,Z6743,Z1908,Z1908⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7510 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R (R Z4702 u115 115) u124 124)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4881 u124 124),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1114,(R Z5413 u124 124),Z1114,Z1114⟩,⟨(R (R Z2160 u44 44) u58 58),Z6886,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3606,(R Z7789 u52 52),Z3606,Z3606⟩⟩,⟨⟨Z469,Z5008,Z469,Z469⟩,⟨(R u28 Z1349 28),(R (R Z5656 u100 100) u112 112),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u63 Z2415 63),Z7158,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3862⟩,⟨⟨(R u46 Z667 46),Z5138,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1706,Z5775,Z1706,Z1706⟩,⟨(R Z2771 u125 125),Z7326,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4342 u112 112)⟩,⟨⟨Z940,(R (R Z5293 u112 112) u115 115),Z940,Z940⟩,⟨Z1937,Z6765,Z1937,Z1937⟩,⟨Z3373,Z7583,Z3373,Z3373⟩,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4791,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z987 28),(R Z5333 u112 112),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1996 7),(R Z6802 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3445,Z7624,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z330 71),(R Z4919 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5460,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2232,Z6940,Z2232,Z2232⟩,⟨Z3691,Z7826,Z3691,Z3691⟩⟩,⟨⟨Z519,(R (R Z5040 u112 112) u124 124),Z519,Z519⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5689 u100 100) u112 112),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u57 Z2518 57),(R Z7203 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4002 u100 100)⟩,⟨⟨(R u71 Z733 71),(R Z5172 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1782,(R (R Z5821 u112 112) u124 124),Z1782,Z1782⟩,⟨(R u57 Z2939 57),(R Z7409 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4557⟩⟩,⟨⟨⟨Z156,(R Z4824 u124 124),Z156,Z156⟩,⟨Z1023,Z5369,Z1023,Z1023⟩,⟨Z2035,(R Z6837 u52 52),Z2035,Z2035⟩,⟨Z3505,(R Z7676 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z363 71),(R Z4947 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1219 96),(R (R Z5489 u112 112) u115 115),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u46 Z2297 46),(R Z7023 u44 44),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3780,(R (R Z7849 u44 44) u52 52),Z3780,Z3780⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z5078,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u63 Z1566 63),(R Z5723 u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7261 u44 44) u75 75),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z4098⟩,⟨⟨(R u96 Z796 96),(R Z5215 u112 112),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5864 u115 115) u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7477 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4629 u115 115)⟩⟩,⟨⟨⟨Z247,(R Z4861 u112 112),Z247,Z247⟩,⟨Z1076,(R Z5392 u115 115),Z1076,Z1076⟩,⟨(R u57 Z2100 57),(R Z6872 u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3566,(R (R Z7728 u44 44) u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z430 65),(R Z4992 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z5545,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7080 u52 52),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3829⟩,⟨⟨Z641,(R Z5097 u115 115),Z641,Z641⟩,⟨(R u1 Z1663 1),(R Z5756 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R Z7282 u75 75),Z2735,Z2735⟩,Z4258⟩,⟨⟨Z905,Z5271,Z905,Z905⟩,⟨(R Z1919 u69 69),(R Z6749 u75 75),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3321,Z7533,Z3321,Z3321⟩,Z4734⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4887 u112 112) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5427,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6890,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3611,(R Z7794 u52 52),Z3611,Z3611⟩⟩,⟨⟨Z476,(R Z5014 u112 112),Z476,Z476⟩,⟨Z1385,(R Z5663 u100 100),Z1385,Z1385⟩,⟨Z2438,(R (R Z7168 u44 44) u52 52),Z2438,Z2438⟩,Z3868⟩,⟨⟨Z689,Z5144,Z689,Z689⟩,⟨Z1726,(R Z5784 u124 124),Z1726,Z1726⟩,⟨(R u56 Z2829 56),Z7367,(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4362 u124 124)⟩,⟨⟨Z948,(R Z5303 u115 115),Z948,Z948⟩,⟨Z1957,Z6774,Z1957,Z1957⟩,⟨Z3382,Z7600,Z3382,Z3382⟩,(R Z4761 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34000 ok34000)
