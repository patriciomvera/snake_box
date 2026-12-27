import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s29325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 125905692565667) (lf 9150449837458353291292) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883331) (lf 119852807815226) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755045) (lf 828747002958528520) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 221195) (lf 98965106884660) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 9371765739143089799212) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 8412724209487914467392) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 675616917301673996) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 123154362794056) (lf 1204243) (lf 1204243)) (node (lf 819754100241744018) (lf 864790088797077556) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16577650839) (lf 1144034160575987796) (lf 16577650839) (lf 16577650839)) (node (lf 3277079) (lf 828753600833699860) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186389) (lf 1117018059967332363) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823350956091) (lf 1026920777309962294) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245099679) (lf 134702523777060) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408201) (lf 936849887898239002) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335429) (lf 85765799510027) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 9371864809538799108124) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874311) (lf 139646433132602) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016101) (lf 8191147077034557440008) (lf 16712016101) (lf 16712016101))) (node (node (lf 112710479093893) (lf 1144013269854748683) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580074636) (lf 8265006130714777223212) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 1144026463994478664) (lf 1712209) (lf 1712209)) (node (lf 206716307161192) (lf 8191102043237306908684) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3557007381) (lf 1035940071326973963) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424645268) (lf 8486367063997741006900) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224275482) (lf 9150611998930776129622) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162407) (lf 1044936278552674324) (lf 3162407) (lf 3162407))) (node (node (lf 778271) (lf 8264916049926136627228) (lf 778271) (lf 778271)) (node (lf 864796144030826654) (lf 981884780365283382) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321425) (lf 16443179118) (lf 15101321425) (lf 15101321425)) (node (lf 3391829) (lf 936849888703545382) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 1116978477548142603) (lf 1409392645) (lf 1409392645)) (node (lf 15637733513) (lf 8486511165991677591580) (lf 15637733513) (lf 15637733513)) (node (lf 120410282221763) (lf 105558754000960) (lf 120410282221763) (lf 120410282221763)) (node (lf 1900752) (lf 8191237149027105013768) (lf 1900752) (lf 1900752))) (node (node (lf 1187975) (lf 112155286781963) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 8412634126500250615852) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1035951066443415624) (lf 1728595) (lf 1728595)) (node (lf 17114775774) (lf 7453340366678639755276) (lf 17114775774) (lf 17114775774))) (node (node (lf 47832447049751) (lf 139646433132555) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 9150503893848021368884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 9371981940512506298464) (lf 14832853149) (lf 14832853149)) (node (lf 3375413) (lf 828753600967917590) (lf 3375413) (lf 3375413))) (node (node (lf 532509) (lf 9150395794262824747036) (lf 532509) (lf 532509)) (node (lf 1597507) (lf 1144014369366638646) (lf 1597507) (lf 1597507)) (node (lf 6778806341) (lf 6272523563778688778248) (lf 6778806341) (lf 6778806341)) (node (lf 3318163) (lf 891813893100847152) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 1008900880973791243) (lf 1105927) (lf 1105927)) (node (lf 1044936280432214152) (lf 8264952087519248678956) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5436448781) (lf 963875879145603136) (lf 5436448781) (lf 5436448781)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635))) (node (node (lf 139277) (lf 105558753935371) (lf 139277) (lf 139277)) (node (lf 12953460881) (lf 9371927868729675431980) (lf 12953460881) (lf 12953460881)) (node (lf 186922681532436) (lf 8412697194487219961932) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227913) (lf 7305586274501646270484) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 1117012562409111563) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1116998273120780468) (lf 9371927873127721943092) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 69825364418591) (lf 134702523580428) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244351) (lf 7674737329858134196246) (lf 3244351) (lf 3244351))) (node (node (lf 11208532131) (lf 918820090991296540) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 9371972910223507357750) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 8191020976244990836744) (lf 57731273252903) (lf 57731273252903)) (node (lf 3285391) (lf 936859785516154954) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 963856087936204828) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 139646433034298) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621353597059760200) (lf 828752500516749320) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1269899) (lf 981883680853491723) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 94563637608492) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8486529200181396406336) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 828747003226963980) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570256915) (lf 125353654517832) (lf 5570256915) (lf 5570256915)) (node (lf 169328347856916) (lf 981883680853540916) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711950551) (lf 1144037459110920276) (lf 16711950551) (lf 16711950551)) (node (lf 3244315) (lf 7674593213570546450452) (lf 3244315) (lf 3244315))) (node (node (lf 103914386137229) (lf 1117019159478976523) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823216705583) (lf 7527136373262611120182) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699579551) (lf 1103490771497566246) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195211) (lf 828755800930730020) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 918820095219302428) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 1035913683047972892) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 1026940568519524410) (lf 44535120437257) (lf 44535120437257)) (node (lf 1851562) (lf 909828288926007304) (lf 1851562) (lf 1851562))) (node (node (lf 7526974222789667537028) (lf 100064618414134) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 918828887084433452) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 126450682986568) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130745) (lf 7010528436916257636364) (lf 16712130745) (lf 16712130745))) (node (node (lf 46732801187861) (lf 119855827861588) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161687) (lf 98961684234292) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610379350219) (lf 8486511200076538052698) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 7453367392674450538516) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 9371720694350722990108) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588483047582) (lf 1144014369366540342) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913040483) (lf 1103503967650562116) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 7231979452087373643814) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 819749693805658123) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 9150611967044938924060) (lf 12416491657) (lf 12416491657)) (node (lf 13893198019) (lf 1026926274868215872) (lf 13893198019) (lf 13893198019)) (node (lf 15570960560) (lf 8191246156226359771144) (lf 15570960560) (lf 15570960560))) (node (node (lf 1302667) (lf 119852807700491) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 963864884029325356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151123) (lf 1117018059967332424) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 8191246158425383026700) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 1008923970718318603) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 1008905279020630068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008927827197264028) (lf 9372063008604333998182) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3506485) (lf 7305703369191469744150) (lf 3506485) (lf 3506485))) (node (node (lf 6510092317) (lf 819740898920677404) (lf 6510092317) (lf 6510092317)) (node (lf 5570617411) (lf 9150548930943806783542) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 5534689829625983565832) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440993) (lf 891817192172601406) (lf 3440993) (lf 3440993)))) (node (node (node (lf 581639) (lf 1035922479140667403) (lf 581639) (lf 581639)) (node (lf 10994520702000933650442) (lf 9371756731943835041836) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082829) (lf 1035933474257272896) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 1026926274868150283) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 9371972904725949218860) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 8486511192379956658252) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195149) (lf 8559964871516177481748) (lf 3195149) (lf 3195149))) (node (node (lf 120407194837147) (lf 1026943867054456839) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 9371954894725486215220) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658223678075989245982) (lf 1103478675661520916) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408193) (lf 8560289131788860375062) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 1008892084880883740) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 105557948629050) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 6051207670890045292552) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359091) (lf 8560172060188781084734) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548875) (lf 3506559) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 1035913683047874588) (lf 125905692565637) (lf 125905692565637)) (node (lf 963883583311200390) (lf 1008918473160097850) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257893) (lf 7674593206973476683784) (lf 15638257893) (lf 15638257893))) (node (node (lf 42334217805837) (lf 1008905281906409524) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059277) (lf 1035922479140782124) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731143) (lf 9371981922920320254016) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 7453178237092054122508) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 139647037456456) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 1144013269854797876) (lf 99517816152213) (lf 99517816152213)) (node (lf 2031830) (lf 1117019159478976596) (lf 2031830) (lf 2031830)) (node (lf 3391773) (lf 828759098391920660) (lf 3391773) (lf 3391773))) (node (node (lf 990895282651873428) (lf 6641602571436743295004) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 96114251522628260181950494) (lf 8265006136212335362102) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9371954918371161129118) (lf 1103489672657010736) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3342667) (lf 7231979450987862016036) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 963856087935844363) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 8265105201110486532124) (lf 12416508069) (lf 12416508069)) (node (lf 12101532530700077023240) (lf 1117015860944044090) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 827437) (lf 101164197462024) (lf 827437) (lf 827437))) (node (node (lf 253969) (lf 1008906378532012043) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1026915279751938092) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 1026938369496236104) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007229) (lf 828759097855049740) (lf 2007229) (lf 2007229))) (node (node (lf 85771907383428) (lf 123151745449995) (lf 85771907383428) (lf 85771907383428)) (node (lf 11437512784544503578646) (lf 1035926877187407924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 9371972930014716657754) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 7674737328758622568468) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 810733699665920028) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028272) (lf 8265060179407863906358) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 1103509465343000646) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 936839989340799014) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 94562832187399) (lf 11074084997) (lf 11074084997)) (node (lf 15637881009) (lf 6715425585324827770924) (lf 15637881009) (lf 15637881009)) (node (lf 1679437) (lf 918839882737614912) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 8560226073697495678984) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 126450682773515) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 1035922479140995116) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 1144050653250650184) (lf 14430134419) (lf 14430134419)) (node (lf 3285391) (lf 909804097925365772) (lf 3285391) (lf 3285391))) (node (node (lf 7896026205551422750854) (lf 1117010364392734806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136901614297269) (lf 1144013269855010868) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701915) (lf 1103478674856214536) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 936849887629803542) (lf 3424567) (lf 3424567))) (node (node (lf 10625756967207314882576) (lf 8043600157037493141532) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 14161584323) (lf 9150566945342316298294) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 6272559592575707807752) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391845) (lf 936856486981271620) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 98959939239947) (lf 1630343) (lf 1630343)) (node (lf 783720904639398026) (lf 7527091331768779194412) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724033677) (lf 8265105220901695832128) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007221) (lf 8191020978444014092300) (lf 2007221) (lf 2007221))) (node (node (lf 5436219409) (lf 1116998268757737483) (lf 5436219409) (lf 5436219409)) (node (lf 3691405347) (lf 7084369478396991160372) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672278) (lf 9150611993433217990732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326221) (lf 7010456383720266088468) (lf 3326221) (lf 3326221))) (node (node (lf 981871590655615114) (lf 1035951066443415563) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953559213) (lf 9150620987438333214772) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195679) (lf 1103473178237517846) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195205) (lf 7305676349792728727578) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 1144000075715264540) (lf 1351717) (lf 1351717)) (node (lf 125358017388738) (lf 981890277923356730) (lf 125358017388738) (lf 125358017388738)) (node (lf 135805189808295) (lf 828744803935240200) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539315) (lf 8560289153779092930622) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704900767711243) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 8265060165114212745244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466157489704943750) (lf 119852807913530) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908967) (lf 6494019600652427411464) (lf 1908967) (lf 1908967))) (node (node (lf 81000834017453136398098442) (lf 1035926877187244043) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 846773498580123812) (lf 7527136367765052981292) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966989007) (lf 1008918473160097864) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 828752500785184780) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 981896874993221643) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 7896071253637961613364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909905947) (lf 8486484176279750525014) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277089) (lf 855785094202769428) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 774704902646890524) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 9371810780636921724982) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510338129) (lf 134703329247300) (lf 6510338129) (lf 6510338129)) (node (lf 3244369) (lf 855785095410728998) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 1026906483658555403) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 8486484144393913319452) (lf 11879637129) (lf 11879637129)) (node (lf 12175202411205714526218) (lf 1117019159478976570) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1648378493358686254) (lf 8191210127429340741640) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 647199) (lf 1116992771199516683) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 918828887621337132) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 1026940568519524424) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438225983) (lf 936849886958714892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 98966516703364) (lf 126450682986507) (lf 98966516703364) (lf 98966516703364)) (node (lf 105015777091735) (lf 8043699249423435006004) (lf 105015777091735) (lf 105015777091735)) (node (lf 990912328639266970) (lf 8486529217773582450784) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211569) (lf 8560226080294565445652) (lf 3211569) (lf 3211569))) (node (node (lf 14966841503) (lf 8043591149838238384156) (lf 14966841503) (lf 14966841503)) (node (lf 106115624304824) (lf 981884780365381686) (lf 106115624304824) (lf 106115624304824)) (node (lf 1859747) (lf 5460866824533992112136) (lf 1859747) (lf 1859747)) (node (lf 3539291) (lf 891813892698193962) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221601413) (lf 94563637493771) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432230564) (lf 7527082324569524437036) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 42336231399437) (lf 8412634137495366893632) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 5534689831825006821388) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 105562176553024) (lf 1695919) (lf 1695919)) (node (lf 1450157) (lf 9150548925446248644652) (lf 1450157) (lf 1450157)) (node (lf 186922681647172) (lf 1144026463994544204) (lf 186922681647172) (lf 186922681647172)) (node (lf 3514795) (lf 6124994653782087483412) (lf 3514795) (lf 3514795))) (node (node (lf 172041) (lf 1008926169741606923) (lf 172041) (lf 172041)) (node (lf 12953526453) (lf 9371909858729212428340) (lf 12953526453) (lf 12953526453)) (node (lf 52232909938767) (lf 1103503963624030216) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440955) (lf 7305793441184017317910) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 9150404801462079504412) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 9150593966940080570422) (lf 15235342531) (lf 15235342531)) (node (lf 1099005867796758692) (lf 7231790284410349322248) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3342697) (lf 936857586492899398) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9731907717) (lf 98960878764043) (lf 9731907717) (lf 9731907717)) (node (lf 3288703019) (lf 8264961094718503436332) (lf 3288703019) (lf 3288703019)) (node (lf 990906280989769868) (lf 8265123235300205346880) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147479) (lf 6272568601973985820684) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 117653516124167) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 8043600170231632674868) (lf 12148170915) (lf 12148170915)) (node (lf 14967038151) (lf 1144031961552699476) (lf 14967038151) (lf 14967038151)) (node (lf 3260687) (lf 6493992585651732906004) (lf 3260687) (lf 3260687))) (node (node (lf 1946378261) (lf 1035953265466703879) (lf 1946378261) (lf 1946378261)) (node (lf 12684992669) (lf 918834384642457654) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862863) (lf 1103490770423824406) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227975) (lf 8560054946807259938842) (lf 3227975) (lf 3227975))) (node (node (lf 10773348923200854310916) (lf 8043645193033766928412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125358017388676) (lf 1116998268757737530) (lf 125358017388676) (lf 125358017388676)) (node (lf 9076843046387410583718) (lf 7674521149379438624776) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424633) (lf 8560226107782356140102) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 9371810766343270563868) (lf 12148121765) (lf 12148121765)) (node (lf 98530627489893313900199942) (lf 123151745351738) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 7453178234893030866952) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 352267) (lf 98961684070411) (lf 352267) (lf 352267)) (node (lf 3288703013) (lf 864785690750566444) (lf 3288703013) (lf 3288703013)) (node (lf 5436465223) (lf 8486511185782886891584) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 6051225687487578062860) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 125351037042695) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 98960878813236) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1026943867054456916) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293463) (lf 7010510426915794632724) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230805) (lf 1117018061242564708) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356211743) (lf 1035927976698921014) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699612367) (lf 1103509463061299236) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457353) (lf 7453340374375221149722) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597573) (lf 864776894657298443) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 981870486714220572) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 1008923970718318650) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040041) (lf 855785093397463048) (lf 2040041) (lf 2040041))) (node (node (lf 112711552835717) (lf 1144013270727770164) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 8486367059599694495788) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 119852807913544) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924214) (lf 8560036924712169029644) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704491029) (lf 1117004865827602443) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 9150449850652492824628) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 9371972927815693402198) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211559) (lf 7305766418486741418004) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 8412490002516081475612) (lf 2080595991) (lf 2080595991)) (node (lf 1144019871287656622) (lf 1008906378532159542) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305041) (lf 1103489673596534846) (lf 15101305041) (lf 15101305041)) (node (lf 3424597) (lf 999900283486847014) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 1116978478823964700) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 9150593952646429409308) (lf 12416589989) (lf 12416589989)) (node (lf 13758980291) (lf 963875879145504832) (lf 13758980291) (lf 13758980291)) (node (lf 1900720) (lf 8560172030501967134728) (lf 1900720) (lf 1900720))) (node (node (lf 1302673) (lf 5637619723) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 8486421102795223040044) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1117015860944044104) (lf 5839167571) (lf 5839167571)) (node (lf 17114775742) (lf 8191210129628363997196) (lf 17114775742) (lf 17114775742))) (node (node (lf 84023517546408279781031942) (lf 981902375571374166) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 9371864822732938641460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 9150621013826612281444) (lf 15101305037) (lf 15101305037)) (node (lf 3391797) (lf 7305658333195195957270) (lf 3391797) (lf 3391797))) (node (node (lf 794653) (lf 9371756723147742019612) (lf 794653) (lf 794653)) (node (lf 4765294659) (lf 8043744286519220420662) (lf 4765294659) (lf 4765294659)) (node (lf 6778806309) (lf 6493884492663606050824) (lf 6778806309) (lf 6778806309)) (node (lf 3342687) (lf 936849889374634032) (lf 3342687) (lf 3342687)))) (node (node (node (lf 73735) (lf 1008900883859898412) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 8412526040109193527340) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 981890277923520576) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 963875879145439243) (lf 3288473613) (lf 3288473613)) (node (lf 1581233) (lf 9150593961442522431532) (lf 1581233) (lf 1581233)) (node (lf 1761367) (lf 9150566957436944203852) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 7453160227091591118868) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 1144034161180262490) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115739) (lf 8412724202890844700724) (lf 34638576115739) (lf 34638576115739)) (node (lf 105784551419033653416149022) (lf 1103492968776024076) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277119) (lf 8191246163922941165590) (lf 3277119) (lf 3277119))) (node (node (lf 11476967587) (lf 85767544586268) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 9150620988537844842550) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 8559955857719852957704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309935) (lf 1044949475108126800) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 15369412773) (lf 981870486714122268) (lf 15369412773) (lf 15369412773)) (node (lf 127007486173379) (lf 112155823800378) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196222757368004680) (lf 828753600028393480) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1400971) (lf 1008905279020367879) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 963864884029112364) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989323) (lf 9150611986836148224064) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 7010456379322219577356) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 126452897726536) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 1008905279020417076) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16644833494) (lf 1035953265466703956) (lf 16644833494) (lf 16644833494)) (node (lf 3277083) (lf 747678909386244116) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 1117019160754192486) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823216672815) (lf 864791189650931766) (lf 69823216672815) (lf 69823216672815)) (node (lf 9371954918371161194702) (lf 1103509463195516966) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244363) (lf 828759099465662500) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 85767544340487) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 1116978477548601372) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 1117012562409111610) (lf 57729259970569) (lf 57729259970569)) (node (lf 1654954) (lf 936849886690279432) (lf 1654954) (lf 1654954))) (node (node (lf 7527046280383705464964) (lf 918834384642424843) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 94563637723180) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 136347495596104) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712016057) (lf 7453250294686092181516) (lf 16712016057) (lf 16712016057))) (node (node (lf 99516339626131) (lf 119852807913483) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 981883680853655604) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066955) (lf 9371954915616207143002) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 7674728321559367811092) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 6715425576528734748700) (lf 6375596055) (lf 6375596055)) (node (lf 1144019320927797406) (lf 918834385179476022) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504023779) (lf 1103509465208782916) (lf 15504023779) (lf 15504023779)) (node (lf 3408215) (lf 7305766428382346068006) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630814725) (lf 94561892663307) (lf 4630814725) (lf 4630814725)) (node (lf 15637880997) (lf 9371972895929856196636) (lf 15637880997) (lf 15637880997)) (node (lf 14698537163) (lf 1035933474257174592) (lf 14698537163) (lf 14698537163)) (node (lf 974931) (lf 8560181037701221892104) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 123151745236999) (lf 1433739) (lf 1433739)) (node (lf 1369121227842879504) (lf 981879282807242796) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107586627) (lf 1144039658134208584) (lf 6107586627) (lf 6107586627)) (node (lf 3195139) (lf 8560181039900245147660) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 1026938371845161046) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653868811560468630) (lf 1026919677798547508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1103463281693196296) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 855785094336987158) (lf 3522869) (lf 3522869))) (node (node (lf 532497) (lf 7527091322972686172188) (lf 532497) (lf 532497)) (node (lf 6644359235) (lf 9371909859828724056118) (lf 6644359235) (lf 6644359235)) (node (lf 6778560549) (lf 5682263782215928414216) (lf 6778560549) (lf 6778560549)) (node (lf 3490145) (lf 936853188446388286) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122439) (lf 1116987273641295883) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 819749694074175532) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 1116998268757901376) (lf 121509793849541) (lf 121509793849541)) (node (lf 1108019663920054450) (lf 7305577262904345001996) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957257) (lf 1035933476472012864) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 9150620983040286703660) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 9150593979034708475980) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 675621315348185108) (lf 3244301) (lf 3244301))) (node (node (lf 120407060603027) (lf 1026943867054456843) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814563866) (lf 8486529193584326639668) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195735) (lf 134702523645972) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440961) (lf 6272640667264605274138) (lf 3440961) (lf 3440961))) (node (node (lf 12013887651) (lf 1026906483658801180) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115941660810297348) (lf 918839882200645690) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288199) (lf 6124994647185017716744) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391859) (lf 7674737351848366751806) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 1116978477548503068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035941177349128326) (lf 1035940071326974010) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 8191102041038283653128) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 80999653353768227677749252) (lf 1026919677798285319) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1116987273641410604) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 9372062987713613070400) (lf 7449862223) (lf 7449862223)) (node (lf 17114783959) (lf 8191048000041778364428) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403111059) (lf 112155823800331) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 864790089333997620) (lf 103916265447589) (lf 103916265447589)) (node (lf 16644833494) (lf 1144050653250650196) (lf 16644833494) (lf 16644833494)) (node (lf 3440925) (lf 7231916391796985692180) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651873420) (lf 6715389547731715719196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691372719) (lf 8412580088802280210486) (lf 106115691372719) (lf 106115691372719)) (node (lf 9371954918370892693662) (lf 1103490772168654896) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3440973) (lf 8560181053094384680996) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597587) (lf 981870486713761803) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 9150548916650155622428) (lf 11208532105) (lf 11208532105)) (node (lf 12101532530700077006856) (lf 1144037459110920250) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 630829) (lf 7231979435594699227144) (lf 630829) (lf 630829))) (node (node (lf 647185) (lf 1026920777309929483) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 1035922479140896812) (lf 4228243495) (lf 4228243495)) (node (lf 14027448525) (lf 1117010363385823304) (lf 14027448525) (lf 14027448525)) (node (lf 1810621) (lf 882806691430170636) (lf 1810621) (lf 1810621))) (node (node (lf 98966516703378) (lf 123154631229524) (lf 98966516703378) (lf 98966516703378)) (node (lf 11437512780695877238806) (lf 1116991671688036404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867210) (lf 9150621008329054142554) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326251) (lf 8560181044298291658772) (lf 3326251) (lf 3326251))) (node (node (lf 14966579355) (lf 7527082315773431414812) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421881) (lf 8412634131997808754742) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892579) (lf 134703462858822) (lf 1892579) (lf 1892579)) (node (lf 3391835) (lf 8560289140584953397286) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 94567060275244) (lf 13221568645) (lf 13221568645)) (node (lf 15637815433) (lf 810742494819418156) (lf 15637815433) (lf 15637815433)) (node (lf 44535388921925) (lf 7896125303430559924288) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 8560289124092278980616) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 136348502523962) (lf 1695879) (lf 1695879)) (node (lf 1450159) (lf 1116987273641623596) (lf 1450159) (lf 1450159)) (node (lf 14698569923) (lf 1008918473160163404) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 999876090472939532) (lf 3293443) (lf 3293443))) (node (node (lf 188437) (lf 1144031962157006934) (lf 188437) (lf 188437)) (node (lf 12953526455) (lf 8043744285419708792884) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701911) (lf 134702523547656) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522871) (lf 999900282413105174) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 8264961085922410414108) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 9371927874227233570870) (lf 15235326147) (lf 15235326147)) (node (lf 1099005867797004484) (lf 6493920521460625080328) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3457383) (lf 999906881764573252) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122313) (lf 864790093561856052) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 819749695819005996) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 8412679173491640680512) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023543) (lf 8559955859918876213260) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 1144019866924613643) (lf 9731940489) (lf 9731940489)) (node (lf 3959840803) (lf 819754093060210740) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419007622332438) (lf 9371972922318135263308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162383) (lf 7231817312605183361044) (lf 3162383) (lf 3162383))) (node (node (lf 981870491076804746) (lf 1117015860944044043) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953559197) (lf 9371981916323250487348) (lf 12953559197) (lf 12953559197)) (node (lf 123710025162959) (lf 1103478675795738646) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227973) (lf 7453250302382673575962) (lf 3227973) (lf 3227973))) (node (node (lf 55528894275619) (lf 864776895194464284) (lf 55528894275619) (lf 55528894275619)) (node (lf 112163408068740) (lf 1008911876090232890) (lf 112163408068740) (lf 112163408068740)) (node (lf 1108013067185963206) (lf 7231799291609604079624) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3252619) (lf 7674737355146901635140) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 810733703893778460) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 8412634117704157593628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 123151745450042) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016103) (lf 828755799051681800) (lf 16712016103) (lf 16712016103))) (node (node (lf 95118293082253) (lf 1116991672695062580) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 864785692092792876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 1026932871938015304) (lf 13893198023) (lf 13893198023)) (node (lf 16577650871) (lf 828753600296828940) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 1008918473160097799) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 8043645206227906461748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909840411) (lf 9371927891819419615318) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326241) (lf 882806691967041556) (lf 3326241) (lf 3326241))) (node (node (lf 253979) (lf 7527046286976412385308) (lf 253979) (lf 253979)) (node (lf 140200686117023) (lf 918834384642572342) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556818512) (lf 134703463465030) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260753) (lf 882806693175001126) (lf 3260753) (lf 3260753)))) (node (node (node (lf 872488965) (lf 1026906486276390940) (lf 872488965) (lf 872488965)) (node (lf 15637815463) (lf 9150566931048665137180) (lf 15637815463) (lf 15637815463)) (node (lf 12175256455500821782538) (lf 1144040757645852730) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13503584176538181550126) (lf 8560145008904202862600) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647215) (lf 1144014369366392843) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 7896125292435443646508) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 1117012562409111624) (lf 14027432081) (lf 14027432081)) (node (lf 1720444884563640414) (lf 1044936278015803404) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3691175955) (lf 136348502523988) (lf 3691175955) (lf 3691175955)) (node (lf 101717107859607) (lf 8265060178308352278580) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 9150612004428334268512) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244337) (lf 936830093736149012) (lf 3244337) (lf 3244337))) (node (node (lf 253981) (lf 8264952078723155656732) (lf 253981) (lf 253981)) (node (lf 106115624304816) (lf 1008906378532257846) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876069) (lf 5534653800828964536328) (lf 1876069) (lf 1876069)) (node (lf 3162463) (lf 936849888971980842) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074183301) (lf 963864887317676076) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881714614408) (lf 810742496564248620) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5167996941) (lf 8486421113790339317824) (lf 5167996941) (lf 5167996941)) (node (lf 2007251) (lf 5682263784414951669772) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581133446) (lf 918839882200645643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 8265123224305089069100) (lf 106114751766673) (lf 106114751766673)) (node (lf 186922681647124) (lf 8265105227498765598796) (lf 186922681647124) (lf 186922681647124)) (node (lf 3547567) (lf 6493929535256949604372) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1008926172627337306) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 8265123228703135580212) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364451415) (lf 1103509461182251016) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506491) (lf 7674728322658879438870) (lf 3506491) (lf 3506491))) (node (node (lf 3422871587) (lf 9371765730346996776988) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 9371954895824997842998) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455)) (node (lf 3162479) (lf 999907981276201030) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79174032212100) (lf 918833285130780679) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 8412535047308448284716) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 8412697187890150195264) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147447) (lf 7010438364923710062604) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 117656804573256) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 8264961099116549947444) (lf 12148170899) (lf 12148170899)) (node (lf 16577716439) (lf 1008926169741606996) (lf 16577716439) (lf 16577716439)) (node (lf 3293455) (lf 828752501322055700) (lf 3293455) (lf 3293455))) (node (node (lf 1946378253) (lf 1035953265466703883) (lf 1946378253) (lf 1946378253)) (node (lf 864795044384964764) (lf 100061195747382) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140202833862815) (lf 1103503964563554326) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260743) (lf 765696606430642202) (lf 3260743) (lf 3260743))) (node (node (lf 11611185315) (lf 8265006121918684200988) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 1144019866924613690) (lf 1630279) (lf 1630279)) (node (lf 1108013067185733798) (lf 8191029983444245594120) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3449251) (lf 8560289158177139441734) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 918820090991411228) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 125351037042746) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 6272631650169745866760) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 614411) (lf 963869282075574283) (lf 614411) (lf 614411)) (node (lf 3288702989) (lf 94562832302124) (lf 3288702989) (lf 3288702989)) (node (lf 6376005711) (lf 9150593972437638709312) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 6125012663782550487052) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 125353386082376) (lf 5570207763) (lf 5570207763)) (node (lf 29140480991253) (lf 918833285130829876) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976533143) (lf 1035951066443415636) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326231) (lf 7231871355800711905300) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 1144039658134208523) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956087) (lf 1116992771199549494) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612319) (lf 134701181157412) (lf 140202699612319) (lf 140202699612319)) (node (lf 3490121) (lf 828753601907441700) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1204359) (lf 85770967253020) (lf 1204359) (lf 1204359)) (node (lf 12282355879) (lf 1008892084881096732) (lf 12282355879) (lf 12282355879)) (node (lf 57729259986953) (lf 1144031961552699450) (lf 57729259986953) (lf 57729259986953)) (node (lf 15235375275) (lf 882806691161735176) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552966797) (lf 100059450884107) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 9150449846254446313516) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 123151745450056) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233924200) (lf 747674511339733004) (lf 25233924200) (lf 25233924200))) (node (node (lf 5704687637) (lf 1144026463994478603) (lf 5704687637) (lf 5704687637)) (node (lf 30239992635415) (lf 9371810779537410097204) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558295504352788506) (lf 9150621006130030886998) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 8560145015501272629268) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 8486276978811053899804) (lf 4228112411) (lf 4228112411)) (node (lf 1144019871287656606) (lf 1026920777310076982) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123709958095056) (lf 1103490773108179006) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490133) (lf 1044936279760633894) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 1144000075715018763) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 9371954881531346681884) (lf 11879620745) (lf 11879620745)) (node (lf 14698520779) (lf 981890277923422272) (lf 14698520779) (lf 14698520779)) (node (lf 15570960560) (lf 882780301137838088) (lf 15570960560) (lf 15570960560))) (node (node (lf 1433745) (lf 117653516009483) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 9150503889449974857772) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1144037459110920264) (lf 6107603027) (lf 6107603027)) (node (lf 140204243140798) (lf 8191237151226128269324) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 118209782145171) (lf 981902372551442443) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 963869282075836468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 9371981942711529554020) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 8560036930209727168534) (lf 3424565) (lf 3424565))) (node (node (lf 4362313745) (lf 819740897981153308) (lf 4362313745) (lf 4362313745)) (node (lf 5033730115) (lf 8265105215404137693238) (lf 5033730115) (lf 5033730115)) (node (lf 7047258181) (lf 828739306377019400) (lf 7047258181) (lf 7047258181)) (node (lf 3375457) (lf 1044936280431722544) (lf 3375457) (lf 3375457)))) (node (node (node (lf 188423) (lf 1026915282100977708) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 8486313016404165951532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 1008911876090396736) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 828743704692031500) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 981890277923356683) (lf 5435957261) (lf 5435957261)) (node (lf 1450129) (lf 9371954890327439704108) (lf 1450129) (lf 1450129)) (node (lf 52232641470535) (lf 9371927886321861476428) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326217) (lf 7674521155976508391444) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897477251082) (lf 1144034160575987723) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 8486511179185817124916) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 1103464382010146836) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 8560181045397803286550) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 963856087936090140) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 9371981917422762115126) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 666607519023661064) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342703) (lf 7305793463174249873470) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 1008892084880998428) (lf 15369281669) (lf 15369281669)) (node (lf 127008023044291) (lf 963882476215304250) (lf 127008023044291) (lf 127008023044291)) (node (lf 1621361843598311496) (lf 7231871349203642138632) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1663115) (lf 1008905281637974068) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 981879282807029804) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 9371972915721065496640) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 7231817308207136849932) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 126450682888203) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 1026919677798334516) (lf 169328347742228) (lf 169328347742228)) (node (lf 1835222) (lf 1117018059967332436) (lf 1835222) (lf 1835222)) (node (lf 3293467) (lf 6494019607249497178132) (lf 3293467) (lf 3293467))) (node (node (lf 846763051944411276) (lf 1144040757645852683) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823216672799) (lf 7896071254737473241142) (lf 69823216672799) (lf 69823216672799)) (node (lf 8265145767599913156766) (lf 134701315375142) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260747) (lf 855785095276511268) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 85770967351324) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1144000075715477532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1026943867054456890) (lf 57729796874249) (lf 57729796874249)) (node (lf 15168258218) (lf 999900281473581064) (lf 15168258218) (lf 15168258218))) (node (node (lf 7527046286980976582794) (lf 100064618512438) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 981879282807144492) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 139646433132616) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1121531563521933496) (lf 8191120057635816423436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99516339626117) (lf 123151745449991) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437260579116744491030) (lf 1008905279020531764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245066907) (lf 8486529214475047567450) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 8560172037099036901396) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 810733698726395932) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 7896125297933001785398) (lf 1581121) (lf 1581121)) (node (lf 1876195) (lf 134703328641092) (lf 1876195) (lf 1876195)) (node (lf 3424599) (lf 8560145025396877279270) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9463472261) (lf 94567328596012) (lf 9463472261) (lf 9463472261)) (node (lf 15637717129) (lf 9150620974244193681436) (lf 15637717129) (lf 15637717129)) (node (lf 14698504387) (lf 1116998268757803072) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 891787500392595464) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 123151745237003) (lf 1695883) (lf 1695883)) (node (lf 1369129474381430800) (lf 1008900880974118956) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698602707) (lf 1117019159478976584) (lf 14698602707) (lf 14698602707)) (node (lf 3219847) (lf 891789699415851020) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 1035945571099918422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 1035926877187506228) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690034775) (lf 1103464381204840456) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 882806692101259286) (lf 3359031) (lf 3359031))) (node (node (lf 794689) (lf 819740899725983772) (lf 794689) (lf 794689)) (node (lf 13356277955) (lf 8265123229802647207990) (lf 13356277955) (lf 13356277955)) (node (lf 13134550210374361710628) (lf 6051198663690790535176) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3514795) (lf 1044939579503476798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 1116987274916986924) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 7084369473998944649260) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 1144019866924777536) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 7453151215494289850380) (lf 2040053) (lf 2040053))) (node (node (lf 401425) (lf 1035933474257109003) (lf 401425) (lf 401425)) (node (lf 3959857203) (lf 9372062976718496792620) (lf 3959857203) (lf 3959857203)) (node (lf 65426780905495) (lf 9371954907919625748556) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260685) (lf 6051225691885624573972) (lf 3260685) (lf 3260685))) (node (node (lf 711654513434574986) (lf 1026943869671735392) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414162721943142426) (lf 9150611980239078457396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 1103489670777962516) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522881) (lf 828753601236353050) (lf 3522881) (lf 3522881))) (node (node (lf 15235113123) (lf 1035913683047759900) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 105558753935418) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 6272568599774962565128) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424627) (lf 8560181067388035842110) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548883) (lf 117656804573195) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1144000075715379228) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1117004865827602490) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257893) (lf 8560036922513145774088) (lf 15638257893) (lf 15638257893))) (node (node (lf 81000833945388945089052676) (lf 1026919677798285323) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 1144008871808286764) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 112155823800392) (lf 14027448523) (lf 14027448523)) (node (lf 17114783927) (lf 8559982881516640485388) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013723795) (lf 112159514853452) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 7527136372163099492404) (lf 103916265447573) (lf 103916265447573)) (node (lf 2031840) (lf 8265123247394833252438) (lf 2031840) (lf 2031840)) (node (lf 3490077) (lf 7674638249566820237332) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 774704901707366428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691372703) (lf 8486367065097252634678) (lf 106115691372703) (lf 106115691372703)) (node (lf 9371950412022486253726) (lf 1103509463866605616) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178833) (lf 828755801064947750) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 1008892087498440732) (lf 1597603) (lf 1597603)) (node (lf 15637733541) (lf 8265123215508996046876) (lf 15637733541) (lf 15637733541)) (node (lf 1663051) (lf 1117018059967332410) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 7305766411889671651336) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385035) (lf 1035927976698888203) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 1116987273641525292) (lf 7449468967) (lf 7449468967)) (node (lf 15101206735) (lf 1144031961552699464) (lf 15101206735) (lf 15101206735)) (node (lf 16376365244) (lf 891813890684928012) (lf 16376365244) (lf 16376365244))) (node (node (lf 98966046916740) (lf 125351037140999) (lf 98966046916740) (lf 98966046916740)) (node (lf 11437512784544503480342) (lf 1144013269854912564) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999920078253867162) (lf 9371981937213971415130) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457325) (lf 7674755343157132083220) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 810733700471226396) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 9150503894947532996662) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 1103509466953613406) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 999890384124100646) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 94563637493767) (lf 10000375941) (lf 10000375941)) (node (lf 15637880969) (lf 7084360466799689891884) (lf 15637880969) (lf 15637880969)) (node (lf 44535388921869) (lf 8043699256020504772672) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666396739890462770) (lf 999873891449683976) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433759) (lf 136347495383051) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 1144008871808499756) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 1026932871938080844) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 1044912086746726412) (lf 3318163) (lf 3318163))) (node (node (lf 1543675913) (lf 1144031961552699403) (lf 1543675913) (lf 1543675913)) (node (lf 136902151184567) (lf 8265105214304626065460) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701903) (lf 1103489669972656136) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359035) (lf 1044936278686892054) (lf 3359035) (lf 3359035))) (node (node (lf 2617548835) (lf 8412535038512355262492) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 8412724203990356328502) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867797004452) (lf 828743704423596040) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3228009) (lf 107764488454212) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4899020805) (lf 864790088797028363) (lf 4899020805) (lf 4899020805)) (node (lf 26941055131685) (lf 7896026213243641315372) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 9150548936441364922432) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 666609718046916620) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 112159246352456) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 7527091336166825705524) (lf 3959840787) (lf 3959840787)) (node (lf 14967038163) (lf 9150621000632472748108) (lf 14967038163) (lf 14967038163)) (node (lf 3211535) (lf 7305604288900155785236) (lf 3211535) (lf 3211535))) (node (node (lf 981871590588432522) (lf 1144037459715145824) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12685058221) (lf 864791188308705334) (lf 12685058221) (lf 12685058221)) (node (lf 140202833862871) (lf 134702523662358) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162439) (lf 7674611231267590848538) (lf 3162439) (lf 3162439))) (node (node (lf 55528894341157) (lf 7527136358968959959068) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 1026926274868150330) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108013067185963174) (lf 7305586267904576503816) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3375481) (lf 8560181070686570725444) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 810733698323546123) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109417990) (lf 8486421093999130017820) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 125351037141050) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 828759097586614280) (lf 16712016101) (lf 16712016101))) (node (node (lf 112710479126669) (lf 1116991671687872523) (lf 112710479126669) (lf 112710479126669)) (node (lf 846773498580123788) (lf 7896071249239915102252) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966972619) (lf 1035940071326974024) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 7305658327697637818380) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1008918473160097803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 8265006135112823734324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 50033349713947) (lf 9150593984532266614870) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 891813891221798932) (lf 3195173) (lf 3195173))) (node (node (lf 253975) (lf 774704903452196892) (lf 253975) (lf 253975)) (node (lf 140200551833775) (lf 100061195862070) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321437) (lf 134704134553680) (lf 15101321437) (lf 15101321437)) (node (lf 3342673) (lf 891813892429758502) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 1035913685262712860) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 9371927859933582409756) (lf 12416508041) (lf 12416508041)) (node (lf 12175256455500754599946) (lf 1144050653250650170) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538181550126) (lf 7305793433487435923464) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81605370723245044590002182) (lf 105557411708939) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 8043699245025388494892) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 1144034160575987784) (lf 15101206673) (lf 15101206673)) (node (lf 1720444884563640382) (lf 101164465897484) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3691241495) (lf 136347495596043) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841239) (lf 8412634130898297126964) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305051) (lf 9371972933313251541088) (lf 15101305051) (lf 15101305051)) (node (lf 3260721) (lf 8560289130689348747284) (lf 3260721) (lf 3260721))) (node (node (lf 4362330141) (lf 8412526031313100505116) (lf 4362330141) (lf 4362330141)) (node (lf 106115624272048) (lf 1026920777310175286) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047258211) (lf 5682227753418909384712) (lf 7047258211) (lf 7047258211)) (node (lf 3211615) (lf 855785096081817648) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221666949) (lf 981879282806915079) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279761125512) (lf 7896017206044386557996) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436448837) (lf 9150503900445091135552) (lf 5436448837) (lf 5436448837)) (node (lf 2007219) (lf 6051198665889813790732) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 918839886428602432) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 8412697176895033917484) (lf 12953460909) (lf 12953460909)) (node (lf 1531270608053633044) (lf 9150548943038434689100) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 828744804740546580) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 1026940568519524363) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 8412697181293080428596) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451407) (lf 134699302109192) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522875) (lf 8191237156723686408214) (lf 3522875) (lf 3522875))) (node (node (lf 6644097059) (lf 864776894657544220) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 8486529194683838267446) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 7453151213295266594824) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244399) (lf 1044943977549987910) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1138699) (lf 918833285130780683) (lf 1138699) (lf 1138699)) (node (lf 3020251173) (lf 8486322023603420708908) (lf 3020251173) (lf 3020251173)) (node (lf 990906280989720716) (lf 9150566950839874437184) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800679) (lf 7305586270103599759372) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 119855827861576) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 8412535051706494795828) (lf 12282388643) (lf 12282388643)) (node (lf 14967038103) (lf 1026940568519524436) (lf 14967038103) (lf 14967038103)) (node (lf 3326223) (lf 7674584206371291693076) (lf 3326223) (lf 3326223))) (node (node (lf 1946329101) (lf 1117018059967332359) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 963870381587251254) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 1103509462121775126) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293511) (lf 891813891624452122) (lf 3293511) (lf 3293511))) (node (node (lf 12148056227) (lf 8412580074508629049372) (lf 12148056227) (lf 12148056227)) (node (lf 56630151028807) (lf 112155286896698) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108012517094375590) (lf 8559964864919107715080) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473785) (lf 999907976310145094) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 85767544700956) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768226848774) (lf 136347495497786) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738633) (lf 6493992579054663139336) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155211) (lf 981883683873701940) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 918828887084318764) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 9371954901322555981888) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 6272586616372495335436) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 125351037042699) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856932) (lf 963869282075623476) (lf 169328347856932) (lf 169328347856932)) (node (lf 9076798001593970114710) (lf 1117015860944044116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 7453232284685629177876) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230797) (lf 1117019160485757030) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823216705591) (lf 864791188845625398) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579599) (lf 134702523793446) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162443) (lf 8560036937906308562980) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335431) (lf 918820090991050763) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 1026906483659014172) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 1008926169741606970) (lf 57729796874309) (lf 57729796874309)) (node (lf 1851594) (lf 891813890416492552) (lf 1851594) (lf 1851594))) (node (node (lf 6346382602072256233604) (lf 864791188308672523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 9371810775139363586092) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 125351037141064) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130793) (lf 828755799320117260) (lf 16712130793) (lf 16712130793))) (node (node (lf 46731190509573) (lf 117653516222475) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307581975) (lf 918833285130944564) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287405265141786) (lf 8412724223781565628506) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260711) (lf 7305793440084505690132) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 9150359765465805717532) (lf 6375596059) (lf 6375596059)) (node (lf 1144019871287591070) (lf 1116992771199664182) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1859683) (lf 1103490773510832196) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 101166210727974) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483200005) (lf 810742494416699403) (lf 2483200005) (lf 2483200005)) (node (lf 15637815461) (lf 8486529180390187106332) (lf 15637815461) (lf 15637815461)) (node (lf 120410416439491) (lf 1008911876090298432) (lf 120410416439491) (lf 120410416439491)) (node (lf 1704112) (lf 7674737322161552801800) (lf 1704112) (lf 1704112))) (node (node (lf 1695889) (lf 119855827861562) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 9371864818334892130348) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 1035953265466703944) (lf 6107619411) (lf 6107619411)) (node (lf 17114579134) (lf 7453376395475658784780) (lf 17114579134) (lf 17114579134))) (node (node (lf 118209782210711) (lf 981902375839809622) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 981883680853753908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 9372063007504822370404) (lf 14832738461) (lf 14832738461)) (node (lf 3473717) (lf 7305676347593705472022) (lf 3473717) (lf 3473717))) (node (node (lf 6509797393) (lf 7084369465202851627036) (lf 6509797393) (lf 6509797393)) (node (lf 5033746499) (lf 8486466144289054965814) (lf 5033746499) (lf 5033746499)) (node (lf 7047258149) (lf 8190984947447971807240) (lf 7047258149) (lf 7047258149)) (node (lf 3408225) (lf 882809992917844030) (lf 3408225) (lf 3408225)))) (node (node (node (lf 319495) (lf 1035922479140667399) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 9150395803058917769260) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301387) (lf 1026926274868314176) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763))) (node (node (lf 139273) (lf 1008911876090232843) (lf 139273) (lf 139273)) (node (lf 12953460881) (lf 9150611975841031946284) (lf 12953460881) (lf 12953460881)) (node (lf 47834326425623) (lf 8412724216084984234060) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 8191029990041315360788) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 1144034161448697946) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 9150593965840568942644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424395685918) (lf 1103473178103300116) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375425) (lf 8560226081394077073430) (lf 3375425) (lf 3375425))) (node (node (lf 15235063971) (lf 981870486714007580) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 9372062982216054931510) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643271) (lf 5682272789415183171592) (lf 128108608643271) (lf 128108608643271)) (node (lf 3482023) (lf 7674728344649111994430) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 3441023) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 1026906483658915868) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 981896874993221690) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361843598295112) (lf 7305658325498614562824) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1155085) (lf 1008905279020367883) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1008900880973905964) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 9150620994035402981440) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 7305604284502109274124) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 136348502523976) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 1035926877187293236) (lf 103915996995733) (lf 103915996995733)) (node (lf 16644833494) (lf 1144039658134208596) (lf 16644833494) (lf 16644833494)) (node (lf 3375389) (lf 7231889370199221420052) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 1144050653854679160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96111964126363120197550110) (lf 8043645207327418089526) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9371954918371161194654) (lf 134702523875376) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293515) (lf 936849888569327652) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 85767544340491) (lf 1597579) (lf 1597579)) (node (lf 11879637157) (lf 8043744272225569259548) (lf 11879637157) (lf 11879637157)) (node (lf 12101532530700077023300) (lf 1035951066443415610) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 827469) (lf 1044936277747367944) (lf 827469) (lf 827469))) (node (node (lf 7527046286980775231620) (lf 100061195714571) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 1008900880974020652) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502259728) (lf 981902372551442504) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007261) (lf 765688909849247756) (lf 2007261) (lf 2007261))) (node (node (lf 810733704834072708) (lf 123154362794068) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512784544503578662) (lf 1026919677798449204) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 9150612001129799385178) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 882786898207604756) (lf 3260715) (lf 3260715))) (node (node (lf 10671579287) (lf 7084360458003596869660) (lf 10671579287) (lf 10671579287)) (node (lf 4362592305) (lf 8043699250522946633782) (lf 4362592305) (lf 4362592305)) (node (lf 15369789635) (lf 1103503967784779846) (lf 15369789635) (lf 15369789635)) (node (lf 3490135) (lf 8191246172719034187814) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000343173) (lf 864785690750451723) (lf 10000343173) (lf 10000343173)) (node (lf 12416589961) (lf 9372062967922403770396) (lf 12416589961) (lf 12416589961)) (node (lf 8043708269824413548682) (lf 1144019866924679232) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 8191291192222633558024) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 125351036928011) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 1026915279752036396) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 1144040757645852744) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 8560199054298754662412) (lf 3252619) (lf 3252619))) (node (node (lf 963870386419851398) (lf 1035945568885194763) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416639157) (lf 1116991671688134708) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034767) (lf 1103473177297993736) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408183) (lf 891813891356016662) (lf 3408183) (lf 3408183))) (node (node (lf 6510092305) (lf 7896026204447548293148) (lf 6510092305) (lf 6510092305)) (node (lf 13624713411) (lf 8412697182392592056374) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 6124985639985762959368) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375461) (lf 891820490707484740) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 819754091852234763) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 819749695013699628) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 8043744292016778559552) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007269) (lf 7674512144379207122956) (lf 2007269) (lf 2007269))) (node (node (lf 663569) (lf 1116998268757737479) (lf 663569) (lf 663569)) (node (lf 3959873587) (lf 819754092120686644) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 8486529206778466173004) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293453) (lf 6493947549655459119124) (lf 3293453) (lf 3293453))) (node (node (lf 8043492070650799079562) (lf 1035951068658057312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559221) (lf 9371972909123995729972) (lf 12953559221) (lf 12953559221)) (node (lf 140202833862875) (lf 1103492969312894996) (lf 140202833862875) (lf 140202833862875)) (node (lf 3547567) (lf 828755800259641370) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 1116978477548388380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 963875879145439290) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 6493929528659879837704) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506547) (lf 8560226103384309628990) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548899) (lf 126452897726475) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 918820091528314908) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035945575865442438) (lf 1144026463994478650) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712016103) (lf 747672312316477448) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017446539126980612) (lf 1035926879402246196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 864785691287486508) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 981896874993221704) (lf 14027448519) (lf 14027448519)) (node (lf 16577781975) (lf 693631315811188748) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 963882479503720524) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 864790090139303988) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 8412697199984778100822) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 792714905660030996) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651824268) (lf 7084324429206577840156) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 140200686117047) (lf 9150449851752004452406) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 134702926594110) (lf 1843297) (lf 1843297)) (node (lf 3211601) (lf 828759099599880230) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 1008892084880637963) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 8412697168098940895260) (lf 12416589991) (lf 12416589991)) (node (lf 99739700883462732043010058) (lf 1144039658134208570) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291503) (lf 7674701293364533772296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647179) (lf 1116992772206690358) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 1144008871808401452) (lf 7449600047) (lf 7449600047)) (node (lf 15101206733) (lf 1008926169741606984) (lf 15101206733) (lf 15101206733)) (node (lf 2089087) (lf 909828289194442764) (lf 2089087) (lf 2089087))) (node (node (lf 810733704834072708) (lf 125351037141003) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091763) (lf 918833285667848244) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253801626) (lf 9372063002007264231514) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178801) (lf 8560199058696801173524) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 7896017197248293535772) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 9371864823832450269238) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859779) (lf 134705744560232) (lf 1859779) (lf 1859779)) (node (lf 3490139) (lf 828759099868315690) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 94567060373548) (lf 11074117765) (lf 11074117765)) (node (lf 828759099600830600) (lf 810742495758942252) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167996997) (lf 8265060184905422045248) (lf 5167996997) (lf 5167996997)) (node (lf 2023669) (lf 1044909887723470856) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 139646432919563) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 8043744281021662281772) (lf 12953460909) (lf 12953460909)) (node (lf 46734814781461) (lf 1117004865827668044) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 6051207677487115059220) (lf 3449251) (lf 3449251))) (node (node (lf 188425) (lf 1008926169741606919) (lf 188425) (lf 188425)) (node (lf 16711622839) (lf 8412679166894570913844) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701855) (lf 1103490769484300296) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391803) (lf 8560145016600784257046) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 8486322014807327686684) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 8486511180285328752694) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 7010429355525432049672) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309929) (lf 909835988728627270) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740205138888510980100) (lf 98965106786356) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 8043600165833586163756) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989769924) (lf 9371909865326282195008) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147495) (lf 5682272791614206427148) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 9060384840) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 819754093865517108) (lf 12282405043) (lf 12282405043)) (node (lf 14430134423) (lf 9372062994310682837068) (lf 14430134423) (lf 14430134423)) (node (lf 3244303) (lf 6272631656766815633428) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 1144037459110920203) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 100060390441014) (lf 12685058205) (lf 12685058205)) (node (lf 123710025162911) (lf 1103489670912180246) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211591) (lf 8191120065332397817882) (lf 3211591) (lf 3211591))) (node (node (lf 55528894275589) (lf 864776895999770652) (lf 55528894275589) (lf 55528894275589)) (node (lf 125357547602052) (lf 1035933474257109050) (lf 125357547602052) (lf 125357547602052)) (node (lf 1044962122311188646) (lf 7453160220494521352200) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3408249) (lf 8560226106682844512324) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 819740897712504843) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 9150503880653881835548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 136347495596090) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908965) (lf 7231916385199915925512) (lf 1908965) (lf 1908965))) (node (node (lf 95118293049477) (lf 1116991672963498036) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 8043645201829859950636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 1117004865827602504) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161192) (lf 7453232280287582666764) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1220629) (lf 1026932871938015243) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 8412580087702768582708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224275530) (lf 8486529212276024311894) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227941) (lf 936849887495585812) (lf 3227941) (lf 3227941))) (node (node (lf 516127) (lf 8043555121041219354652) (lf 516127) (lf 516127)) (node (lf 140200551833759) (lf 963870381587365942) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025212113) (lf 134705745166440) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375445) (lf 909828290939273254) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 1035913683047514123) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 8412724189696705167388) (lf 15637880999) (lf 15637880999)) (node (lf 13893214411) (lf 918839882200711232) (lf 13893214411) (lf 13893214411)) (node (lf 15638077617) (lf 7674728314962298044424) (lf 15638077617) (lf 15638077617))) (node (node (lf 1187979) (lf 9060286522) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 8265060173910305767468) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 1026943867054456904) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563509310) (lf 7305766414088694906892) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5838921751) (lf 139647037456468) (lf 5838921751) (lf 5838921751)) (node (lf 135802505322663) (lf 8486421107193269551156) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853197) (lf 9150621011627589025888) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 6125012669280108625942) (lf 3309873) (lf 3309873))) (node (node (lf 237585) (lf 8486313007608072929308) (lf 237585) (lf 237585)) (node (lf 106115490054320) (lf 1116992771199762486) (lf 106115490054320) (lf 106115490054320)) (node (lf 57731139264581) (lf 6051162634893771505672) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277151) (lf 882806693846089776) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221798021) (lf 1008900883591462956) (lf 13221798021) (lf 13221798021)) (node (lf 1044936280432230536) (lf 8043591158634331406380) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535388872717) (lf 9371864829330008408128) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 105562176651328) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 9150566939844758159404) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 8265123241897275113548) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 7231799298206673846292) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 1035947767908483083) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 9150566944242804670516) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418639) (lf 1103463281961631756) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211583) (lf 8560172038198548529174) (lf 3211583) (lf 3211583))) (node (node (lf 3422904355) (lf 85766739279900) (lf 3422904355) (lf 3422904355)) (node (lf 1613893) (lf 9150611981338590085174) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 7674512142180183867400) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260783) (lf 108864000081990) (lf 3260783) (lf 3260783)))) (node (node (node (lf 106507) (lf 918833289358835764) (lf 106507) (lf 106507)) (node (lf 3020251149) (lf 9150404810258172526636) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 9371927879724791709760) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 7453160222693544607756) (lf 8523800663) (lf 8523800663))) (node (node (lf 936845489248239752) (lf 119852807815179) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388627) (lf 9371765743541136310324) (lf 12282388627) (lf 12282388627)) (node (lf 14430036119) (lf 1117012562409111636) (lf 14430036119) (lf 14430036119)) (node (lf 3227927) (lf 6494001592850987663380) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 1117018060974129252) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244535) (lf 1008906378532044854) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612375) (lf 1103473179177041956) (lf 140202699612375) (lf 140202699612375)) (node (lf 3342663) (lf 909828290133966874) (lf 3342663) (lf 3342663))) (node (node (lf 15369281699) (lf 8486367050803601473564) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 5637734458) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 675614718278418440) (lf 1908841) (lf 1908841)) (node (lf 3506553) (lf 1044957166723465310) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p29325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd20c7c3af05520b320c6c18f0d660632396d0bd0e59456602680f300f5429e01981368ec71e54256472f804a00cc20945598ab615643b18390883301c420c47258b22164c26685388e171cbc385438f8566019c0d2838f0e4a429a3b0c2b3034a0d9485383910e4b1c943f987608f231d943c84729854e038c85382770e51455e03f80e30502010c04951558c32190a8a9c0532041086e033821a8df3126432340bd8df202f28a8c0fd092e036a8a7c0fd0932036a8a6c6d5012d452e4e2838513b944fe038913ea2931dd436f514785a6036a8a2c3c7087942de85b80bca2871ddc3c4c8050f11450604582b901b544fe27f814a8de7018c05e86f310061b7c03b8007215144f616f80daa2771ae42b4513980de0aec06d5137834a02040838327217144d619183aaa26700ec04b46fb817a1bec3e087e30c7544c60318423080944be25d80da8dfb1bf405e512d817a1bcc40186df00ed409e2cc90268ef3018c3bc512b8de602f2854d0a904351d8e3b180bc8fd7201c3f586548e53024c377c6ef0e510e3e1b2838ea2530ebc16651278b3212ba85bd0b704391d8e37c87e10ec51b4600c80bd0da21b2a398c7c10e6144960da8342a24701b40db84fd02951dce3f98772a243042c879477f8eca1dfa36ac6d501791bd637a80bca04f02f425790270de509961b28264a23f131c2a68520a23b06c488dc2bd074d44660418264a22f0e041d85115901a1d5e40387568e5f1f8439751138f3a1d9437850d18e621bbe3e086ee8527021c07a829321a1428e26290a28db31b643d251118cea1a823d9c8070f651fe63fd87f8a21f1bec05e47a1900e1e82886c1530611442e17683088ecf0ec43aac7670ea944268468306a20f12dc32351058cfe154c35f510385da0c1a880c1b1075543fe17183baa1fb1d2c3b790fb9002401a87cc74b0ede200435150f785de0e1c1b448099016202484850f585da0da43aa880b0fea1a82364c0f30d9143ce03681b506720522873c2ed21cd43c603386f90e4e02f431a821ea1df099c05e86d10e5943b60dc80daa1d707642f1821ea1d31fcc39246e18fe61b8285cc065017a42e40a150e7860e43968358368a1c7202c3aa46cf8e4a1b3c3eec7dd0c71438606b83aaa1bf0c1c86dd08d0d411ba686d86e8a1bb1cb486dd0bd05954366176908fa11e1a8286bc0ed2181435640286e8a1a7188c32150d180ae029a867c2ab21814316041806703b243141338723219b201439650b7a16e1c92865c06721891c860cd817b017a025436ac6f310061b9a364c087009a029a004c7210e521b2436a86df0efa002237bc6f701791de605e86f30dee1b2436786df0ef200260048076a1931fcc3bc50c78e7e0b2a862c1d90435430e1e384eb0811430605e86f30d921cdc16550bf81260b2437490bd900a1ce285dc08d092a036a37fc7f30dfd42e637f90b78fe61bda39fc6d50e7d00260048404a16b1f8438550afa15e1c823c6c8030e411c1e40287068eeb200c3ba46d1900a1bd2366c1630e0e1c2c36686d10dea1e3405e800b086d42ce38587e10f1905c60448170a163042c0a447018e021f8439350af90061b7a856c2e3077d42ae36a8728a1531ca405e86d50df505d60448174a14f076410c4175822605d2852c0c3018a0eaa808c4a108ed1d4e0448174874b19d480843a3874a03541d146db8db61d4a835d06b0ea9413e1b98547209d428e26d90a18f4a1a8c36cc6d90ffd1b7636e9072a13f19d484886dd8dba202284ec2e30c91426e1b486530a41426604e847ca12f0b9432150958cee181434f50938f4a0bb436c87490611424633a86bea0b341643aa508f861242363fb8743900e1d0a845c7f70d45420e33890828daf1fe436b876b07611b7636e87f50d45422616283b0a10f130c26d508586ee1ad2277c68307fe13ba841c2f7063542060dc83a701b2164a83fc66d0c461ab283ec653061141ee33a86a2a0f3079401b47678dba1d9a83bc7a309b541d62628520a0e71a0435f474d90161d32838c59b0f42201c3e3506f898e1482836c80920d7202c3a0506985d60c22833c53f0d69419609f83308fdb1fb432a50638976191a830c7130f471fec3d1505f8d121b0a82ec79f0f63202c3d8505b8f62416640587f4a0af1b5c3a88330a0ab148432a87b50ff61fb23d4c80b0f51414e38987458ff61d12828c2e705aa036a827c09d03254136343813f09e1405e32c9016a0970dcc35a5049858209c2823c53f088a11da822c69f2087166c3fc87fb0f91174e33785d2a0831a041c2832ea07f130c26c503d803e00cc1f9503b83c60a3413850398a0a140c08e502587aa409281bc2cb206b1c844018736a0670dc435a477b8ef61f8438045e78826179c2f5866a83cf0334069803683cb07940f3866aa06301c424d8410a05f1a24346858aa05b150c23c407b80d601ea3ddc8030f7540ae0858130a053150c23e502790061e52812c08d0936113a80fc59f0d69163e04683cf203d162e2c780d70b15408e03584970825408603580fb00f5407e2328495089d407624b8410a037151c80cc3790d69405e1b990158a8e1ad20f4c1e904e11f4640387d0a027150c35a50118d42403e35e900d8fea402e4058808a01319e435150078cf61a8a802c2ef06fe0d9a801c1e9057e08b2800c54d098e147a217c3ff085d) (ReplayFast.packedGroup 6 0x44f2231c81700fa118c3da87f923b2262430e905f12f60af431880db05be21a28ecc5ff0cf21a8245ad1cd12e21e4c2bd881700fa22d48ec86570cbe1ad431988690c5209ac14591c70c8d4766361837d08c61ee43ae91d8916b47344b885790af6118c3da87f9102e01f42cf8647116a1b0c15e80db05be18cc434479388c61ed43fc88b50d81149e1b688d088c724e48e689710a4e021403f91ef094212dc486892107c2118c3c987a3207e456c4a751efa39a25c48eb85270b4922d634a8689116a401c4c451ed896e16928f4c7f9200d149e04080850a9615bc2ba895f129e131c29351e7825205fa8eec081010a479a8ebc081010a14f48f451cda3ba47343ad87b723ae47ae0e1883ea3af0204042854123d147368e680810106475c36151e992be479e8e28938a3bf187435651dda39a0204042808323ba20fc46891df12f618bc318892110d21b04361854b06fa0dac3ad87b70392148c476895f2066479622291e38cb2189a8efc8d123ba20fc33791df10d240cc0e488eca3c3438c38751dfa39a020404280830c6624842d686270d82477c36151dd91a24734040808500fe020c8ee897b0c5e18c4490886906f2029436086c30d6a358c8efc54b06fa11141b5895f0eb61edc29151dd9272020404280830cde1ad41bb8379113221a4176863306da24843ad85ad0f6e189c8e2844512bd40ee160903aa3b716b42ea51d786fa475a8ecc0810106475e1b588d0a3ab234444c91d385da0db28e8c2d7076d473634489890d2a19cc8e651cfa23e47243da51cd916a2344040808305de0db48e5c75923931fe435151c7893212f406d51c5898a1492880c2c12201470e033877d219242ac37b800f0435470629f8538a37f0f34208439186ca0e428ded0d50eed46ee1e38425237310148dbd14900ed1dee03284eb0fda1dec0a151b58b66189a768c545032d3b1e76885e31d8d013602680a88afb15f42668532a36706bc089816ca363177431c51af823205b28d6c4cd0a7a15ac29951ab81ca011422f8096a35305b40b8811b0a651d1e2dc8746a2ff13fc8bf51a5831646921ebc3d907ae19aa866c377063109a68668268a34f150c23b50afa15e086a8d2c1890d69468e24b8412a3431f6c3da851ea33f15e4360519d89fe05328cdc65f0d59466617b8318a32f127c20c5195890a1f328c9c3cd09fe40728c8c06d036a036a8c7c6930aea1b121dac3b5074146362d685d2a317178c36790caa313036425f518783720e828a7c2bd0372453a8c2c1310272043c18c51838b6618b28c0c3c3080545fe0a58033082145f61e883f6a2f7086c00b8404a2f316b4316517785da0d9a8bad10320d60d9a8b9c45f012945c618387430ed20ec28b7c75b0f6e147a8b6c0f7031611cc054516b89f21042771c1571dc545a615385df206e086a8b3c4eb0285459609581fd006d458e07690dca2c306d48afc4fd029d4576338866d06c11d8e3e68762a2b71a4c36050dd854a43728a8c5d107ed1ebe3d787e8a29b0f341fb50c7a18e1b8a893c2a5224d0f461e983d10cd545160d387cca277121c25551378d2615d43605133865e44c63a68740a2570a9413a912783ae437686e8266a1eb1f2c2cd50f1854e42fe0718043050242fa875c03b0dd3038c37450c5898a0f8426c46e98dd2024a1a4c4ff082d0d061a0866306911b3604286cca14f008c85350bf80fe42fa394c07f0e51430e03f914ca153019c85450b780ce42da405c67b21e9201e15a90f08e43038439045e780e2179a402c04f00f5002603480088ec3019c3b0426581060992401c485224d1fee04291448fe7124c89d47f1856644da3f7c06921d51fb624590c28fcf01c48a847e5890644c23f1c07f22651f8615690c480ef018c03b41618102058210cc0670431025e03f809684cf020c13341638102058a0b3c08102cd10160348404812701fc0494439810a10e2201c069080510260348408880f01a420341658102059210fc067043d0876033821c828701940a14437810a10da21dc0850875025603f8094813301fc04c4269810609a221ec08508791f6e3fd87ec8f5b1fec3d647518ff61d42388c8070e211f563f987d48e3f1fcc38f47cd900644aa3c3c8030fb51dbe40187868edb1dbc3b6475d8ede1d723a5c76f0e951c5e3b787168f971f343e547b78f9a1eda3d7c7cd0f5d1e963e687a48f0b1f343c247158f9a1c523e9c7e70fa51e0e3f387828da7202c36947658eca1f923ecc7650fb11f0e3b287c28f3b1d943ce47c18f821f8a3ebc7c10fad1efe3f087be8e331f8438c46cb900a1b2a3b8c8050ee11c76402871c8cab1fc432a47e98fde1952369c7e90ca9006636980188d971b2c00c50bd833642f2824c08b209140ee045903aa03b01c480e444f811a113a057c087015d02ae04380aa8bab19bc2ea431d8ce20c7218fc671063d08b6037822c84e3022c13841e9811607a2209c071082505260368148829f01b40a7415180da0542054c0870151029e04380a6815b021c056414d80da05320a5c06d0295176633785d88baf19bc2eb431b8ce20c6a190c67106410c6633883188d5b19b4356416f811205ba0b6c08902d905ce0448172882b01c420a441780e2105a208c071082140c61ea9030a00701bc80150b180da42c285ec081020605e40b047478b6e00da39ac7470fce)) (q (ReplayFast.packedGroup 6 0x4aac355928725820d74037806b004a006c43992c911d604d446f92b7259701c40358025003604d446f81251bb617846f152c9a5561a2435592b88f930bac09287c8a58f1d0c18452c1a5824aac34486ab250e4aea962c07100de01b40ab81591db24b0e77085e11dd14b06012801b25560d7409a86ab00da14344a7c15702b23ba4212894ea57f055c0ac8ee48f930c243a287c8a57b25bc0e688eaa57301c403785fa9ecf3d9c95c92bb9202073446c4f6780da055c7b352b980e201b42128f6182ae3d8295bc1251b9d4ad61bb9014925f150435a48df925e073446f52b380e201b40358f4f02ae389a958c06f00da0bdc1a352af80da01ac956cf5102ae38aa2fcc07100de16ac2fc52ab8d1241fa954c125210d4a9e15390a88013002410d52a5835e44fa3c5c2b504351dce3b9878aa54716cc2f952a188da43461e7844e8f1f1a5436146ed8556038c37b452d8a5a1d4a132c4390c721f043c7416186ca09dc1328161000a004c86842658e1a42d439886ed04ca001c04950d1854a434294fc1a3020e050a94ec0650356443a94dc4cf07bb0f743355299855a087a94bc6cf043504e60c08138a52b0de40c98ed1021a1d4a8b7c5b30c9a192c8da8629086a098c8b783669103056c1b445bf8e821d2c36988010b7e1a7a416c82d02420494513482d937a048c5a5481b9102206c092882c9103048c0908880a0ab0bbc0ae9054a5271a4436052918cee1a7a947c69b0cd5490e325864d24854a362a285a4a5171a541cb86c4a5131334299895f0a0d4a1e1af86aca50b111423d52838baa174c02f91d6a503154428f527f86f2029414e527d813a11e293dcfd51c62107c7ef52799c163e6c20f8f9ca4ef080c19050afa15e01da93ac08d010e40b2939c123210d49c634886c2a4df0a04753526d823e136a935c75906d149a634586aca49b150c92652678fd21e9426c496d8c6225b2932c54708f1498e046808b22f1498610585d4a4bf1fdc3a1910aa4bb049492dd0f9061149661b8923ca4af0bac0908308a4970dcc0438089249543f609090fd0611495624686faa4a705ec72e5251870e0e92927c7f70e86440a926c08d010e12dc23c524b8a8a064a924c4c509b541963439064a48f1d243d29086a48b1314092924389b64906184923f8e961e9a91ec08701160a72917c371245d46ee24491baa45f021c045922ea4770234045862aa45f0b5c14e4ef1a45e3bc291cc67b2471415e82b880ea46f48dc198523986621a8c91bc6db10014836338920ca46b154429052338db2136a918c7db101d21a61b888689de33bc40be8e8aa45f05e40bd8e6683d707ac0f6866aa45b47741bc80a8a45712241e384092453450c21e5227891a0f1c2f18408a44b021424587cca4470acc0d686f6a44319f435e521f85720a24901c1e304e1100608381a300ca1bd437b90b90d9643a4200821e80a3014403d48099a8618c4575433590121fd2196c32d0c9a0cd2785c2a705563c2a8fcc51b086d434613b90d0a3d71d94399511980b604d2868c09321a244628efc08b0582036a830c1190ea5263602f80368e5b0a94164872d2231262624885dd080925ee27c8971893e105a4afc49b23f1253e77384f91dc124e617b8377063524860d882c107411b761c386dc921b151c052819691db0af41d548d18986441426d88998f46203a434c2d7077d20fe10183188a4f19d48514463899a14d209cc10d02d904ce09c801f02650d6e49c835b107e149c4c4808100fe118c4b88509129e048c261817f20c2136a231d1eb06b721a44af892112e224e4231898d0aa2021404091f70f6a1eb43d185271312234447684c523ea1364901894f0d1a243409283e5113225ec1ad91dea407118c4c6867f02a613c2490c527131221a44af88d111da0dcc231898d01020214284894f127219fc2ad91c523ea1edc092881111321afc1ad837d07712346293898908c626340408085039a25c4284894f127219fc2ad91c50f6e204435f838111a121a690f837910d218cc49084452405487e2a08527131247fe33686b4a3f30f5420951ef814a0a821fcc2071add0fc61f8802307f1477607b80aaa3af0f3c1f94d6f8c3a476a6b1c4452359149e231898d0a4e1e4e3fb907a8a4f1ecc293897b08c6263404080850c5e24843c991d70a7e47e44b847938eae149c4bd863110d21e4c31789210f6647bc042807f23ba257c8ff89390d6a19c46b78d6311320294094883ea43b130c3d084d8a3b30e041b545279272149c8ec892107c224328ecc08523b21fdc3d980811272471490d895e8a4f47643fb808112721e843ab80830a4e136290dc5ad2433111431352178d36141a90ac69b0689484e1718642a4230b8c1de520f85d60e14198520d86de1ad2905c2f7063948263ac87452215481e2a58534a3ff18bc8ff52058f461d62901c63112f648062d68626a3ff111449051ef823e47bc49c51fd8a7e111429951fb8f8e166a8fcc95f23ef154429151f5810202148e291f3898a41de83b87b4a3e3194c1b651ef8102020c8ec87f70eae1e8426d85278ca6149a8ecc46320f626328eac2c1074d47363e387c90f421fe426d864b0d4516be2d885af006d44f626d811f032d22d633786b48f270204041837523a9118e8e689710f2615d44a785790af622d449084b70c82118c3234817859e) (ReplayFast.packedGroup 6 0x25441288e2092a301b40358dfb033a3564012801b01da3cbc035806f1c260a9c35580711c923564060801b1e2e1ad418a922d1caa0d846e384910bc60c8c03f90b6902b139c00a806b0052006c40a89511c9e106c276c4ed1c81254600a92d70b3a1f3c463c025003619c409a485fa216231a40ac4e700d601c496b8e490b3a00546ab87ce89cf4b5c038806d09ce10a420f8f6100e201b42d081571ec5139e00a84e725ad1fc687c910a8f9f20f435a46ef8052006c276cf1707e5139e01480250036139c1fb83f3026a04c433792b489cf01c403684e708463d62273cf0b0b42055c7ae43cb9c5e107471243c986f2217a192c7f70e8641a200ac01503b701ac0388ee11bb500567a180d301820054211841f084a076c79c8f2d1e7a168425f845108ca3cdc77592c512dd076e00a841f03b60c943778264864b108c03681571dc9076e00a842300da076c0ab8ee683b701b42d092be802b00540ed8509071d076e00a806b1bc2138c035806f1b9e01b46e48d4b1baa14542ba856b0b3a16846ef819d01de4af4241832b25a61ad46e58081020e1fc485c8dd706464b3200ac06b1bc24b8c035806f1b9e01b46e48dd501a606742d08ddf1e4e4af42418421083603bc355801507fe139c27681db06560c9403f8085010236e46ee8dcb0a5e4a82195c06b00de373c15382511ba5076e0358dd50d5601bc6e781d503ba076c6e687cf0fea17442e6869f12fd0c960ce90a883b707740ed86d2802b01ac0378dcf00da3724030881512a200540358de4802b178c15a86f72192102400a83cb079242e419583251e931a7c36987f49e8f1b6434f4f438b2e4b5a797c6b5241a0dcc09748eb80e201bc2ff85dd0bee073490988ea9c7f107471f4e459cae10747224f2983e201bc03582569e2f009400d813502623c4e33892b48f0b1e143ff4f0f854e018488790ab1fb60862785c1571eb53c1e0ab8f429cfb01c4036806102ae39f47a487291e8d3c16038806d1ec13bfe3c487229ddf1d0c1864eeb878e122406980cf0bb64ae42c9859109c6145c8a184089dc301b42fdc1571dc117de2fd865f0bed3b8e1258efc8fc7094478a46ef8052006c33783f71ad9099606980c1097e3b8c0378f051e5e178c15a849108a21bbc1328f288ddf01bc782863f1e2603a479782b508a20344013846708d21ad4734807f1dde09c4787827721961bbc3f14ee388a218fc23284711dc63baa777c0cf00c20094139837902da3bfc7318f171dde00ec15a87209dff01b403080e9054e4304165873921aa1f8c0ce8e589dd701bc03680611dfe3b647838e5f01d23c2c244803b1dd609cc0ce90c29dd7034401382710c553b8e0368ee302ae3baa771c06d1dc6122496c52ef82ae3d32976c41f1fa14546014801b22a14bae0088408a5d306240534139819e04e27dccfb904ee3f02973c17d02f23a3a972c6a50db240fa971c38f0a253d660ab8f58a5c319d435d52df814a11f296ec1d5254d4ae634892b8a287450c21b52db8702424296cc2b50bc609961e38264a5af0e3c28a52d5878e10da969c0cf004a1d4a968c18502d94b3606880cf25994b3e1288646a59b0ecc1d452cb862a0dcc1b052c98e860c1a92fd25f0d494b069608db902f6372a960c17d02f236f28b8c2b51c6121ce7da8e26871f188c439838f2576009400d9171256e054c95e813506ba01c40358e27084238ba95ec07100d6378c2108ddaa3730d5c9554007802e001c8dc52b780e201b40358dfd084237d28b8c07100da10b42118f6582ae3d927ffc6890d593ff629f920c9e4f01c47fe842308523c9a7fec07100d6376c20d8dd8929f01b4035894e90e7188c4394fdb827a04ec3684fb5884610a47e74fb38dbe1dd4201487390e63d4e34783550d5921ce7a9835f071e01ac35688731fb6108c2108e529ea722a47d9806d250e0d7c4398f529f6704fc47d868d250d3da609284e09ecf0bac8b8487381a6033c34686890b250e3e036806b10e63da47d9838f107a253e2fc8dd500da01ac46fc1531be120f6012801b02620ddc09a45f982ae056476e438f90e6033c0698f690b2613ec7d986ab01823ed47b384bf071e0d7c036894f25750e3e7da807100de01ac014801b107a378c6e78ddb0bc20e3c95d841d1bb20fdc2fc92bc871f01b40358dc900de373c06880cf004a009c1d6837106e60ecc138816d1bae37446e58327071d20f641e836f06e6206a41ec66d1079225e10f8701028520f6038806f00da01ac014801b11be4aec0a98125024637ac6fa8dfd0bc210746f983f70bf2225c95a883c9ecf1aac036806b06be3d9c7fdcdf902a6377a7dac02500360c5409a4fb381a6033c2c8866d1f6a1aac7d9835f20ce00a400d83f31ece01c40358e511c8e38fc20e92ba9f67034c0608fb29f6b19b406980c1255e3ece83384be9ed31434346907f00d619b406980c1004a006c3558f691c9e3ed47d984be9ed30d7c0ab807100da3da47b1842525753ed6036806b1bf6054c6f04fb382624ad409a4faf9ff63ecc7d785dd1f693fee7ff8ffb0bbe3ff27ffc5e10bc63ffa7edc0711fb543d635f90f510214aae34786ac921b0e1483983b10eda204a446c379121921ce96092ab0d121aac943835d00e201bc43981cd111a4adc96585fb25794ade037806d00d6009400d8deb02a604d46e748738d12))) (q (q (ReplayFast.packedGroup 6 0x1f3242dc015023e253a238c0d30182006c23884bf245a04e435a44758052006c23a83f290af0a04049483d907a10a42158ff8907b3fcc2168ff4902b090c2ea47ed8856369a03ac01502b201d2132c59704c91f8e29f84788f9f099441a4729819e009496845fb8b461ad2200c153002909962cc92d683b705f40708094827300a400d8de080eb01ac038801500da054c6fa401581a60304038806b00ea076c09c8401097e00541328f171bb50996038806f00d61f8c1328e0d1c8617842fb8e4511d625ba1e5c5e1054e03b48e184090022005c95342658fc6034c06084bf00d6107478b8de2802b10040ed8075002a01c4037806d00d6018400d8d531baa389c7058df11c4a123c1e581ab09d60f0c31f917124f638742f184090efe09946e2916d0d6a375c8c582911c3510060ed807500e201ac2008e271c4a106c715440180ea076c19586ab02721452195c07100d60cac71e8e47084e392a195c4dd1c86106c728426580fe0a9c07186fc827309940ed8075002a01c403581a10272354c6ea8e271c4a123c20d83c31c56168c19584010bf63712200c06b00c201fc07091710df90cae03580711c4e01b46f884eb091e1dfc20485e31c6104e60ed807500e201ac195840102721f3c6ed45fb8d6a38846eb413980ea076c09c8401804a006c2d1854502621002276c06d00d637cc20d8df889bb108471f413980ea076c195801504ca04e435a440180d63c9c6ef432b80d6009400d8671026a352a09cc0d100da01ac0308027065604e46f98dc91bfa0c546e386ab049638840bb8189259637a412882711b760c8c0258def0e5237b2195c06b083a137209cc06b0272092c200413989d6152c35985a5091e030400d84ed0272094491684690bf60cac18a81891b8d0cae0d0806b00c20cac6e98ddd01da021486045fb81a201ac01382731bae37346e9827104ea3742276c06b080320f46f1413988020944068806b004e374c70f8e071b86388409c827109d9100603580ed054e205420084dd907a3762200c0cf00d6018401283c302720de41ba8dc702da37346dc8dcb03aa012c03f8fdb080104e642d81390bae215c1f2886484cb076c03a807100de01ac7078dcf1c1a106c70885a3107a01ac0378d4f0d69076e038806f00da076c7838265007e10ac0ed807100da13743f685fb118d371e012801b025d231e0ab8f4e8bf701c40368f650b4601c403685fb0d560344012801b004e231c35a83151c4204bc6eb825102ee4b2c13883231cf91fb6132842b03b64acc038806d0fc63d9226ec2650852076c78240978502025a132c07100ea076c0368f5883b7099426e84b703b51376212841f00ea01b426e81571ebe1f8e35585148ddf0c8c85b44dd80da4bba0edc41f00ea076c03681571dbd076e211841f00ea01b40ed8f0a84cb108c20f807500da3c2a0edc8c701a6030425f85a30f9d01d6014801b07e63c5c03a41378f42137203ac6ef00ea01ac09b84b71bbd04de09b801503b61bbc0ab806b08a201b46e48ee5084a11c47748e59034209941288eda84cb01b40358dc901be00ec2128ee900de3b640308dc704963b5a03ac6ef00d6076c27383df002a01b403a84eb1b923b9421282651dd101d6377801503b6123c09b84e707be01bc03687ed084a37941328ee51e1206ac3f18e6f08da3cd41e382511e2a021415380e900c21bdc03a90c91e1e1024009821721711f8e27383df04ca11443f180df007601bc78480611b8e3b8a6f2c7ed08a2123c79c84651e6e0f1c6f292c5081137963bb878908711fb60358451091e01bc03680611bbe37246e78e4908ca11c40d58ddd1b720f1c6f28de30bc21fb43bb8789086e145c28d92d31b953796035806f1b9e018431f8de51ba6489c86486ec9c9301fc0428db908da3772377c1db084604dc210806b002a01b46e484eb08a2123c377806b1bc60cac0368dc90356034c03080ef095a1e543dd92250f9a158c6ee807f0a2e4a846dc46ef8b3200520edc6ef03b538260ea8218910f1b64352413980e201b4332865f0a0d04de27383df002a01c4014801b026e39241f983f708ca382478e813900d601c47eb854b00de3df429b851b1252187c12e81f1041613844438e538f4e1d2c1864e099c9204dc03580151ca63754035802900360fcc2328e2908a2139c72a8e2f22a218fc7948e089cab0f1c035806d1be201bc705848f00c217843f687770f1210dc28d8e01027304e435a4e538052006c1f98f17084a3924014801b07e611c4228801500de01b40308edd1e02399479081ab0076037c8a88efb1b8e18fc7884e4f9baa3c742118f1e9c934abc959806b0846392209bc0711c9e04dc3778f1c9c9f01ac724c6ef1ba904de014801b07e614fc969846b0a8e11bc35980150a9601c403680250846109478f8f511fc23e047f1813709d6146c8a883191286390633486630a0d3886012801b06ea0de40974e1983b242a2709c2ad219538161319004866b0cd48884de18a860fca39cc71d0e71371e15381d50502371a6ebc0c100364ba26e3d0c3012e0ff43758dbfa1d2086a4bfc04321852056068806b004e09cc13888151b7e09d46e04951a1b641a240ac27705023812276c27b1c31139e014801b0cde0fda00ad2d7002a01c403580290036139c40a85a10b4638b472489511ca61074276495180d6) (ReplayFast.packedGroup 6 0x4b36347862306ae1ab2965c6890d814b162508646a57b015c05752b78bfe484a95ac1f525670bac18343dd87b60f72957c6ad046e190a953c6230c814a9602b80a8a45b0bac91652a18926430294cc2c505314a563009290a50b04a479ad2431e6949ee07b80a8a4ab04a49218ee0a45b07c418352258c3e174a708c5ab1c21488e24a86468e53185c39451fb825241f683e84de92030054480510985d644228f0c82123ce230a8e5d1e723c220d2772c07f01023a5c7478ee506b617743108e94a39304a48fa51b18d2619aa8c5c68b0bf945ce885830905d62e028b8c6970bf9386e1b88e1aa2db0574507428b8516191a770cee10d45423684686a4a2cb070c4fe51518cea47228a1c015121d44f600a88d8a1f305748e950f383620e9a865c7b323f5430e0ad91d2a16700cc0118134a0bb02941bc905b9eca1a925b9d29116e5414e0188752a05719d47fac12521453fce16c82a09fc31a041c286bc9faf047c7bec15b03293d962a387f70f4244f27b1c4b71dc53d8640b86469ebf04a47ac4f5da0d645da7adc381222241648bb4f59a21642348884f438d2217f279bc1af022605ba79ac6a31e5f1fdc794c7431e4f1e846f64f17a47e136a787d00120ba421a785d1090d493c1630a85d29dd71fdc3524ee58c2616ac7724dfd8c4237f2773d1f31dbd3b9634585f29dc70b643234ee19dde1fda76fc4c525013b6e268866a9daf131476b91c49db313149408ed7a0ba136273ec551066939562a8890c9ca7181c19a4e498d26144a722c123214538fe82d86a085b70b6c1504e31a3a641ac8814e21870230d270fc3e5207d386e16b82a09c2318542ea4325864a401a706c2dd0c8d381e33a91ca9c070e048734dff802a21da6fec2070bb137ee10385d49bf300544124df79ca613826fac01511ed37ce30f85d49be3445435e4def8c3e17626f6d07d09b537ae33a867b15fd37a62a2929482c30aa40b046dd8d021b726f3c20922c91bb603f86ec9bcb019c911477b83561dea1c8c2af0721378624891b09bbb03ec40246d189421b4204bc043012d137621284dc9bb314fc942480381ca45ca3fdc0ef1005063e076818e8fe712243fd41ad835a1fca3f7c2b10fdd076e02081da9baf151c96f4dd382264a926e8c38520e536ee07b922c9a9b178c1ad44e78366139a0f4c2bf03d123ae02b821291a31864209485b906a233a42bc5e3000d20d6040808323a51f3e24f84f9237d1e2e82983088db31b6480447298d164a1a390c3970f1d002634986c2800f001c00446eb83b24a62368c42310791b36597852d994e04a450744ed82522342274cd1107ce33d2273c11b0a5913960ea82b304310136079804c88eb013c8154471879a4072237c11b0a621d4a21bc11321e510062db84430c4d0f262a2901885e306d41d441e183c208b2132c059014d04e6029807a80eb18047a440618bc61e2a00ac01502b204e4200807501a60304014801b00c212fc1f98dce80c30054200806d00d609946dd817d0082018409c8075023e11440ed86e70ede0bc43e78df9079211bc2338df31bee0f0c2448438879301ac0368d4d0d690bc62a3819684cb01ac200806d1a9a018409c807504ca373c23a86b4852306840cf833484cb01ac0368d4d01a6030425f81dd88e61ad2030c1390802216c03a801501a6033c060806f00da01ac03081dd07be107c024841d09da37ac1488dfd097e09442288def1bfe03b415384910bc6099439484691bce37dc081817903361b3428d92550a2e37ec35b859084cb01ac036806f1bd609446f782a701da114414886b300c236ec23d817d0e42139c6f381a125a614bc6fd41dd827201b4035840100ea005406980c102b237cc0ee8df9097e11c422884651b7637dc0208489078e076c373876f08710776035840100da01bc6f5885b00ea005424192b704ca03bc1258de9008e07541288def054e07746dd87290da2379c1bc817910690776132801502fa0a041e487ce827300540ac81390b4201b4035840100ea00546a68dfb034217ec17888eb03ba36ea178c48f00da01ac060801b08e248b43948df308a211a46f383c31bee040c0bc851b086e42cc0b141dd80da01ac200813900ea216c2d08dfb0342123c2cb8015008203840be84e71bfa01ac200806d00de37ac03a85e1091e07746f481d521520ad46ff41dd80d61004036806f1bd601d42f0848f10b601841218def07960a9c95384e909ca02f485b82f103ba195438c86db03a20ebc19844e780d601b40378deb00c209446f782a70dea435442b824b1bd104e620080751b9e139c09c80150d6a1bac1bc837510351bae2008dd100ea373c273813900da01ac6fc885b256e00541288def00de37ac1258de903aa1ad402380f1054e120c014801b0da236ec14083f308a20fdc04b85bb0dd61c7c0fc46d185220304036806b00c2006c39480ab1bce11b40818df7078e066c368429181a201b40358027010601fc6f682911b75374603a806d002a047c21192be9b9f01b4276841f08463d6a6e6c66d0a29372e32d86570a0d372626284d885230a441384dc78e4608626e1c6d70d4937062d085170b192056128881492df14bc0b748eb810201fc04180d1019e01ac012802711d636f46e0827106f205b2475c081010a0304035801b0e5248b42348e0288e3139c23848658556)) (q (ReplayFast.packedGroup 6 0x3fda45bc90112ea154c2a88942915b206c480801522860e3c344889b91f6154c488485f8eae0d9a40dc6930d2e1a6c346881b130e226c49d8025003604d409288b7131e0344067807100de234c1d5910b070e1d047818f232016178c910481b9bfe1a6c40d92f31159206e33989010d461fdc3a1869310360dcca19885f0fee1e844949325127d24a62a890fe90bf19cc35187f70e8624a4092885ea8670dcc32b892e9037206c834543185da1b4aa17ce0b0bc6389a919d2330d3d50b6177837f065d50ae16e8642872306941c85397814a4e5a9bec36f26f9025e071809691bf14f446f53898a824e227edc0651fb5505616c820304c14aa629e9414a4834aa41769240a853055c219503d80ba40f4098542786f24e6aa12c203054120fe1ba883ea8474a4c9388611229e190aa10c1292215507e1ba86b487e701741f9541d8af61692a0dc2ed2833048492d541787360e6406d54158ade1692930c5ab24c1504e2a8907285b7026c16d54118c5207a42fe540f86f202941038ff2a81b4ff430f92d10a29502e0a283469db74ee476d540987de4c7aa03c66f2095501610391daa8070dcc856416181c605829cac54127295006333865f06894ffe11081eea7fb187c9fc4ed186e63b429fdc01b00520fca9fcc5ad250648029fbc1b9074d4e569ca85390afa06cc06d53f5892a12fa996c74326594fce0cb8193021a44629e5c05d0269034e9e58c928183030406984bea6771a6c99d53f1969237245ad53efa7c6191a46fc56b08c517e62fc88df1ba94fb66e48a9ea7d709d41d8526f84ea45da7dbc1e927053e267db926f1f11414e8298270a7b302349ec53e9870a0e0453553e787020da29f2c37f15fd4e0e2fb938320614e260b593888e4b1c9429b53e3857218a29f0c2b904e14cf6061933ca7bf06bc0a54803808a200a9eec1af022605229edc1b10ea54f661e78036978b2f145e643db87b6113a9ebc347068606d40a553d58b5a18a29d3c6bf20e64e9a9b9c0c326e514663ab87eb0a320da29e9c37d24294f460a38346a79f127c20953cd8d02483a9e5cc3d06fe2f9a9e4d06d22054a3e17b928ea2634acc898920ea76b05a429a52378cea48dc83d53a1a7424ed29e3c38116ed4f166358381183d4f0e08b866aa78310842168e269db71a6c76d412b825600da9dfcdc915b54ef617c82fb006d4ee617e93b8a77713349ca53b985fe00da9dbc499097d403e33a900ea76b2fe41c38b96a7670e0435f911506d525d64ba89630a9a254a9d8c69b09a20bfc33544ef898e156c27753af8a8a1ad29d6cc2122062d429d5c0a524c94ea633483429be30e046f8836a96fb0e041c28b7ca74f19f45f153a587020d9a9d1cbed070e2e2a9d0c38507022e129cfc147242d4e7663e855119094e6e2a291fe8223043c088866aa7330bfc1a153978a8e11ea9cac5410a654e4e88183811eb94e4617682eb16fd4e3e9279110a71b4cac8ff8541089d4e2e04d81929bd3036c04d8de8a713135429a538795e20e1c58053858a8a40ca182c30509bd4e0e34b85f4a703310c09f8b86a6ff0f3420a537d86b242b29bdd36506314de61c283b0a6ef13142618c6ea6e30f9c9b853758aea4a4a256d11309594dce0638594a6e30f9464f4ac9898a2b2225cc4b90962036a9b7c5cb1b914db63178abca6d718bc59c53698c5e2b1a9b3d051077d16fe33d85bea1ff1fd4805909106fa43fa8a8d10522a2203a9b2c1fd041200da9b1c2eb2116170c2de8f0aa6c34a4c321914f0c814c663b786e68b7f0bac36992670b7e1fd418385c90d3d422e33d908aa023153498c90110f694d7e91f84dea6bb44c4184535b87ce0f9464c5359817a1efc2b1535785d60494184535585d61a1c3ed535382b606429a8c623250d4d3e2d487eaa69b0f9466c534b9ba241b4959534987ca37229a3c021006204d23dac7b520e94d161ae8ffea60f131c2a69307223d49060929240a6870bac9225341824a4bc299fc0c70b25403e80786a2a39f19e48e7501187be404299ec0d7097d4c1606c80092363163436344cf899e46c2800d3052001432e865851ea677133c33553398d5a4cde346850ca0e341c46e447b58f6a4cd63d18dc8a09b131c2a6904ca667152c28353318a8247fa997c621250d4b5e09292d6a65b0494186532b8a8e47fa994c3e1207d4c9e250854b0b354c960929248a647152c3625043a0861a8a990c021006a0fca91ac4c524694c7e30f820d0bb14c76175867b065d4c6e33a867b0cee2f9298cd11f0a9a432a98bc49d25954c5698a8b610a9a2d6298ac5530aa22d4a5b9d11116e54c4e063858ca62319ec33c8b8c978b131c5e2530f81b2163230ac699045216ac30a85f4a61b056c292530b8c361ab2984c28325654c1e3da87ad20994c163d687b49ecf07d47b3508da11a0c32981c2d304ad4c0604885b08f1712942cd45b185d604843c5817e83ff16c40ff85d49e0b16ac782464d8c9a3c2a97fc0ed25b92b262638ac88daf1b5c35052fd858a191a97dd04322214be61c28f66a133151c84c52f7824a136a97ac3e509b1422e17587eb21154bce0928f34a5e3490427052ef8fae1df2974c2eb0d0a1b4a844c37d21114b8e633863115354b7e34c83469e2f130c78b9068a5b307d4884d109200d4b5e92092a8a5a70b8c32352d1896e19028a3c2e5228d) (ReplayFast.packedGroup 6 0x24345d145938c824b842d0859292970e149e34917978230841bf8c6c920b30945e5837f18ed226e359889a91b34f8c32145938d1a198424c902f0b264cf40d99260916f18c43178aa8913748341b98132913322646e448538c6229ba41ec3811705183e211841b1c85143e94183f08183008401a83f68053190401485a1002a03042d18028818300a497084b711ea030400d869d23fe36ec287891111b20344067806b074e22fc1c08e391d863fc4317860e8a1f244406880cf0cda3d4c8198373115222fc1d58853104a0e1c0488ec2818300a400a80c1096e4fec47a918d094b18bc48240c180524b842848015018214f4195c54b0b49030648888fb0ab623f2014c0710052006c9708901071e535c345868d0a1e22dc44d80c123360fd4195883d094a13ac6e744a5929a245c252894b07c6180c7fb54d7871e152c480807100da0054488889b0aa2141c26688fc916f0e3c2a586610d1a47f445b52e1a4764b8496586410a9616841c754d5898a048c26d54d3a00e416480254d18d3a1452392c01d005a1c92a67c377299b19c49d7472585b2084a066c0cd0192023404487249df309ec13b8ef8a2930b6432147d98076452406f460f8076183c06f87d90dc9532e0ab8f4aa5cf055478c52538bfe109441e4eeda4a63bb2726c5e11c993ee67dc8eb4913f4b9c44f54c9803a02fc03d54c79cba172473454c58b2614f429c54c3811a022c31654c189c6052a8e8c37123a152fe871893aa5471a44951428b851618a2a5ec95f234611e2a5dc03500660c02a37c2d922a9470601984d3238251bc29954b986ea080c14c54b78afe456a3d6c67f027e0e141d887ad0ed552d62a591fca96719b428852c98fa24b2432885cca1b719ec86d92b2a96318bc64a54af854e086a506cca502522832a56c5a925d152ae32c8628a95304a450954a78b0e1b02a52ca430252341a8a6c66f2299528e3178c9ea94328ac09289c0a93f18bc67a549d8c5e287aa4dc66d0ce252660928b70a5c319049708642a92f3e947aa83271f994a661bf90050762098c94c549583721632a49c2c1230d45d61769174a92313e4818548f86e20e5c8e84edb9db600daa11c61128461902a46c6930b121b1212cc36104b1522e24e91b483a316640e850bf875e0aa485f52e1a596453c82f50458aa24b823b9c6790a9a41121f4c3c508721dcc1f45489870e0bbc1b354878b6618a281bc28101c640daa42c46900aa4772a41c34f2331469e25b91a6a9031ac43578190a8ff3f242f08f98a75319849d454598bc251627bcc08301023de2a3ecc9117ee0e1c5ca48578922215a06fc0df00ed51ee0cf80ef0df93bd624b84168ecf40141bf87668f5b1d443d683310ca613ca779c17902fa3a3244fc89f1cd5260e0bd8ef2913f05ec77a486d930621b40fa889e8e7b074438c873ca7370dcc9cd5479820e058aa3bc373032551d60f58270a4230d4c9084f3d9e7a13ac79943d387a60fd2a39c1eb209151a600f9468a8e30bbc1b4546f836605b2a36c1b7029d51ae04180811d0d1cb60eb82750e5951a601983f4a8cf03e43245465806a00cc18083d0a8c7054c7324613948207344ff45d5942a28342a88a0a8b5716ac30985d4a7bf044c9ef5461809e04d2a2fc14f029a030ca2ec01f00f5516e24d83d5083151668e1840528af0044950c01721510a9615292a0a8ab515464381c3140551560e681c11489514e24984870b355146249863ca89f01940338332a89b0dc416b8298a6bb456412b52c7953e2a64930c4452381483e29e856f0a69431e085814c958304949634abf81d2431c03b46d98db240fa4a9d103150d13c62788ac51552181c9fe8ac089e351341af8a9909e22aec28481cd157d13c6a26926114b22ae4261835714e2049409f82eb0d0e483c1848ac70e821a243a687a90662254c278520f85d60d7c54c813f26ba483aa26cab90bfe1ab43468abb0d162b0c3478a710ce6197c9308a5909862aa409f81250c060ffc56084f30ba61eac1ef8136a4c317fc9308ac523362b041ae86ad0d162b0c3018aa8a3370d74105919b0ba9512609184e0a4c34984a248ac2a4c317fc9308ac10c0e2aa2a25c5b30cd551263028aa8a46348c435f5447893a113a3dec56302c61c1c3de45f58b6617d2a22c55f0179510e1319176a883488c31350ed897643b295dc36f25751ca639489e8a87f0b8ca1cc61f0c851ca6a1f8a3f13f61ca43fb8743287a07c41059438a87f50fc4fd444d889a14caa1fc7290fee1d0c9be89bb288207c4a1f54418e521fdc31889a126fa26ec1b882e30eae0a64131886906a6274ca20838713d151068bb89e8a87f440c4f4543d8c3e476a394c729148250ec52191110c0a2832a1dc2e321a550e688189ba8e531ca452192b7222150de2ff8642a86b0d7c1df54338bfe476a991c34d21054aee1a69198a48f0dc416e83baa2cf017c9ec51318d0244c282bc68120ae41ca896c0f10955447e031912ca1ff040c0cd816283db09c40f686269e4706ac8b340a981ee125423480a90046113a013c06f00d6006c01382e304ae097c30f82129e070dcc998498fa48e442a4a9c37d264522b61bf893a91030bbc440450f8a1e005495d481b8d361a544a9450f903622b434e850e930f057488f4975825241a249fc2eb283124ee17683689253056c87b48d3883e)))) (q (q (q (ReplayFast.packedGroup 6 0x518a39cc04b1cde120c07781571b72464c72f82b3043e1c762f094d88097012c7318349017750a46dc404b869236e407691931cbe0a9ca788e7300ce06640618de11cba012c0ea915300f6531c2ec8023120e1c7439d873721d21f3410d80bb0bb6408c735471d81da464c72f82a7031e0b3473381c103620634507404b869236e48a994f11ce6531c8c98e5f1cba0754a7883491b7203b41538e73018639a439c804b083a3984735807b0042008c81185db04361c8c874871d0e7607e40c782732092399a272c4e51cb953c61a494efa50636e2a76c2b329dd52e6a7e8e74817702ec8c98e5f0bc2123c10e8e71036e06e472c83271ccd464ea7c8349869239d2894c2ab059928a6a5c8e72869353f45148e731cca0d2411f8e5e8693035ca7e81571cb2039c0cc8063036a399c15b81af1cb6020488787c1036e39c435c94510bb6178c1a48e6a945344a472f87d5056a06640739193145144a60318073033253dca7894ed1cb2399c0d78e5b0102039c3e68e650e6e44a2a7ec4910926123473587dd8fba39c28c9c425085610b47358e69232639baa7dc4eb080d53e69778db8a9ef4bbca7354f59cc653ce11b8e64a25308dc8948e62a9e336e415b94ef9cce53b60da87d582ae3962075c2b508fe127c24b849b0c7639c47378e6d085a03ac3ea8557095d05460da81508c1339a41e18608a9d708e41208e630f0e39ca977c23d1cc91ce60ec82ad1cd23974a63804b04ea4bbc39c81f8a15f094473250358856225e20983cd1cd1087e0d48065064e003437b90b921d2004c10f400d801a003c44b40f181e20a8c16182c11cbe39848578e5d1c2640d4977529f85460aec15e8e5f1cce07641938701843e1c0494f54e989f239c29e1c1152785539e0ab8db8a9cb055ca71c1491cb1535e27184eb29ad409e2429026a98b53142ca54e1876a3992a6fc06b01f2036aa6ec4230b4239ba4c6c083055e1bda1e8c3d113190cee732833b1cb1536e0db814aa9b34a0c73954d782a23962a5cc2531cc551f60758076a8cb398ca14c24f1cc94fee07884aea5df09d416551eb86763992304c5dd1cd2531c20e898925de1822158c2b104ce47ac31c4e19810638629f6c9211cb542be9f190aea7d3005c03053e381e20ad42118856a52f177c15393c7001e4a5a9e3c2a700ce42a486081d303b209cc8248e609453177c0018a28a15f36e46f0c2491cc9000e001800f215d1f76a488e6c8fab021424086f28f0f0aac2ee84830fba0aac07887870596177421087d50c6218223c3c2ab0e6e1e1c6f053b589fa39c29b4c19b27ba396a963c0611cd54a0e12a8e64a317178c1e18491081145ce904893a8e7b0ebc0cf873ca29b0de404d81968df3036c37c86c0a2270b9432480fb04c1316650d81c118b1432e3189368a0ef41dc6c6509785b252e283bc631105938867108c8aa03f319c1c08c1c9fe33d9c7f886311fed30eea3e8c3b06fe2f927fbcbe1191a0dfc61b4ff18c623e467c88b93070e2fd27c8c38507022e0241ed47d070a20f27b3cf6714da2a0c1c38aa69ecf4fa4540837f15293d5e07890dc9dcf078413040d3a742034a721d00717c138e65c8838717e5373e6358a0102522c8a6ddcae7158b18bc5624d8d9b1a267409289909b1b04840918a5a9b1315049da4cc58a8e11da63bc0ed2255309627f815582aa35d2514c2b50de51c96392829e929b25342ef85e11b6525366c685dd1b1112ae88984aa921b01648a647c9879e0fda3c0c68b0be9164e5148125137d00a601486428603049409189c2830303dc23993b680531904014866d203e1ad407e93b708ce189c31585b905b24f82066c1ed0c5500a6320854b25c2164c35685a103020c04966928706ba143427e84f9019a1f240148781129a24345eac1cd18cd25366328b4917760e146e882eb20ae20343a1910c921b0734634890d0c063102486c3a327463c940a98f568f0331b40e68d0880531f2418085930c821684356850d09f2033427e835d250e4b340c084a10a964b8401487808f93164c35687c7a3b6090c32147818f921e043e38125039a2c923e3c12516d11e0648687810f8e166c6a08cc50c060f94a148ee8921b1d0c3d084db09c2194c1f2830916691f2669e8be116de1f242cd489b898a41dc28f40cd8b66462a014c5930c821684356850d06ba4a1c96686b3093212842a5802925c2190c16280fd04860b6416980cd23b616044a6889b121a166c3e387a117962e4c63d9343163d2f2e31883e527d9243655086311901226e48681cd17a90c561c0838516fd03362c880cd01b50c062c992ae830346e40c0425b898a432a0c0c6410b261ab46ee83150cda060402e93cb28ca04442d683f6830346342c986ad11360c54099818903020de432085a10a1a13d408f86b309324b843368bcb0042007c02d830104b619aa5e5d18d0b261ab444d8315026606240c083790c82168428684f5023e1acc24c92e10cda04d401881110426096e2d9825b0b22498484b84be84b712842a580d5267a08b4228847b04b610d4162894d179630941d18c8118ca2c746438b9115422fcc1f281f5070e3e42612cc251a7a2f6c6198ae516d20dfc7b34c25921a2f565ea863114f12f2e0e6859b0f8e1d0c5e59173163d2f2e31892c715363b9c553494d929a07346248b838c622a5a4a6ccc5188e) (ReplayFast.packedGroup 6 0x44c39182690bb6384a134c1130e4602cc08b8e630576397c15c8e6103b24b1c05980d90e5d044e0898e5b0166045c73182bd1cce0ae473083650576397c0ec83d504d1045e1e38e6b022e397c05980d90066089c27f8418878f045c72f83f51b72018c0898e5b01660b0c73380ed078e02041ea8491221e1cfc1d780ed22510fd60898e5b0166045c72f82c31cce0afc73083651cce0ebc076872d0466397208bc0ed022e39c424983c700ce044c72d808107aa1bdc864910f2156012c1fa8e6b0bc6018485b801706461024271814e87eb02cc06c804b22fd071e01f8896822f00cc0e38487092239bc08b8e6a838f03b41e381131cb602041ea80b301b200cc02581c71cd6178c85b832322bd0f1e089819b1cb5071e2828410816710f47358e75006602cc24984871ce239bc08bc505203902ce0898e5b0336045c73a802b004a012c0e380db01ba0f1c72f806701020f5488787c1016618f208bc43d1cd6045c73685db09fe516a059c1131cb6066c0e3843d1cd600cc35b80b30bb6104a059c3c71cbe044c72d808107aa00ac012804b038e036c06e80b307ea399a21ece750056009402581c701b603740598e67078e397c03381131cb602041ea85e30922066c88790b70f820c8c38e863c822f39d401580250096071c06d80dd078e397c03381131cb602041ea848d087a1adc08b8e6b0bc6066c37d4117887a071c08b81150066357c29d84190d22512a29dc43d0d6e39d4246802b004a012c0e380db01ba0f1c72f80670226396c040811507aa138c81c8e71034e146c05e87bf0ad110f602580b31cce10f40a283aa887b14ec7358e75091a10d401580250096071c06d80dd0166399c1e38e5f0226396c08b83d5006610642ed843d298a39c229dce75078e397c2f1802b004a012c0e380db01ba02cc73383c71cbe044c72d83d5091210f4738819b010242dc1919160887b02040d383f5a26a42da0e3c1c7078e044c08b80ef1cde126424a853b07ea10ee0738db887eb396c0778e6f092a39b424c8e710a36125c73a818d01da398c1fa82530bed0fd672f80ef1cde125c73585e3037e28e20e3c0b31cce071c732833926d1071e23f83c71cbe019c0898e5b01020f5400f910f0dee42ac8648e75038e126c24a8e6b1cde178c9f480c70fca01ec6dc41c78226396c1e38e5f1cda39d423f808107aa019c37e8791221e1f0490081c70a3639c424f8e6b0bc618e20e3c47f0066007c21e843b078a11441fa8e688167044c72d81a5078e397c1ea8101004a00ac0258e750bd2037407780db1cde125c24c8e6b1ce2178c35c80b30fbe5142059c0ef1cde126473884951cda146c05990b50f7e058c0e385648bd339d40898e5b034a0f1c72f806701020f542f485ef0dee432434b84e309fe39ac2f192a108111a5e0898e5b01020f540d283c71cbe019c2f7910f0f8200cc34b8e710dde178c20a8e6a8ddf1ae41ea94508d2f17bc01991971cd651b41e38e5f0bc6044c72d808107aa069437745ef822a044c2498491091a39c47358e6d2072516a2f4c04b0bd21a5c34c814e8bd3045c08a8d5f28950f1e8f58117022a00c46af822d078e39ac202c5ef0be219aa1e3c117022a00c41168e750bb6044c72d83d50ef24bbc6dc85e9092203bc0748e6f1cc6125424c823b1cda39c473983c70a3610949148404a2d71e2421e45e9a5de17a46dc47799cea0094015804b01b61de46dc94eb01f639ba3bcc02b004a012c06d80dd022e0454018822d0226396c1ea85e99abe39d424885db0102012c0a786970cd617a4739842526d21de21eace7507aa0aaca7a43d587aa397a813c6c11453197c313471d8d6e0eaa380c79d27f5088e0d0902681d7177c15a821b0e561e743b280ea83a700c402594e30bb6074c1118e5e83a70674016804b03a6020c0428e611cda0ae424d94df29cd074e15a848701de074c85446f3856a13ac2f1870089cb178412a8e728693127c8b540b5a1561baa025c04b1ce20d246dc84e51cd6035c061807b004645aa025c3491b721bcc0258e6f01de139473591931cbe066406b80c3090a014403d8e5d0046014c2098e690bb6109c05a92dd14511bce0258e6f0de6120473684851ce21394a488e6a8de71bcc6dc804b1cde03bc38e80b52326397c0cc80c300a239740ea90a907ab0ad473a40b5809639bc07784e51cd6464c72f80d7010a020405a8e6d1cb60f540d781b11cb2399c10f84e308211bce37980811cb606bc3ea46f3809639bc077871d2326397c0cc94ed0de51c762ed871d1b72139473580d70186104c811c02300f51c762ed84e51cd6066406b90230826257c1e68e6d1cd2021438e5023a32653b472f471d807e447a272c04b1cde1c7472c80ef035e396c04081992326397c03381b51cce0acc0db8e7109ca36e4211902689cb464c72f8067009639bc38e8e5901de120c0d78e5b010206640da8e6705661bdc87490c90186139403d832300a6517c73484e30e73106c8c0471d809639bc24191931cbe019c0cc80ef0e3a13ac73881b90366399c72d82b3064e020437b90e902ae36e4272d1931cbe030c02884e48e3b012c73780ef0906464c72f80670332055c6dc87391cce06c472d80810e3a408c37b90c9080e1084483c9071ce5408e8c98e5f054e398c05dc15701751c760ab8db923261c7472f490784aa)) (q (ReplayFast.packedGroup 6 0x764730921f03aa3972003c425000d02ee006843a816f0aac37b400da8ca378473a923b00d6003473780fb009602dc24b80db1cba10f49418e73054603b42ef81d5043645a487482750e7639840c782c11ccd02de73a8e6b001a39bc9418e731bc2454c304400d887a4a0c739800f0096003472c80bb016e44fc73540b7854e120c21085e127f61e6486490e922f5003615380ed250639cc0ce800d1cd6120c2109458801b06741538067250639cc076800d016e443c39f818f1cce4a5c73a40b7890212143ee400d810a39b40408e5b0106398405b819d054e03b4a48903112be138c2ed800d043e0c8c1668e668177003c2cc91231ce102d672f8e7527c61e1c19f406182ae0cea00bc78d0eea018400b8988816742bc73940b1801e012c0a5814909c614141918e710d7206b43b085170ea6396a007c00f1cd602c42488e74816302c405d8e71023209a410c8e5f001e39ac0598e5907aa06740ab83491b721394a3140b184d2086472f800f1cd602cc72c83d502ce02c473a85e3043e399c15e82c11cc639840788e131cde1cac3bf9227231639b42c78e688163036413482191cbe02ec738800f1cd602cc72c8101016203bc0768e6f1cc6106415c81431cea398438185e30169059e73a81671cb602ec738852f1cda145c13482191cbe003c73585e3245509a610c8e5f017639c40078e6b0096138c15f80ef01da04647378e6301b2168420c82b90b1a39d473085e30dd63bfc13442bf816639640ce80b31cb204fc15f433fa9de39ca15fc4e31cea0afc10c8e5f001e39ac1ea85e3216e003c73582191cbe178c05d8e7102ce396c012802b0096020c042835b1cc239b424e852f01b64dcc3128f42857f086472f80bb1ce2059c72d800f1cd6012c06c82bf010602147308e6d0a5e39d42ca86250bc63d0c1ad42bf8432397c0598e5900ca0f5437b90e91cea003c73583d50bc60872134c1671cb6003c73585170a5e1fcc7364119804a00ac02580dd01de036c24c8e6e817702ec72f811901da53d208cc1671cb6152c15f8119064600c405d8e5f058608b41668e610106176c0598e590356003c735806507aa1bf43bf94fb04d2518a166d2932201046605d8e5f057e0b0c0598e590356003c73584eb02ce396c08d811907aa04040188d5f1e461c143bf82cd2172020c04280111cc239b420485db045a189419f866a859b003c73580ed059a398c1e58e74857f02ec72f800f1cd60f1c15f80ed1cc60aec73a82cd0797177411d8e72857f399c1e5800f1cd604040598e59078e3c8c382877f0dfe02ec72f81ab09d6059c72d811900ca0f5401890b9131a00447308409057e176c1168e75068a485434a86b912a90f2e1e3800f1cd604040598e591e461c143bf80bb1cbe06ac27583d5046e09a4731840301da004485c43c78176397c0598e590356003c73584eb07aa0c8ca798e631cca03b411e823104d236e472e803d00ee1b941fa911f0efe176c9754269847e08f473984251b7102ee1348e63016602ec72c4269816639640d5800f1cd613ac1348db90796241a1dac5e30693470ca2b840882cf39d410c8e5f016639640d1800f1cd60f542f184910692059c73180ed076a0c9c2468e6682cf0d2406c800f1cd6086472f85e3016639640d1810100960ae415e8e611cce076494f8365064e1bcc27187ef076a39c439180ef0e0e39bc6e081668693003c73582191cbe178c0598e5900960d241e380ed059a398c19394e11ccd0f1e0078e6b0922086472f85e3016639640d1808100ca0f5488786fd21561dfc1da8061002e04fc20443b5801e39ac24880b31cb2068c1ea80810432397c2f190b68693003c73584910432397c2f180b31cb2068c04083d5064642dc166c00f1cd602cc72c8101004a00ac02580dd01de036c7378499092a39c43bd8e6c844f16842c64219816653dc72c400f8166396403283d51abe08641e385db2972003c72f8e75059a396c04081a3076a443c39f87c1044e399ca798e6322520e1431d42278166396403294b91abe0f1c0078e5f059a396c0d183d5010239d411385f10bb6086419180250056012c1a443b5878e003c72f8227004a00ac02580dd01de036c24b8e6e86930eac35b86c10c76127c3b280db01ba1bf2166c11902361012007c0b31cb200cc00781ab069239c2007c0b31cb208641938e6707aa0f1c2ed94b9091a0c8c0258e65001e0ed4731400f87aa03b4a5c83c70bb6386473080b31cb208641938e6706464f1c0078081075a4fb2007c0ed278e0b340078dbf0e75123615e82c11cc639840768e18887b4bbc72f441981663964012802b009610621e3c033078e104a20cd14f01fa399c89c83271cbd0fd61ea90031cc2020c88f43c78166396400f80c700f6539a10cc0b31cb20f540808033043211fc24f849b092e39c47368e6f0356021407790b909c6105410c849f1ce202cc72c847f0356125c73780ef02020f5424d8e6d010a42e403286fd0f3a443c3e090ab1cea031c00f85db00f636e41e38e730bda087472f43c7885a12bc2a9863a8433007c10c8e6f04d240846dc426981661f5210cc033082253a407780330826176c20884d109c602cc72c83d50202357c0d58485217202040068e5b1cbe04642024003800642da08bd4f31cbd044e1938218816739d405981171cc60ae415d8e611cbe) (ReplayFast.packedGroup 6 0x70c5f94329865221ce0e681c113d10ca61d1850906c20ca45778b7b170a15c62b88f3486530ca40e089ac865304cc17585711dba3c64194838510e630f22f6c37f05de17b46e84b4d9e32054c7a54ae58c4a19aa56ec25720060a6a56dc9b31473072459d42b3943e31740e48cea855f0acc1578f9482270a9c0ea90370225263619b83a2931307c4701496387be06a24adc381213d251e27e91b308c5250e7c88ff6920f056c9034901870224ea44bcc8b02a3073469d4115822a0542439d25b16211416282853890af0e1c88247f3870e41ca3f7c6232291044e15981128fcb123ca7d460f8842183a220c44123811dee243912c85b70dcc16d47398ef649c21ccc0d5073105860d281608913122496a459f89061ce20c0c59f03011e0630b87808fbf0d4ca4740df8076037a3eec17921fd1f5634994a68f7f01fca354175835e05d23c6c62123351e1e26693948eff42449d3477ba5724d821ccc39926091de6338928e8eeb3b9c12f476180b641e239fc8731fb11cf62cd851f094210d4662473b89863d9239ac37f0e551cbe1b982e080eb0bbc03a472d894243d2395c2ef20c91c9e08f93528e3b0dfc0bc94708e173d1c6e447058a8647b20c7c0ed031d01661f883f700b240b2381d4cb1c451bfe6368129140516162c290268b07036c2c190268df746a429b46f38b061b02377d3950896036c2c0c5811b111bae30f94048dcb187c6fd46e3810643ba36fc05d07ed1b3e1a7813286170bb418546978c423d4a339cf4102ae382a161c2c3045919560ae94708c9b05e4924463d86fa51c231dc38715251856004862905730df415c460d85de1faa304c57f0be713348fe43058f420c143f545f18b4e18a22f7c0b50cca49822f6d057101a1d0c0a9910a8bd30e0488245b589fa4f7a0c7c73d031d0b8617083be8b2b13f4a364593824204944fb458ba2060c342b8c121024a278a2b4c5a90d061952251c4a30aaa4bea2b2c691233d14ee40687570f66426a282c16d02e606cc29944e580ba42cc1fb449f811e09dc7c443d787ae1042246c021006204c2240c2c3230d11fe597843d964e0f9c594443ba8ce01ea20cc61b2371103e2c9812302422d32206c05922f9102e1bf8387189d101624a844e87eb122c8fc4007800e120c7d943d5832601540c8416f821a05ba1e9c05524f50f2e1a89082878f2df45c643b5a7422f9a1a4c6330c5e2b7219fc5711b110cee222862a864f111481342cd8b1606e493842bf840a3fca143c2d30c8509a6959906d1fc1087e10f82690cee34a493882690cee34a433d8bcd0c2a0a1c69342b984c60d9a143c67b04d22f3410f839f073a256c33c8d15120219cc318862f15b6337ca53881720c61be2134c21f226e19e433b8d190cf62f0c30a8d170ce61b0c1cb8c6f0d8215ec2bc839d128e250c3188ad7038237a4517422b86f2064210fc67504562d8410f8d310cee34d465e86070c9a07d4a378ae0845719d433d8bd304564aec63f82f7069e43340e08a3c845719d433989630cf2346c33d8bd30cee34d44b382f7045608a41a7940b26c908ae2da840d045608d42fe422b8b6a10342f9421f8cea19ec5e986770c2a34d210ec3750406520a10dc123024a26ea10cc1e7144604845a341e7824604944dc41d383661d4a0e3d20107a6189a0d6c2ad1c3106a6094909309c1059e29f811882870a1c39a8306823319c4a0f41178c5e3042078c62f185903ae385816281770e1c177813f246d02e61758ac10fee402205bc63115c902d6222862c8167199c32f83428163081c7084077826617e2030c0ed016d012e1b983ba807b03bc8ca401786de4c8a007c4690159000e0018076801b16642b34003801a045c001800d01fa39bc00b84e309fe13f47358e71090606841ea803c801b005c0068e63001e397c00b84e3276a0a9c24781a1007b000c06e803c801f003c02591eb0291005e007804b0295003627f8e6a800701dc0018e6b001e012c89f4003801e012c00180b90019000e007804b00060c8ca71819d0161000e00180171cbe0a9c0308e750d9e0872058c00f0096003603b94c1001901862f18e74801b0184244848f1cda003473840618006005c72f82a701da00f61da8e74801b00f47378499001a36e4058841f29ba0182058c003002e397c153800d1b7203b442b8e7480ef396400694e680c339a423284be807b000c05a8017801a36e4007804b00c25392001c0031cc5001e211947c800702cc08b80030bbe39d2001c00d1b72000c037807101ce397c73584251cca090c72e803d00ee1b7c00b8e74800739d491d85ff001a36e4025800701d6397c2fb82b50176450406d8e6108760af40418e131cce1c9c87487bf01e202c472c81a9064e53f400140f1801a36e42158e690f9e53f46f28e7081d7001c73a923b001a36e4025913901e239ac1178e5d01ce03aa078c47f057648ec007804b0fce102c2078e6f01e200e40f3822b03a503c60068db9057648ec02587e71cde10b4077947d0dc61b943eb879d0c1a12bc34e85970a25001e003811681d700346dc8425007a11fc007804b237601dc73686df093a1dd4738840729f60ceca6b40079cea00346dc804b056a02ec8a08e610876384c3c686df01d639ac248800681d700346dc9035001a36e40e3807681770ad40068db908fe02ec0038e6b01d6))) (q (q (ReplayFast.packedGroup 6 0x6941c883650ebe1c1c0b24c63898e318a269c4d509a600da708c621237137f625e86469a4f066c0ce8f3e9a3316e4136862899f74b9c7114cb786ea49da5bac59f237a46aa102c081228906ee10281bb13e12b165b4855b16a9289682389f7a64e47f24eed24f0d3d258e803900d1fc124e677c8002872f0e5c1a683b88f4f150c25b864908f203d413246e5869e24e226fc3592805099623c826508ed07be0f78cf10c662b9a0f7c631158906a61bc8a1306f2137c52686eb149206a450f8a2b07ca1b948da844503de28ec99a87588dcb0de43758a4914560f940478a3309be29342618375138227bc176884324ce19fc39c8a4e89bf0de43758a49011e28cc51584c306ea27044f782ed0d0616a4369879f1c3e284a15cd48b0b1906a61bc808f146606a452686831456130c1ba89c113de0bb450983e10572169c93341a986f228ac4f783751382023c5198a1326521e9c3a581a91c2207c488142b986f20ae20f7c37913de0dc45008375138207bc52794870702510a15cc62f0dca292210dc26d0b724ffa0f7c37506f227044f782ed06e228042d382b90c5238144ec41a98c5e29220afc5b903dd023e1bc815f0436023c0d484df039a290a26fc1c1011d0ca633e85510d7d06a604781cd0652057c1bc808f1a32137c51a8cfb184e32dc0d489631a4d137e43981c11449023e68c815f06520de41b886b313ba2fcc63c89fb02ba3194a108129098a1d043a487b10e2a1e948e291e709be10d404783df08f62dd24eec32906e20de468c89dd13f22fc463189f718f606a462249f793ba0ca41b88379043631f46318bf113f234644b1c9631bf927764ee837106f2070c4fb49dd86e20de468c93250f4e1d2c092910b13b9386691f92489c07057461e4dfb84c60daa6f4cb1b135e0574580411b82e605c479b811b0066035c20985069bcb06cc0b84de18eb21e8c9244dc1839a28d2512ca250e2f04940df421b9a321c5c10d925f107717fc8a4445b88b61fda414c83b0c5e20a26dfc9cb0c5e27526dccb930c5e2e2238bc37102be1c5c5f9837910e51c5e1b883790e2e27760e189dc9b132fac3178bf48e2f0de40af81c90e2d357e4f0862f13d534a64a58c089a3334640af837506e234a40e08b1c9a6b098c3154d29838634661ba837902be26ec1b88d188e73186439c482b8eb20f9499a421b9a520dd41bc815f1056086c1b881cd162d34a6415837506f2057c10d8371024634660e689ae8437086c5a44b85838226ca4f1c62f164d25fe21a826322f120ae1b883791056164a477c0ed0dc5221e303888725e90ae63c782b9290d22b62a8895a905707340af8379024a04845124717839a27a2133c2ad03b2099a2c5c37f05de054c91c4301860228b40908b508ae3051408e448b861a0e2658889f10252308210cc129037d08160dd914a839707ec102803683772e145018387138d057e194837906ea09cc28481bb0712122c38b815f14762d3c51581bf13dd057e33a86a30fee1d0c2c5815f0ae2278a0afc6750d4620043b687f70eae1d0c1768381221622b44ad911706ce403c092821902be072c2ae82ab03ae20ac3714717937227044da89ad136219d44ad86a30a961fdc3d08dc907c21c144d9448b838206ea22dc7a124910e260dd81c106f20dd41c4913713850e261ba850906f20ca41c4913714590e262cb83891476279c10f81e70fe10e261c4857113dd0e260df92f3169d06fe849924883771424194837906ea0dc40dd81bf13ee280497989ae837f0e240df928518c631b45f681210d2615d436282ed02ba442c1be90e4871344dc59241bf8a1231f46358b4f19262fe492486930aea1b140ae879f06fa52fa0ddc37106ea0de468c827303762c6c58b8b230246149a0ddcd191a5231f46358b4f17f223bc0ae84c529aa1e7c3d381bb037e1ec487187170e961494290893b23ce0c2c245838908b625fa694cd190cea04843f88f3517d934664fc89f7140240ac4d74b4fa942048c0908b4e95df0e141c08aee9a2b4f945884cdf960243dc5784c3d86fe51c25c2c38106fe276a5bacc5707c2311a194cb75065106a61f281a8915b381c480432986521acc1bc846323661a6ca3792888dff072458f43b5896e1922194d4b706f20dd41b883290dfe2e14456837f0702276c48b81291e6a0ed45d481a907be0f946fe8942915b0dc41ba837907461acc4a388ad0a120d840998b4c915b0dc41bc9455170a1bfc1b8837506f20ca435981cd05da274c2f6854b08c6056c45687590e8a1d441848bc382a64f324e9c1c113a52e1637f837106ea0de419483a317862bfc4d58381170a072457d4b8593562bdc284813317092f0e37f837106ea0de41948c3d178607044e14c3d8dfe0dc41ba837906520dfc1d18133187a14244e08b85169d30f61ba83790dfe30f40e089ba987b073437fc37106ea0de437f89af187a2c8c28481c3163930f61ba83710dfe2bc4592837906522f0e34083870d66427c351854b0fee118c3ab8928970b0d840918f188dff0dc41ba83790652133435986ff0d660dd41bc813306e2251c3f78b8496eb15ac5ba4b8587460d8464993a116992dd628a89078c4600a237fc6ff138e4a145c546ff8cf61a8c3f887f70fea1bfc3ab900b070e43dc483907286531acc4a3832917f62dd43408b0113ba0baca0c8bf90a12) (ReplayFast.packedGroup 6 0x48341b784c508a2283c65f839702ba2e9433d883b0bfe049a185c0750df22e0c6fa83990a8648342b28cb9155a282c59581f502520c2c3a487a5210e32bc2d3c5750e09159637c80750a8648341cc8b831bea15946648ab516661fc40fa88f48acb131437c80750a8648345c18df507321b3469a872110a616fc2d385a9037e04a450884010d224dd42b28411282137e631889989a6b150c90689b10e422bcc45f837d231e1442366cb2f0d9a06fa1cccb83121e01d437c8b8307322426664839b8c622ad21ccc4c51e260e643188a570e424d8c5374399802a151c1b986b50cae405c4848d350c521b0c360862707320e6c24e80db20a6413a6face65180934d600a83730a8e1ad432b84b7233e4a342bd90510c8d2e0e37c851f00e91cf60e18cc28a3f005491782dd1cce191c81984bb0966119ca0b851f0c4d1be637c8ca70e7a28263188aaa8e7b1be462080751ca2281c7b181c919491be669a86f90e7a28245c18631133207245574a0d886a46d2504cc491bea32fa39ec6f90e7a243e65c863115591cf603a86f91a6a1cf47898631156a4bcc52b473d802a24246648cbf0e7a32c434987d500121b040dc854b228e190c32386190942331c33b90428e7b1314804854d0fee1ffc3d087b30f9637241ef873c8df334d448780751bf2381472886f919762cac9428a0a8df3005491d8e6714120b6432384bb08ce18ac313902704d6197c37c81b90d85282635a808f14122c4c62389f3188604a40ae9011086a3c3a504ca09198607245094a09941207245968a0d1e69282626289b114120bb433c900907d31fdc3d083e90fd5399e00a923b0cae196416c86c30d8218a4a20864703720b048974e51802a0de480d82d9247a49fc32c86570d865104135864721da1b0271fc379014a4e5c0ca8435261938161ba867105b2191c0ee9424907720ec23386409bf333246248cbf1bf22cbc9428f35141e37fe08f888c9bf33c4c6fac1c9141d34d603a8015249a150c25b86470b4a15ec2bc9146993b16cca084c97a5e62cba487c075180a301c5f48e65180213144878c03192e2c0c94289df06f2029416c943720b5325e7898aa98392277a487c5430232242e9798b0291fb0dcc99548f59c320c2a45fc15d29aa4814a3843cba4da0f2a2a7c60d07d317046e44127a4661a7c09387f70f421ecc6e49075238a153c1f4429f814a0a7a44dc015233e471c7b04457858207b447a947280eb0efc03a438f8c560e3c314407588ae01d464a461586de0e5a03acc9717fa23dc64f8c9b098a327403a8b9b0d2a19dc2d4863115521e3c360837d0a961854176821d164d1dce32188fd0c8118563ed91a10eb210d469a836680eb19dc2d4807488af399c22b862f197223dc95b8cc719921c845d2867b05de329c262889b197e4a4431987f715621d5c3f58e0d0b4e128430a87731961226e00a8ca712120b8c9698dfd096a505c36186c70cbe152c313937d009610d4366889a88af22fc317845691ef186447b483b802a1904321923b204e189c8a7851f8cbe1b0a22bce67194e312466484c508ae331c94991b524e223dc2a5843506fa17fc28f916f1c7d115e3198ab11076131494887f70eae1e843d98dc908ae147c2a586c10cbe1a543148e05174923f600a86950f1e453c36048fb86fa0da247bd2a3204a46d247ac6611c3e1b0245fc62f197122a602c904690ef32ac9b88cc8889b0054269844d006d209632f85f6903719ac3a3c0150e8d1fc6a548caa8bef15bc360456b802a4dea252c44b0b050efe31192e0871f16dca234359802a41441dd412b8a221a4c23193dd251101be1bc8a8480d70054096812a804f042c0a5401ba786052a00ac01b002a0d7c013401580360b8c8a1806b003600546fa835306b222a443b867b024a1fc445f406ba286006c037806b0666005447b882504ae0e3c0f8925510ed0e3e00d836f077d0cce1b983be819f04943f840718986499a013c01b10d24df4013406d8a7a1ad200dd13d1036033c00d835d0ce20ddc00a85150a8a404c45a84a511e9006e2fb80151216006c4878dff25e637d2012c56b2511006e0678dff002a01c4036802500361aac35491b9115237d409a82eb26ae04943a087490e9a1e9492488fd066604fc47d8509099a0e3a199c68500e201b49618332901f0bac34083851fc2203440787430ea2443419845f78c3201bc03885f6929f0bac96b491186fe4fac80243a986f20a62068c37923dd033e067913d0752034240dc1c11bf10ea628a8df5129e047c8a1801500e201b428884e307521fdc3ab87a1249223f446f856b099a056c45f9217187a22a21d4c015200e41ec454881b256103464a7811f019e450c6ff8f351be9033e06786232555033e31180d1019e3ffc1d4913d1ffe01c40378015115224441c28e510d5a1a2ca3f890a871f4ccc1c74e6989863d22728c06f00da525a469d2190cca47f2307c60f1ca2234c7fc4e678c5e3012368c62f181d183e368860f1c9539963188a8481e303c46084e63873e5232730d4170011379e01980250dca379ca414e5f8a8e11f272ece5d1dd911fe23f8b4b07c22cf272ec17d02f23a0a0b0c17b02c12b1698a8ac516b509d613a8e989cb71b041d54e5980fe02147484e1f8a5612741ed477181920e9a3afc491080d0fae99d8eda87231ddc3b883ea834b)) (q (ReplayFast.packedGroup 6 0x2e4626854f0382284a2a7c54f017201bc6688c0707462e9c66483870c622ad41b08d970791153e05c8cc9027718bc3188c9f1db62ad2083c631116e3ff452b40cf86fa491a05cc54f019e041c05c813b0baa145483d87f70eae522413190f702ba056c17787f50e9a19ec1c3832f0dba403c24992390356152c2cb87e10b7a14f429a84c10be218322decca30c6216f413385630f861cca3f0c743194e34a44ba853d241a2cba2eac0b9020e033c2a7813b20f61fdc3d08743180a2ffc4ba8b030c621754542464d8c9a48d22eac12329aa138460083e702ce2ff209dc06f141e277c36e8df9285604ec2ff85d50c5e28147fe853f0fc104ee70684b70275153e0678107017201bc2a78c08910318c455b454f80de2854665867b195a1a8c3fb862f0e861e846508975166a3ff465e83e9898a153a067c107017201bc5d48ba513922ddc5ce888120f6033c3fb862f0c621d0c5cd8a6f28420fa2440c9c9173a2ddc83d87f70c5e18c43a18b9b14de50842a1811915e504ee3178a04820f02e428a810700de19ec205888120f61fdc3fa87570e9a242c17790f7066204ec0ad89f32702057446f8c448277070409d8a0692172fa40e089de910328540e08c4e820f01bc2058ba9174a27245c3909f0a9607243178b9f1745033e5d1867517421544318904314de128470640b98a2a041c48580b91102310c36e854b0e0a137ca58867b019e278a623c2632899310e653867b019e137c5974881980a310c44040b980de30246568c4305de137c59a80b90e2e049465a8cbd0612237c3a0815b297d242e083806f12162dda621c37d18830b8c025490b92162ea25cfc7051735242e33a8ee709be2bca440d09f0a961c142b24107973e19ec037840b1df2242c0838c41188e1b7435191510a9615443fb8c43188a1d5c2a0888108c5310662081cd194931060bb813b85de19ec80386dd12c648e43fb84930342054c0e680bb02761d5c85187bd27cd041e485806f0746102c5cf8ef90cf63c3ca6781071882033c5894107a99e041c59483611b2e0f2496c8aaa820f165c0bb82ef200e1b744b192390fee124c0d085110eae1e8427193e70b16041c92487bc9e1f19ec65394cf019e2cba77fc54b0bd9242e5ff8515299e242a77cc06f1812332c80387f70eae18c43179471156e32840ad83791ddb02942a38192973f01bc5d2840b17522ddc33a8b87173e533c7738af29dd3152c3824ee7819e2e725cfcba312b622b48a8854b174218bc5cf93bb088a2e6a3f0c3870cea444431783350fee1fd42a587570e9a43dca44815b04c614d4260860d0b523b9c96c87e126393b9e2f78b26835b0e1c177867512c6401c3fb87f510021b740d087570e9a1db42499489065e445c07681ac9db7150c08c4e3f8a8e38fa694d16d1971252e1fb83cf2059102e4a58b871296102c5f4494b9a520dfc4a58ba890a7214c8da438f85820e3a1ccc6890d864b2c0dc839924761b0c1c782c111350b9e1739062859b18c455942b9a5260b3415c43998af20e6274cc1c11891115e36186c108ae0e3a748c15d260d3a0e26394ac8b0f161c06d4b83a4762e0a73ad3db009539966038e6521cd39ce3a994769ccb3994599429f86f20a7a738c1b50a0d39be07c807a9cdb4f740c84e6ba9760f5a732c1f5156906c60d881909beb1f546fa44d381ea02b200ac01509a50fae00a83ea8ec300543b041cb802a072a377c0150ddd398600a91469beb00547304d35802a42ea1e8c01507a132c600a91668b5f00542d74caf802a508a5c1c015282d1e1e00a8786955300549ec4a0b802a4ef225cc0150971282600a93b8933300549b2498f802a4502487c01523bd205e00a881691eb00548e3485f802a414206dc01501b500de00a80368e7b528c664458593324a1452b4583848e191a267c5b7099d12961f38a0480df0efc037435989861a0c2d4926680eb04a44c7406f80ea01bc19dc0152476111419d84a503da1614135881720c6160a0f6c445067648640f6865f064f0b04361406f8e7a01bc03a923b094a0c9c1ac88b7002a48ec1b88e0d28564cf425f80f726ce092c70d4853a06217f21acd23b094a52dc3908cc9193632c45d2867905de20ec91d837105ba3834a15933d097e03dc2ff8359053a1a7c1be826310be1fda193c56f0a7a4a4c19346f3802a0dcc2a0923b0d6a195c32c86f30d861b0431394170a5e0b9ca40938b28ee521432347f18fe21ad2252c01501b2031c06b84a4907718cc55848258d2a1b023f8c56f0cae1b0239ec075296e1be62fb850a8d9b19c484245f78ade17dc41286c70cc21a543148921241d185679e8ee88b7b19e426182ef0c2a16f42e292668c2b19e4261869f0fee1e8430685c1207d16fe1d88263058a49fa1f4c16715e50c9e2b7928b025501be1f4868926a230141f480750c5e2ff429f91ff17d20c9c601863100de2aa21f4c07507d230122b2c62f17f90fa6603862f17fa2ffc1f48b030c624a145428e5113bd0fa60b38e64864f15bc1934399802a493425b857b1ec10c2e311934480eb0efc03a4127a59a2e9203acb8300ea282465340759706243c03a86f9170637d41cc830b024e1b346fc821906df18c452b4127824e1cf450941278c2a049c906885305de19ec1b743978cc6199c17c86c3209218a21b7c4c5107617fc1f4869e824f) (q (ReplayFast.packedGroup 6 0x18b63318669037239c22bed4c307d5110e221862c8897112c2be47878c6633d2223c581088e1e1a791ce2f02ae3d5278ccd350c4d3c3e3188d2e9df3014403d804f064133ee67d8f4a99cf340c1f08ce69de70f8c1f28cd29dbf42c4283498393063b7c20f84291fd5260e7f38e3308463f9244fc89f2582107c779898300053b9e01983f69dbf38d420d8e36888f111c06d4e919dbe382a726cadf14fe2a4c5718ad91d22269a70bce170bbe17847ef4e179f3a17747d34e0f9c9a383c2ee8e169dc340c439f4edf9f3a108c7d04ed188ce4fd2726c5df1c993996311850a9c4b3e1474d827b1f2938767e08fbf083e3872307c033004604c22f5d18506410f5e2f583d689bb13743074c099812399239fc73f1c4a4bb471547bd83aa1ef4a574e659c5e3f8c2118fdc9cb325c49654e259f6a106c7124e4781b2438271fc05d0dbe00cc0984cb199620c82412c68b06ba4c2a2bac575104938f64fe815d18f511062208a08993f24045c6c17922151c965c59311138e1a7c09487f70f422e2c8438b8c87d31e841f44383a492372408f8c9e8117022c0438725053905061c18141066137e6730864698c34ddc6304de787a60a8269cc62f18a134a629e81189a3f098ca444a0d829a17e2003c3c3000d16265068b688b0f16242c34cf385b232d2677c123024a26c266fc06f1959335615d822c999b082c6f74cb3838232ca665ca6d0c622e4a65ac2990542400c9ae4c81996a07048b28c80998f0dc49c5400d890a00320e8c0ef03a1330625b9028888314fc2204cbf80de332a65cc0811cb1045619e81148f7b0a9c81b41a7834e1ef2377c4cd0ddd001e2118006927f19ec49f449f858a127a01ec1a1007900360d0800c83a306840e84cb593fa073451f4cb3839a26ea658c05d230932a605182be99470f849948dc91a2d0a4614880ed0556124c0ea90a898c73fc47e6477187ca0f8c60540cb81961dc2395c3870e5531866318c6099431514768810d28ed327e1ef8e3e99370bbc1b64abf854e2afa64bc58922b5313e3178bb69897440c9598b80988b388c0ac8f1898770de404f82be907b20f461d46798cee19e2096cde919bd01ae096820903fa01aa096c377219a0c840968a0a80d70ddc0358a0b06352f1e31889928cf319e433d8bc68e971d2c14c4c4382524bc205cc69d0171137692984dd1c7a109c7234c09a78238ac2128fd898031d043a6904097d31a7430380b89787068486b4ba98cf60bac92e4ba7978641a25d2c10b29b52e8e06a930e97430de445a4b9f822204c25cec05700b6065a5c3c39d0f1d2dde2a2904a9663082ca4142d785ae0cca523c5ad23b6463452381ff1962189a1d9c3b30d692c0e10591da95d30ddc9d74137826e2ad634e940c948f19bc2d693b0941b2c2c1c08b1c93e7070c641483b8382184a3a5d2a5053916be01b85af07da174a399ca0907d51b9625d84b301b504de50681368d8b1a541cf857b0d891b3641d8c9a8ad72ba43198cf28a4f286c31989a2859b2b3c3198cd4826f27cc09b85270c0a329c16685450d9a291a293c5270e9604dc4f985ff198e342c68f90090fee1e8499492d119dd149e09b89f324761a6c16687330c0a332c6538a470ce20d3c17b86e506ee379c08f856b0a4e2ad465c4a478c0a325a399c2cd0d361d2c09b89f3247635146858675148e19c41a782f706ee379c86689990e6634b455ad29b2359291e9798b6a859b1d2c95b8137059a291c30281c1141d291e3a592b7026e0b34508c1c1148d0b366448605189104de303874b0c02333c33a8ca913e60b342a281370d9a2cc2166c6070e9618046548a11250a2cc410e82cc942b130ca184a0da47617fc3b94a058c5e28724f9c9f3140a181465f81cd140a18144f992b7189128164f9874b256e32240e68d3893e71d2c3008607256e312c0e68cc08157007c05543d587aa02aca3b4581899a16024f1c0c3267d103623b840d08f1277e25b8059234d27260358196921719d42a8904290a70b1432147e1897a19223edc63112d51f2634e85108e9717fc34c82290be91cf63188aa682e704340b94137824a1a8c770925b0fee172432981368e673fd48518b6b023e1b922b6c56d089614ca2b4c10b068d14ee0f4948689db4bf49bc44df896e03441d5d3ab1bae017c3e4439b8556435a09dc387282615440ae853a820f02e40378cd119922e9c603854f0756284c09d8cc31956041c599838705de1ccc65d806f19a20e1c65584ed196613344ba873d0e82402ca5a9072820f0e1c177873319760c0c0838167294504ee0378cd11992301c5098cab0736137c65d853d06e21ad432c865702762ccc17783870d0225d43a0874b0e9a438c19790f7042a056c46f8cb3098615a44298ccc89bf0bbc340815d098a43dc3ac875b0fb61edc2d484df23890eae2a780b9174e301c1d58cc300de334466487e116660e6c16e806f19a20e1c39e927f01a2098c0f891748fc332ac17783870e6632ec2a086cc8e671a04a098551098a203491887b30b523b7c26fca0d19990eae2a780b900de33243998cd1180e137c5998ba7070e0eac55a8e65256a056c3a088df0e9a1cac65943aba48e0f2432d833f07560b04a554733817232ac603854f09be2ccc65d81bf0172153c26f85d5824a2cca2dec4c526be442a2a7c0b90a9e330c0e68c4c8a9f) (ReplayFast.packedGroup 6 0x1b2437c4225844e1f2434d948305ee149c866920b06324df4246860f068217bc112862b080a1be22f7c2f7219a0d1c89285fc844b1acc26682250bde251c90a456ba19615aa37cc6470476190223ac401006d0d060f4904927c211d41a045efa1e64fdc29a4319844e1a743388695170e48ec36186c1073e0c642c188f50dca17bc28943198a4e089c17b920b219a1a54361839f0d8248ec5c3848d04e218ac24e80db1cc237f479e42278a4e0c642c1869d044e1b2625b8f3c844f07f405d937d0ce217bc11344b38b06480c82480c5276e1b1a18cc0bb26fa149c3388397063a433418c86b309651a463238ddd04ad12ce3e486930012325c2f786c109020e849818e3f190d112625b84b3089218a432f86c3292a1b02224d203209203548d842278b061be436484570d22197c5bd86290892480c06a822720921b1a364c4b70a151a4622b8405145117f617b834326fa482c88d85fc873b1a541ce8225068517f61a3847588ea095a29dc6910b664a4c938853b226e15ec2fe83a120620b048c1460d8d2246d48188c9c8bdf1a4ca5b84568a9f18bc5434527a9a24df41a780bb24761ce434e85f7299e44dc28c854f19f6316433c86a30fee0b343d08ca28a3312dc96792d0821316a430640bb930604249be80bb0f4e05241ae80d3299e06ec4a18d291db6227c2a781230c0e2df47754109a6fa3fc405dc7a702920d7433885ef017604241ba94cf202606b40e0949c835b070452441098f4e19c45748108834f18c453f41098bde052405d835d0382269c3188a48817717bc3d394cf0176425c76d82630212313ca6981c113e1042608481c11b7d042670394890382357a05dc7a7299e17bc05d8109038218c44d441098382292a05dc7a7299e17bc05d810903822f1a084c1c113a902ee3d385ef299e39c4364931b0b2e0bbc39e8e07017651c40e08527035a4a5430085a90fee494419a860d0a32124c08481a68e7b3ba484f46c98d9207044f68601066a152c382862f13c11b260e089ea8bdf1e9c0a4835d26fa17bc6458b9717f20bbc36490971a52098c63e8c6b0a9e20ac1b346c98bde4df40a4835d0d9117be3d3937d299e17bc6468bfb1732280c39e8d2918fe22fc63645efa6fa1e9c2f790971db6098c41245efa6fa332c9be87a7299e362470380bb28e238d42f78631132d17be9be87a71b12533c703947102ba02ec71a815b2912098c67d86310bde2a7a71ac15b18e6237c71e4d8997ea18c45414c4f989e2f82412d07b0fee1d5c6dc94891b110c5641283151c711bbe2a3844524fa1bba67dc6310c5e1c0c0e0899a99c327840e08bea988b178c97f47a782920d7428a434986923382381c62f0c622a62364cc8b0c622a92252cbfb05de2e6221dc54b11a50cfe19f80da87ef257c313431b86ea0a8217ccef50c81052625287a71e7e0c6c1ba83770292188c99c843b07ee0be20a4c7a7142e0524252831b06ea0ddc79e84b70e061b24029894a8e071e9c50b81491e7a4df418d83751fe20e8c382851109fa1c0a50bc20b1be6199c18e42f9863a0be41304149894a3cfc0a4843b07e24c8410582609307082ca1e414986361e9c252861f26fa0dd47f8946907462d346228149018604e2252cccd0f4e3cfc18d837506ee1acc9be89830c4641fc3468663063a4ce477c8ff10fc2129425b902905260ed2252c3a3257a12923f0c051048a1f82252cfcd142e3f1c2528cfb27ba3bc2252ca07094a283a50bca171c6610947f24a178856107471a4983a6fa0c6c1ba8f3f1fe20ddc79e83a313061b246608a169307153c7f883a31dbe12dc8d3895f13053b7e7f883a3142f3f1c2a78a17059a0f8462c47a78f4e017418d83171e7e0ddc71f861f03fe444c03d82608f4f0c6c1bb848d062e3cfc3d386232226201413047a79e7a0c6c1bb860f062e37bc79f937d07460dd4359854f0f4e37742d293cf1fe23f2c7e3841b1f911e9e9be831b062e37bc79e8377091a183c79f83a306ea3fc4288937d062e37bc2a7837504c23cdc4c1863f0b42095c801822d0c520354332865f1dbd0fde105820907e20fdc1e787a69e7f0c6c1ba8e708877014c8a9843a9df325ec77a85a499e3250c1f2889e942f0f8c1f28c510382285a66ac9cb03822e22658ccb1070e0e145f54cb196f20e045c44c878d92377423e431b8636533479e49058c322412631c5df0bba3eaa5bec7a11286227c317924918aa303c1c08ce4920b080c67948259866321c1bf8bda878f24141e3838716fa2fba166c2cd0c5e18c455c46cd916e1b323c6c78d104a34325bdc5b70c4d245e338806c913f245c9d18381070a2dea130c26119aa0972412c3e107ca33c23c6c3e307ca335a2c1c5830c8117ae345907e86430e8c631431b86363be407c807901f617ac126864886373cfc3c6831b0cc641fc3c6831b05f60c84104820b1e7a4df433885110a9e17e4412901307e120969ee84ff0292030c05385fb113d1e36658878d1c7e32c479e88250a12431c9be83a30ce241fc3318319041204c401984151e8617ec39f4cb19e92082c8c28cb1263d3d2671f937d0a9e3cf433886b51ce2168c39f8f479e6e257c1ecc3d90c4d3d0e20587029e7f080c679861928293cf628685150d1a41fa79bc41312be03640664e718c32521c2d98fb72369071e55481c6913f0e8c44f81bb1305)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10be02688dd1532317c16c87390c8e316c2508c3f0b9610bc62981dda96e07722f7c04d17622e240e489ca8b4f2b6c58a4433839226ca1ddcb85162902a6a1e8be9009a01ac293862f0b4e17dc89b88f707760b64323943d017219e4035804d0d421fdc3fe87f50e861d5c3c185ef0bfa440c2e584a100d6013434e8361086601cc12b8add200602a431545fd96f2304c6078e83181917be58a8af513662c147018b38877750f41dd45a796862edc62f8a21182e19ec175837f101605e484745838cca14d210bc21721b915f664f8a868a4f44443fa874d0fee1d5c02686b7074619d4035869d06c218bc6588fcd1f1a0cd41d286190926149c16c8cb51f7a191c0478ef519c233547e482ef291243dc197808303363112293c04d19f512ce1608628891b01ac1d9444780d6120459f404d809a53421ddc6310c5e22dc1668abb062f0f94972404d809a11cc1a98137257650f409983bb105a0fc478d831708fd0eee0268473026e4aec22383ba88e70d4c4344447a87a0c5e83b831705990eee0268353257621a41d9c6310c5e2962026c2e3286e1204026844706e2386c679837105c6383405485a30776478c1d9444788e60b8c22385a125a5111e3638dfd0c8e12d45c1412b969641a45de404d85c650dc223804d0c3250aa026c53d0d3a01342b7812a888f111c240c6192425111e34e8473226e1442017c02f088d110e2db844284b301ac12c444d8a8a0642111c377139103be077822287cf0eb441d439d873a1132189c1291bc1013698d869f0fee1d0c239944d20060b8c70d804d06e209cc035943d00da04cc1f8831309020c046a58d691ada359c01f83e7269a2afa189c47306e201b4a1e83f100d604cc05c8313096620b45a58b3d07c235b2189c47326361a7c3fb8757289a098c035862f091a4bcc1898baa88e750f498d869f0fee1e843a1806b0d9a0b3483b84e10ad60b341f284728903292c5b7925717c111ce240847289e729445298a6514ba296c17785a91cd10cfe92585450ada0cfa259c303105a3d644f5928518391266962890a891b513413191110fee1d5c3178af529122c121f3c3e707c6337a240d1110fee1d0c166863314362cf44ba8bb288e72b3c53189a312ea29ea224c63316790f567798ce6873b0224046853686930d24318936c872f0dcc497438f9b9240fc5a9831b145d0dd66108b511a0243e451640258d3614f44a3802483cf13846e481e686830d4c8e840ab81560d021a7c54506e60f521a3c4f50b490d062a28ca11ce5009629e8024864f1504a03431f984e372460d431da77e2b3218dc129062f490c797869e86273364a448c0a86170df48bb42fb88f2169421f857b01b50b3e1e3840b07fe20f210ecbb118ae30f4608420b815e02b400f848c8413030c989420389321b1a0c0c687030104265678acb15a22b2408441dd8d260024117838f0d81062e06282cf05821d2c14e84730c8d06063d7904c82cf131c9a741318c56189c32f82fa8197042c9eb40bba90e4a4c938826b031501ae03592cd00d60c2c05d406b80d63c4c09880bb0a220d3c03580cb068104c603581810262080c1ba883f05b2059c33385ef054104c6035818102620bdc1ce81dd1cc61f540fed23b0dca37e20eec1dd030204c403582f7073a1a5491d86c3073e1b9437c8027068d07760c0813105ee0e74035920b03da0774731923b0dca160a0eec1310302482c0fe81dd00d504c60c08511296e04c49be869305f601ac2d38671001208bc31586c10902031416986471da21ad418b869082634df4104806b0a22169c0c08a17026107762248582830301ac338818104060dd416c82a103ba191a0c0c06b0302169c28a4181843a0c4c121824b04160d3c035820926fa19c41da86b50a7e060210ec21d296e4df4104806b069e50f410e85a702633204318813085f70c9c117421da87a4df41a7806b041214640f68181912e18c472641498f5613ca098ca7f1526269c5698aa515be0dfc45f406b82620ddc0c0820900d6052410e8b3105f501ae18e813106ee0604338923b125e01ac01a831f072e0c6c866431f86ee08744829148863b533c098c1810262052496681810262052410e89830a4d0c3e3c6887685f74b340f742bf9c42351a117c22f0d8504c618e831f05f604c402a84b3061e0afa259c39706390c7e18e8181196e0e5a18ec30b0412060441f81ef0416333481e831c8637115c259831e83030c6c0c0914887a7325c730435da57e3fea18fc65f0c510c6e1ae820903de0604581418b8af60e820c0c251049615f418d831f0302062c08c431f84a2092c2be831b03020f4c323418184a2092c2be831b06ea0d3c05d831f0cc6046432381810d8117be32380a90c4d15f6104835d049650f40f74527841207ba246c0c302d90c66314862b0b6e113a104c3191c0a082218cc209043a02ec338937d06ea0c649d7820302320b6484b8647054209ac99e818107421b1a18cc20906ea080c18c82d91bce191a18cd37d0412087405d837504060c7c33186670d8618a4a4986c0845f461c360420993060822113c9391ded089637284768197032c11a822f076a3cf2104c527044e0c64112848d0f92032e10481fd05ee4df4338869b0afa0d1c1a185b7028a032c4cc448d844a08d41178642844b0c641138527044a1f241a0c69b0bde) (ReplayFast.packedGroup 6 0x3d8c7338009057219e4182418b8cf204249c8818b0d42423c3fb87f50eae0b2c18f871d184e308c7418c2e863f28d45208e8314610b2e5bf8bd7178a06ee2d4943083172fcc5c889fb18f2320c638815d0b52131c3f490550f6e152c2928435204d059e084812d019e0cec1328f631cce002415c867903760b2c35087f70392059a004c08f0012325c35a818b07410b2e58d8af11bd22c0433d91cf0d422c643fb80090eae18f20ddcb5b15f626ec58e8b0b0cf605743509059187904b60848265063e13b409682cb0a3e12940e481090376276c4f8867b21b6073c36b912b29a512965cc8a03094a43f228fcbdb062a2914619851f1a550b2e13982cb039a44443fa900b0212070c0dd89f92826271a165d11110021db43fb874302120c549c88335074a0c1c249855d076203b415581a122560b2c7ad8737119a232c3e6455d97e62e444fd8c790a3f0574405412d9bd61a843fa900b0fee1d5c096855d0a3e2d8458889c31c062bfa28fc1c90a3d15765ad831515f626ec32a8b0a8a3f06ec4d59413137113ce5b48b250392270a276c69d063e033c132858b011e142a1c7c43b1ba10c1635087f50fee0424630838f0e4a436c2e585c3060904b60968b24871f31a4a568b8a863f033c25b8ee304c90c76400876d0fee1e8418e831f26922cd457984ed16250c7e400876d16a22c5c2768af6863b20043b68b6115f213b458d4295896e150c222858b08f20a54323426589e6033c132833b0b7601bc31886a50fee1e8428f831f21b619ec2dd806f0d4a1fdc3d0851f2476172c2e1831d211615741c78ac91595157634987d5192e1b042a59043094237e228fca5b2692297a279c26507d344dc3e4426582120dd413286a10fee1e8431883e909e62a6c56681c9133913ce2c283e526922f2c18e81c9133d0fa608480cf06f6162a1bac6750cf61572132c7c9019e493425b85430c8e0b94132843f1cc215dc38241098212079e30385bb01710426035810909e6033c28f80cf06e2162c0f383e90cf60dd21f4c9db06362f021bac1e70d421fdc1ba831b07d10dd63ab8743275a0dd40f88c4687d327c451689db07d228f2279c10906e2033c0f3851f1bd62bfc5a886a10fee2c443ab82ef07d22d84833865b0cb2498405a815b04c60db2223c4b71c19059e4d689ab137226fc4db82ef02cd04260f3844709e648ec0f380cf0b76169c33d85fd0c6217bc1738df50c1a0c6c34f8a8902121fda2fec1e7019e0cec31885efa50a2b522d3c631063d15763188a8089e7079c91d80cf0aba19ec2d382e71bea183431884f28b4f18c4534455d8c622942223cbc7088e19ec31886a1132a26744cf83e90fed111e0678631067626a20f3c06b0902079a18fc993063629ca0f3c55d088e079c06783710b160b7422391110fee1e843ab8743075a169c86d81f10b9651341319489063e126460c897513cd169e2d384990e520c6c5dd45a797724a144e841e7819e0dc42c582dd03ce2d2424c8b4683cf033c1b8858b05ba44443fb87a103ce12649a48b2c83cf2cac1f281e68b174794833455d8c62111c06791110fee1d0c2ae858b24ae19d4a0d8a6a8b170b8c88887f70f4229445308a570932297c2c584c125ea296a2c5d1110fee1d5c930815b21ee294a2aec0cf05c6111c88887f50fee1d5c4d089a5132626442d492e9093213044cf926102b643dc4ca4447819e0eee25b92d2819f01ac02681f10c5e033c1dd860722122e6a1ddc04d03e2436c4e592851755033e31783bb0c5e033c3008446819f18bc57a867b0d421fdc3ab863114b2157406794868abb18bc02681f115ea19ec35087f70fa22cfc2d4855d0b99033e582826305de033c1b3455d964e149e1f28b3688b710d494040758fee1d0c3ab8c9e809b01ac026943d00ea07044de92f3144d0136035943d009a01d458f89fd024224fc5c9813724be2fd2217c08f06f50b3622d91108153416494a407580d60b3403a862f015204dc026842f0a4e0c6c62881c919a5149e51c8b14885f18c409b89f5143228844f089b30d2a0bb436186a51e161b041be87f70ffe07cc2a58dc30eae1f2c2cd8f5722ed0b3603a862f015204dc026863122221fdc3ab87430a4e162c51c8c9f250a302a03ac62f015250f42ae86310b4e01d421782cc84b31a54362923b04b110be09b831b19b2245421742cd90fe10bc5a1407594b215ac54382cd00ea44dc55d45a790522884217899a8afb04a418685cb20f9157605481370c6218bc02685270b1615f488887f70f421d0c318855d160a302c2d391fa8abb4444400876d0fea402c3fb87570e860e0464f92db222e0e940e281bd10fa21ec59c855d219d15f6054813722221fdc3a187570c5e01342be946f004a1f222d3c77117f9162e6288b151ebe2faa2bec6310e0615f452c4527a22220043b687f70e8627d44f089b3222e3d6c88180ed224d10be34a86c504b32e1c44d86c0843b098c9d240a9809a02a4317821d2476180412c842f0a4e1ce467481c91439149e0e68cec885f317c39c8c5a84b3181c2ff804d00d61a745cd842f164e0bac31884f105b2096410a90410e9e1d0c2e392b2885f181c61f421d809a02a4317806b0b4e18c42f7867b0d421fdc3fe87430f064acc293842f009a01ac2d385ef0cf625442c5867b0d421fdc3ab81c902f208722c5c58b13c1)) (q (ReplayFast.packedGroup 6 0x3440ad898882e305c41be8091191e30e41bf838117c61e3c6a44171987205c42a283c9299e2e845b88d4305b23444a4d910b0e82438c8bb826324fe527a0b8cd11149a01ac5b88c39025250843a0874921c61e9449d815b02ba34cc46f90871a4902460b886eb03d6089c6998d1101224d0c5f1422782e2350c084949e82e305c452682e1044d0c4e1738df485c30b84699806b16e205c4526809117c6048492b87490f4a492468842e180d62dc40b88a4d15d602445f1831311be358c170431380d62dc40b8809117c6349452692570e921e949398d1085c333d40ad930085af19bc5bb417195d605c43c342139132504a0b8c54715d6501c0e3409183d6084c61c910b0e921f2c3d28d1101220dcc0b88d3f264a4bdc7b48d3309820f7c497866f1a862894274417198720bb4688817125ae34920b8c1710121084e08f801729323442048cc3900d62dc4176821319ea2934090910b0e821d2487187150122056c0ae8d331a22490469288df044f070c69f409191f60242109c06b18722dc41098d331a220eac0df4213821200b4404409182fe02449238aea83d701ac5b841c78c62350a0b8d24b06a60b5c0f5415f8ba20fc2097c3c508b20fd498c8094823b1994333811c81ff0c7c1134087846e08fc321402d8d2e00741e98512804b46042038fd50bc63e6a00ec2e308f60d4c43483d300d60d4c199801d08f604cc9088395090200940b882d10d3614241c9831305c212f435886b30b4a19241a3912302be00b412688eb01fd00b60358133005a01e42fc402d826611d40e3804d061e2d3c78d401d80d600b400e802b2496498c09782e324b2084c966924d009a021c421439d873a299a2c5d26f0dad15ce7ae910a8ad31e843a1857c854b0e043008f5b0c620e9419a86d701da0684152450f86be21a225cc6a1222219dc66743e78c7629fa164d18d0b5a143a142c0ed0502455c0e082c8832f065c0c9810d28c1078e30983e713e5017ea378e7080b738a4716851b1c01015e8058328807315cca06856900ae017c2b8861f048e18642b480230072468c32340398ae2187c2b48039049608d4126824700b605dc36692790972387415382850dd1016e0f1858b0ad2007c02f805b00ae376413880d50ea606322c5c573281916168d186408ae7188c2b8d21f0c8515a60f1806b0425069e0d3921b17bd069e0d3856913b215c45ec810903922e5a2b4c1770ad206a42c54571852a15a62b48a7e843b194410e85f08adb204c2f445698c6250345ef4477a0623bd49bf84768abb39ac208446788ce1ad2104c209276d147e00f8ee68a0b0f7422744ed818a462225dc2bd20bd105620b8415018e408a25cceb51b8a107c75944a5a14e04bc504856888f74b34288446d8062007c10944379f3a123c7d143ef826e0e92156c1d9055a1b8a17fc6b3052e11ea16dc66d20350b4617f82da844309342eb41eb8a120ccc39781eb05a2217c1108573011612e494643758c220dd21f6c61f03fe50242d743d38c3e291a1ddc53f088a1412096c12923e604b21dcc3ed07de2822065c69901950eae688812914990e765698129134d0dd634c948703d217d21a7c37926610c7e001893905023c32043c087003a00b4044886d04263972189c0db244603320fdc2fd03f5088619981eb063e217a0f5c373072a0ee20afc2fd044207940f5815e85f7023c2c542298d3208a417d421b82ba0c4c49d41fb83f6086a190c69508ad0c7e2a2856d099a144218ec05b04250c1621f80cc8197032c96f42fb8c3217d2136c26d03750b6e268857085530e7c372426587ca0f8c62841f78c8e1b0c36081b90dc905060048141014a0de41398547009605dc34e85bb00d60b6461d80d11ca20e8c0fb84bb0172181c132836100f638bc7e28ebb1f9a0aa487542658d6a092c1268da11b1e354c6b08d97056e43aa0fbc14100120b6406885bb075505060a084b729a10506a6881410bfe4b420a0c5bb0d3a002402594d100d60d8413281f70b76012ca68869d001201ac1b0840103ce186479b80b904ca0e8c1ba869f0fee0c743ab87a10c6205047b389dd22ee3f2c7e481f31eae108c7de82531c4509960358361249a151c323913700de190416982e504a60994098846d05f50b2e3a187570155099e32387d524760f4a0c5c06b1bae02941bc8547111a062c0c942659dc233120fbc5bb0641079e22288a8809701ac02541bb8a824e241ce418b821a4f2a025c04b29a1050654493491519012e1dd804a8157442c393893a8137448421b819081170d3c055875280971a7428a83e90b7600241b9814101161a74a68848105ba0dcc2a2804b0792196c32b86592882062c16d809b27e5062e2a284b301b646440d881b92166104c283851082cf18c4544414180121a74171851506e64ebc32c804b0c5237f4880834e825b057491a410986e2162a082c43b06690026035800881d70f7c2e640cf9d46178c76540199fda178c7d6400983ce033c084812d0676099473382731ec6002415c867902ce062c35087f70e860b2c0dd82eb20d2436c0fb81f303921a843fa874d289e1fdc3ab80eb0b861fac08284c7099627944188019200a50b4398826681d7279c5179005187a50b40a08267020603aa0ddc0cf06760ae433c818b0d421fd40e489c5139e27444eb84c703750b2e08480cf0676) (ReplayFast.packedGroup 6 0xf0c3ec8402800f199c33181591e02361c02a8b9f1b0e4692002c365010215641b2808102ca069485a9444800302fc06180050cc6000474d80f31c16001c0bb8159078a3c0417b80550949001e0008e9b01ea3e5c0038fa3004a3e842cc84850336002c380871a8017000474d800b01ea3e5c07980071f4600947d08005018607441d78f99067a0f12000c0071f4600947d08599090a066c06e807f001a12a43cb87950f36435438c816f03a202540008043007600f47c28e0b048a3e5c1638098801703cc3394007808a002c00280c301e63a6c08a8006801701140bb8007800e3e6c0cd80251f4203e40798f971d36117c40186f10f3a1dec7d34007800a001c07780251f42037406f8e0b01f203cc7cb8e9b00fe1f3c7ce8069090605bc04b8f010082002c04986e7090e1f320b7c005018605dc08ac17b235e3db2077c19f033a3e6408a8f4081bf01cc022c007000a199c33180c31b0e006c339400b800a198c33480c51b0e09cc13b80ee800f001c00584f91f39002e06f8f9b01e63a6c02280251f42117c271859f0eee1e2486a800a800f138c06f8f9b004a3e8470584f91f3a00fc00340efa8ea3e5206fc00509fa3d040a98f01012f01ac08793ca801b00942308fa0801703cc74d81db1e020374061809501de05dc0bd851702de3db2002c0df1d3606ac0028f9b004a3e8422f80f91f2e066c7d3877b0f2e191486a83d2800b06ac06f8e9b004a3e840298407035603e47cb80df1d3600947d0800d1f3a120c0cd80dd000a3e142558096800b06ac07c80df1d3600347ce800b033600946c381e5000a01bc2e88648800b00947d084830336037406189e326e6165c28b84a90f2e1c1c3c490d501de12240ed80051f3e3c0429783d1174a3db4693816283cb014c27d84f50cd6173c8be41ab8022002a077c0dd0186076c04a848908a5037e00580f300230794705400d8016031c6c3800d00223a6c07980f504bd004600587cf1f36066c0128fa101ba117c0088f9701f2382c06f913b1f4d037e3cb90d508a20fd2008c00b004a361c063800d058a1912006c4f907ae25c2005c0251f423e8c2cc8fa300163e740088e9b1f4e037c7cb80f91c1601a40cd80251f42030c07787fb0f321e540d587bb0c6e0034339815909c60a120d5c19b018643243af87e509c63d040ac828481df01fc0128fa1033603ba06fc07f00d200947d0819b055603ba008c00b1f3a3e8c0128fa1090a066c06e84af01e601a40128fa1090a066c06e87990f2a43240d5803d040a00443398f6d0806138c9ef400b8016037c74d81ab81ea06aa06fcfa30016037c70580f90357121c7cb40df804a3e84242819b03561e6437080de88a301cc061867309fe009a005c0251f423e8c242800b1d3603cc0d58e0b00c600947d0848501ba1e5410286731ba63db20d5c19b004a3e8406e84ae801700947d08fa3090a066c06e80c700fe002c7a0806503561f3437e87950f8612a4228845f08aa3e6c7cf90250a2e158c27191be801701fc0128fa11f46121422c84e308e21dbc01e800b20623e7c22a843888e3066c0128fa101ba031c3ca84a908be46fc7cd44599f46068403f80251f4212140cd80dd08e21f349ac87950a2e12a4228845508b111c60cd84ff11f1114e78083d11f3d066e0128fa1018e066c2298fa5085a109c7058f9b01f203cc8df87cf1f2e3a6c27184ff1f4616640d08f4100ca11c4243c2ab1f4d11c60128fa1090a01fc06e876326b2114422a851708b340947cf44538336031c7d384531f4611c47cd91bf09fe3d0403281ab08b219ca23dc7c10c7111660128fa1090e037407c80f31f2e3a6c155807f0daa1162238c4531f4600947d0848701ba10a470580f901e63e5c74d845f07a616642564453804a3e84243819b01ba031c06187cf292213e47cd8f9f082210a404284530066382c07c80f3227e3e5c74d8f4107a60aac032819d0da9066e0128fa101ba3a447ce80f901e601a4241841b08423e5c74d8f9b1f4a01fc22c86e721aa3e9c15586f5007a066a22cc05307a6101e228845523ae3e7a1e9c097049a3e121e8c17702f63db4086896e804b00947d34311a4f201ac9e5402581f6382c0128fa303cb19cc0ac84fd174a3c02012c1e501fa3e5c07d8e0b00c603dc74d80c30926068437690c9004a49e407d80c7018645fc33940259c1619cc0ac8f01004e138c27f80251f39079607d8e0b018607940ac8673050b009c780419b833606747d18f6d0b6a3d020f2c1e5034206747d184fd1e8107961e98f9d092203f47cb82ab01f6382c03180f71d3601fc06e80c3017e361c37a87cd21aa1cdc0ac8673078a0a1478084f70a0205147c281e507a20c449e543f583b63c021e9c0fb08e213fc33943c59c1619cc0ac90b11e010eae42992f8872707c4a1e43478cde40520cac19504c6430a199c37922220e043fb88010eae1db477683b1058a056c6fd927e863f01ac5a542e186fe05c2136c137066905ae0b584d524c1027e1bc82a10532027c13642b199de281c0908b28850f50843a087b121c647144bf91d2838f187c8c64171911a047c88587410e86438c3b485bf22ed02460e38091191e05c40e68d3e838f2bac0e38aeb0f0e262c1f6861f00620a1c13893d4844f155415841eb870202940f587690e861d5c8858fd7127507ae88b82c51dda))) (q (q (ReplayFast.packedGroup 6 0x2dcc3fb87f510021d5c805874d0eda065457d8fe11ba218d406f9117200a50b40d080ed055906562ed817d00a22d9c5b988010eda1fd48058b69163a00e4139888b111e16241f79091076218d431b8bc282fb1fbc01c4051877e01420bcc62f16c5014601c8051167618bc3758b6282df0ba4335405196ce19dc35087f70fa200e4448816f281e0de42a380a516c60b6415085a9028207c4028416f963a2d9c33b803911221a84400876d02de2d8c2d693d5243605f41458627051a163c6f7416f8012022634a8b870d8642240fb4051970e1a542e683df0d8607dc044839f087e205a01cc16f16ce188c0288b1d02f216b4596819516ca05bc5b392e116d24b3457d803903360b1440a907f0d1a2d541ff87ac833746343248465059100e60288b1d02f2476c8bc8039196501460b78b6702f216b446c91db032a3d4c0f082e306be427412f80fb00a106560b78b6702f71a2c3c08617255d05e65b1863114c105be530817b287e05e4530837b02de05f633793d5116a4804233846b0c8e487c6f7417982f22d9433b8a610c6218cc5b18b3b27aa486c2d6803916b6175ca19801b07be1c2a0bcca6102f205ee3188b6282f322446578f0514c205bc1ef8b690cea486c85093f082df18cc59d416b86a6500a0b2d14d198e047c0ad917281e352ec26740df81be503407840df81e218740b2801b00d62c2c09280df1bed05960f8943d01e1052e3558f1e822f48b4a1e40f1980630b40358b0b029630c4303811717e618c454780f105b205940f880d110e505963188a8f211a047c090888d13d1045e61681170c622a3a08bcc2d029630c42398116829730b407892cd0295045e0a081168297052c3118165266e4a1a0b2cbf30c4601ac5858b7f25c230cc0b28a8f03ea0eaa0b2c66d203621ca0a5c1411861033e0678ed48117022c2fb412f969e002441641158b2626ba045c08b097a4aa2045c56f01162e0c363408b822a15bc945853d01b2031c06b92a9092a12c4101808b0df5045629e83710fe103d6800904c81df1f1c99c40e18c3a463206fc3df231901468a980510bb1032e9fe87050c3e00a4a0640c982ba0a1a05fc57127a902d65498aed07022a9204cc1a717a1025e091812115ed022e72d808b0cc20cfa04ac15b23b1024e1c08104811b2e1c32382a90f1d02265c3878f073e089202ed401010e0d2a02ac16b088a1f8c37780a10e8e11d413780b4809313141c1404596ae13041ef8d63144a2d8a020d2f31a1d00ee2a38379014a065414f401b8076006c3f78acc807700ec681801b0dd62b3201dcd07004a05043178cd2805f0e041f740259a0e00946328c1b00362b34499802f1a121a540358b490076340c3178b8719a600f616c81f680774f54131943d03e2440c3a0878f21c60c2a017c13718360e0413681a107de4444400876d076224b400d849312620e6a012cc1b1a0e04dc00d8acd0fbe342488887f7005e1d5c3a1801b159a0bb488181f1289a098c1b3837d0681006e0128bbb007631942408d05007a341c0258d030b5a006a01ec03b18ca0d7c79e403b8c62340c012803b058a50e201dcbbb18361d9c13193d4804b306c9668d07004a00be0358b48804b04dc13982ed0c62340c1ba8d050cee1a843fb874307260c1a00dc06b169237cc0f890db0c0a3292008c06b09ca188428a400d8a861514026400b8216013c012400785d63004834400582164f2a000c001000a382c0038f4102a620147804007800a382c003800b1f4a00347d0800102723e6c9ef84e31ba609341298f9d22b23e147cb8e9b05022dd2006c00b1f4a001c0028e0b049a37748ac82531f0a3c0474d8f9700fe03840be91570dce374c2da8f9d1f4610dc7d3806903422192005c00727be138c9ee80051c16000409b8dd3027216d47ce8f9b086e10748c0877d00a21f5c7c285c91c2e182a003c0051c160004003945d22463e8c780800102723e6c0248f6d02f201448ac806b1f0a3a6c0c680e1025e3e7c0058fa504a63e5c85f91571f321b9c0da913f1f3a10dc03484870409002e7c291231f36172400590311f3a10746f78a0e8017012427184ff1f3a10dc1e1841d230233bc1c84007800a382c0008804800b01cc0ac86731e02042c002800709fe46740a580cb01ae105a003c00500e600440ac8f010ce6001c03581b50192042c9e5800b029a0d0c3478510801701cc93c8f9b086e3e740858d8709c613dc280800b1d36015440d400780e6004421b8f9d02b23c04339810b01ce052c271806b27963e6c93c803f236e4602002c07300223e8c0d081591e0219cc08580e700c600046c386690cc6199c0038e9b00fe00ec01e8323067a0bf417b8f9927963e6c02080451f3a10dc00680051eda02240ba91b3035e4f7c9dd8177005e34d4271805d0ec23e847128b74800b00ec7d181a101ce05ec09780051f3d003606a82a300361bdc27190c923010016046815b1f3200ec7d18063001a01747ca82af0009017603f827104e63e9c04982b70da9011627f93df1eda05ec09790311f3d010608593cb1f3600ec0399279085213fc8188fa1203a4f7c7cf90a71eda05dc097403d800e3a6c039801102b23c04339810b078a4f74863919d0192138c7ce843706220032012c06b026900367b68fa300163e6c02e813514160f041e784031f3e1ddc28d916a8017) (ReplayFast.packedGroup 6 0x1d640fa8751126e1cd470888ae802f0494318816d119d003e007801726fa0594441939b105e04840b688c282cb4df4284866d02ca05cc5bb881c82e714249be8165024a05b49cd882082cb02bc38987450f4605940948dec82cb49cc44240af810201fc13b4017802e21ac00786310196260200bc371127a05943ad88d506e202bc007808100fe020c41a836b06da22741be82ef0ce222e4036834d2332005c0b983b705260a247434165815e21040078081010a01fc38a87b723ce471444e891712c102be057800f270a1964035889d18820df42a2837300fa0b74a2088d502da059408f84b30362036a057c86b001e0b5c0be400f815e003c0bc896100d622740c9c0ad127905f6318898082f301ac0bc817d1106021404081930a4647dc286854b22b625020c9c7b90eba20d4461417da3ea02b4091881d02fa23f443e417d810a020476b83e110f105e6444892b024a23240b6d209106902ce41a88c8815f003c4b9895926fa05f400d80ad824a47d2007c179042e003c90940a780fe177c2f08ecc801f143c33683970d56185c353835b1e8e003c22280ad05ce48640538665003e0eea056c08500fe020c75581e91d8e3a7a007c397010201fc00780ad015e02cc74486650a62189a059d47505aa13b432340af80fe020c75340ad89a6064c056400f872e020403f8083001e3a9c1058f6e801f0e5c0f4800f01aa0e549d49474801f07a4040807f015e4e6405993a902da189ca3a8e89001e4fba057c08100fe51cc82484d5004205b40578e88842f085c4c0863110d604243178922842f085c1938840842f085c035889c842f24f4040807f23ce1c3c871883511a905e6040807f00d6085c0bc889d11aa20d43ad87150de621048f3893c82f305e41374277824605fa137c06b0cda09961cb81c3103905e60bc8f0303861a24318932f1071095e0fa8e3082f319b41cb81c3103205e440f882f10424d5c8358834842f01ac040807f12e605f47818837042e21840bc85b11161085e035817d0d12085c035817d0102020c71880de842f07d4997896a834b2394479808b11cd02e60a0804b04ca02e400d935b0c5e2ec448e8c99200e181c12b87f70fea200466d87d10f421d343b681dd09b233b4327865304ee06944b193790b9a41042ed8290817318bc2dd80b905160f94443864f0c0e1a943fb87d10b9a07c413288010eda073c3fa874d0eae13143298257028200240258631050a0de41439299042e0a8460b826f18190a8630381410012128c0d2855726f241042a582c525ba346404f8918850f2eb45d781dd050e2eda10bc8870c0e1a943fb88010eda1fd43a6864b0282085c03592f316090a1655d8abd296e0a12145c26502820024318862f192a2eac30390070fee20043b682a103e2436c14542a18eae2ae41bc8bab2532302a132c141009618c469c81410012012c3178a9911ba2e2461f83790cf6181c443826504ae1a8c32784c518a61fdc62a826f0fa21d5c2a085810896317c2e6881717d607c468f8298853f01ac58b428b80d62cda10bc75706fe50b480281cf042e0ec2143d07b10021db46588b79213e445c0ddc54b058a346404fc3790a82027c5ce81ba850b2b1c2788a7122220e143fb909f0eae152c2a88abd0a82118c4948a8684ef05045d883850c62246c48e8ce90c024a5419a83a51002124c31b876d17860ec2137c04b0282077212bc607062d03fe17192130c8e188c4348f3d01960074909940305c612dc25e8257049a01ec010804d100a02b41de9049025e03fc6dd425785c6120479e84b5096e09bca0182570b42168c85683bd207618a418c86650a6a46cc03b426f803a400c31485b905860ef20c9d0a5077906060c0803881e701ec079819281e301ac078426d8c5e34ba015c033003e00ac018866f0b9e1cca135c66f0772173c1f5425f825e08966b586b4812f025c4e68125135508163178cd88303442c06f40f5a60e03d428e81808407036c36182bd0c8d00fe01f8abe83ef440c06f41e5971a24ea0f0c2eb226641a20edc06b06c107666ff907c83a304dc35241b59c3241a20d7d23b062506ae0458398801f03dc00741a3834651e20d3d40f09bd046e6f2811a834b0e14729419fa46220342e0921c833b330c50981c91899066e09381958c3e02fa093c127180905ae09b9110824f06540b58127033a05ac0cd8c4906e60b8ca1a419b997e0e1c34082ed1206066c35e8dd10926067c3a087430e9a438c3b48331065e40149f3911703460764153827911dd067e9ab8ca6833732fc191819d101a204c3a187570eda312c802911703e224440cd419d941e3a64a1d816b997e332408381371eb214b4083819d02d631220ceccbf199219d408381370d4220043b687f70eae4e3c0f883811eb6445c2c5819b84c60b141d48ab0832b01ac59740bf817e476a01cc17d16ce014401c86eb16c611cc025417986aa523a024c7a10f660122028c05116ca00e44488179032a10645b3819d026e066a0cec5b32432521c1359293011a0ae416f8586833701445b28179032a10645b385b324322d6ca4382630072037c58e8b690b120ccc88889bb0fee05743ab836a832b05e40288b65007202c45b181410fde2d9a0bccb3b007201445b280b102f1014602885ff229200e2028c5db163a00e4139888b00a22da433e817d16ce)) (q (ReplayFast.packedGroup 6 0x3c443a40ad802e0704035881d015a20ba067c875106a22f2053c0a701ee033c46b40f7819e022c06f80fd019e005c41040cf802e029c06780f7108a022c0e6883681ef03f4040807f01ee01ac04580392396006a07bc0a7010201fc4a081190eb61c548f380f68233029c41a80f681fb029c0e480ce81ef01ac45040cf8a2e005c00780f70349029e007801701fa208c06780a7006a19b4040807f20ce238446d88bd0c5e23a46b7820f239621d207ec1cd019d029e00b808f01fa072441080a710621d742b640fd802e003c07bc1c31045033e00b800f010201fc067882311ce14f408c88bd10ea20d43ad871501e3479c47040d980d60142067c017038220dc0658295107218bc41340a7802e003c0408083104247644114035801e23c400b81c11081005e00b806b113a00d40c98960806b005c2a088d5002e01ac44e8177006a21ac0d4816d023e2234491862f116a260201ac0170102020c035889d11aa38c40f881f5287a260200bc00f002e00d2050c125003500d6050803506ae0204042807f1d6e061c7bf40a1806a0284040808500fe0e8c05380d911ae22941c280ce81b3028401a80a7074619b4040808500fe036445d837f1f06061476040d9814200d405383a30102021403f8381019f3e0c0c38ec0814f020404288bd11e6239c453838721ee1d6c3ae87b7102647dc839885711ca152c9dd88e2806b020401a854b014e4b3406788bd114e43dc88a87f2819f01ac96680a7006a152c0408083019e21c40b2886e819f036401a854b014e4b3406780f1039a037a078c08101064ecc718867d0d0207c40fa835b0b5622ca067c081010605cc42540a7814225dc0e688f2806b020c01a80a7023a01fc0c38eac814f047401a80a100fe020c0c380cf01e23aa40d880a681e301fc04181b10745033e03f80831d5d029e35c88f311ae0dfc45d4035a54e00d406c81e900fe03dc0bd835b12be05e201ac11d014e05d495380d900fe05ec1ad90d3092a07a49f080fd0c7e00d44c7938d02d21acc20294bd019e177c2ee8e9c814f05d403f80d9014203c40c1807f02f60d6c4af80a71daa1aac75e418383d23a9407b85991f6105d607b92a6823b047406c81e9010201fc953817527c200840bd862306b6060c7428e970bbe3a520c1c46923b905d632180f7010201fc3558e8881ef125423480f7097d047604080830f7e3ddc0ba8f7527aa03642cc811c82eb11a424a83190c5215042c1411d8fb62182078c0810106239c4bb80df1be219f40bd835a81434b2c0c180d901e205d404180811ef602843148081010616cc1ad945b1ee2178c2ee8f6b1ef208fc7b740a182ea1efc98b866d00fa15fc31483190b72151c35a80a108ea062427e811c82eb4c5c344866d010201fc0f4862520be06e4a39890f1c3e14ac04e858d1d0a3a5c28191711a9a3a3a078c68901b219b407892cb20be139ca3940f18306061c03f8083259614bc0ba81d31cf2043407841b186ae3a9a0c1c66d0306061482f80d9010202140418f73058203320c3c66d030b06140c386b48307417c03f808501063aac65c8289124103661a7826f01b2021403f8cb902ea39fc1bc91ff030603c60a9800281b303c41a7826f0cda01fc0d980d901ae4c5c24d83a7036e085c0ba906108de10fc312866b03621a3c345827706b6400c1428178836706cc0dbc26f0f7e03c41bc92cb036e447414e41b780fe09bc0418eaf01e24b2c75687bf069e0de475481b7265606c20d9c0f1069e09bc03f92cb03661a34347868b07460d6ca2d9003042e05e40ba820a836703c41a792cb0cda06cc8ea821720c211bc572421781e24b2c1a7826f0102021403f8e931d2e3a2c35c88f311ae25944a0837f238a22ec3dc875d1d1220d41a888a083670b6c0d9420b850a09da0d9c0f125960d3c13783790cda01fc1ed902521a2113c2828033036605d49ed81b104ee0a147648ec504160a1c473420b84161f142cd841b042e1174492421784161e7c10b88fe850b0a1403f81b71d9a13ac740427780fe3b0c75f8e7b09d625244aa8551128906ce07892cb069e09bc040807f1d263a5c7728e8d036606dc745898d1d1106de35c828512ee15344b241b3810201fc316939f1d1633c420540f184de020403f80f1018606cc0db818d1cee20140ab8dbc81e30d3c817826f0cda020403f82db04ee1274a23858d0b2200cc1ee80f103a63a2419b905e84ef40bc3368cb920c2139c335806b04ee16b44b581cd11d10a261ab8eb6850f25dc1c080de850b238c4aa8381118909be1bc866d125e01ac052826f04ef0a1413b862f123109de040808504ee4712142c62f122509de13b862f10f909de3dc875d106a18bc460426f80d6020404283f9119e257444a88350eb61edc8e28936842f020404291f70aa21ee43db875d1022073445e88e1106a1fcc26288750796229a105c0810106438c10588e512ca4764464420ba1c61ec40408085010647dc29291f111ad06c60ba90250cda1a3472085070a0a035c237417d8c5e236a00bd427002d05e67508ed30bc63b2200bc00f00d6005a0b9c84902cb1a049d940178a12005c0b28882802f02040428083002e21d443c888510e2032c44a83e51dae222404588a10cfe4ecc317854b11a621f200bc12502da212c065801682cb020404188e1124e216446188351c62) (ReplayFast.packedGroup 6 0x4b34542806b14a62a4c09b831b132a05ac1f2884d01be1b64443862f0d4a2a2c26084c5150e1ffc54687cb13ee01520b5c06b14a604dc54283e502fa2a2c2ba8a9502d61fdc3d08f6882fb0c5c542416d82da371a007c00f05490186007806082f3003c9ac4175801e51ea0b9c00f1fb505be007929c82db003c3654169801e1bf205ec00f0179059600786f48287003c37b411d801e443a037c00f100d00fe00790c0803b047401f85bb00de04dc0358229003a12e43fb87430eae050c0fa816502d20b641bc81a70752098c2b2910b23a6047c0ad844c82d3003c2dd806f156e21445598a970cea0a9454241658562442c9798bfe828704dc03585bb00de2cd43178b2706de12dc594818b052a0ac41668b2a823b16ec037813700d6047459a8b290c5e2c9c25b8143059a2cac2228b7b03cd050e035811f056222341b7411d826e04740b5938f0fee3bbc0928bfe823b16ec0378cad024a423201fc22903e216ec037813700d6047401f84b90fee18c452b932d155500fe13983c905b2069c1f88143049608d41268d531b1e366401f8000828736ac6ca8d9f0fc208c46ad803f1b15047611481f1026e01ac00e82b10b7601bc25c87f71dde26c40e08b1282330e1c17786810986154c0cf9104822f10f407ec3e30a4d03de0e181c118f103c6355873e81d70efc00b40cfa33e12dc92683b5283a398205fc1c1145d02be035936a8153065403740a599fa4a1451b4017802e34dc0358b6125e6340200bc0171a3634040358b61259a253c5e9408586be03fa00bc0851a62005c68040858d1a4cbc2848c7f039a34aa041c1251e51005e00b8cbd07ca01ac9668b6117a60bac9a040179a6e005c3178ce4802f1a7400b806b0105005e0a081370c622b843528379014a1fdc7b287430f42192c329801716c207642e590de802f18c45708379014a050409b86a51eca1cec68d84c112ce1de42dc85b7002d020e6808a3d16c204a479a8d3681033e2424f827b1f1501fe23283f280fb385472585e31cad00ee8d180fb204500d608f803a802f02942a38222801f003c01a87f703a2003c00b807f00fa229401a87f70cf61a842ff88d70ed202041d8837d24e202fc1ad9295119d0206162943680fb020c007801700fa00d43fb867b0d4217fc429876680fb00d43fb800f0d4a01ac4378083010238c40f8943300fa22cc31788aa80ff003c01a879280fb003c0a088b2806b1d5c08e807d015e03c401a807f022e07c4042806b0231021622287570e861f440078303060e02a407e81410ca24e5c09b80ea80ff1d5c07b40358eae03dc3d9807f010a01ac01a40858606033a03fc757001e021403f844500d603f408c80a90282029406881371d9e094475b41198eae005c040808310e2476461e836b114221bc1be878e81e302bc3ab80f101ef01ac43e8835118103c604280810f664714388807f281e486c08c91e7106502be0578ab5001d02be057863101ee1d5c07840af8f661d5c00b8081010a020c49b891f238a25740f680af130901f6317807d0eae18cc035884701e320d4425407d8eae03c40f8807c81e350f403580fc80fb1d5c3a1807d00d6050c95980f082871d5c00b808310de4014438407d828601ac3d98757002e01f40408083112a00d433785ad0422080400a887123b222841b6869502dd050e00792f30eae0476035811c823301ac44440afa3b2233a00bc0af00d6005c059c35301fd02be057861f2426005a057c00f002e012c05788b30cf64adc350800e815f005c3fb80b3023201ac3ab80fd015e04764618835110502be3ab80af072e1964317811d106a4864460411da43221f2057c711015202bc40e40a98eae1c44040807f106a02a208cc7f7022f01ac06740fd90b62252067c7b30eae0204042803501fa20d406740fd8f661d5c4618835006902ce33787f70f661c44040808500fe02cc07e80cb01be01ac43881170fbe235c8fb88c9072e478208bc06b10e250f442587b30e86020404281f1060e18cc32988c10a4a480422288c881fb01ac3fb80b30cde032c39087f70eae20d401c87b30102021445091f704ca2222059c7570e860204041806b016620d464d886e816701ac0598870819f471446440358102021401a40b3822e2292054d1e7104100d644191c51111005e0078017019623a401a814102f900d6035800f006a23cc0b587f70eae033a01ac06b10ea005c06588e90102020c12c88bd04ae213a00bc00f002e0e4c47480b900d60e4c474800f04520d6c05480ce802f00d43fb806b10ea003c8848016806b1d5c03580ce802f1a9409b88a6801f02cc007806b10ea005c01a80fd0e261d1492b92cd114d03f6059800f00d621d403f8017024202040bf40f780d6211a078c835114902ce0e08016815b1d5488b40a78c62049a00bc017014e207c9668034814f005c035881d014e20640408083015a0a0c7188820815b005c053881900d62074175803500fe020c0a181f103ea35bc41c40a780d6005c00780a710ea070440e40a7815a029c00780b301e2070c00d40f1a39225640e688e48167029c00b8081010a20cc41791c50f721d7441a8820815b00d40408085015a1c3c3d890e30166471429284c70a12249a059c06b014e02cc44440ad80d6029c00b808100fe03c405688331112479c49540f1802e003c040807f1046)))) (q (q (q (ReplayFast.packedGroup 6 0x34bc67f82eb003a0f9462140a5a87e03a400480a481d301aca1d8b5f001250fc5ae40d981c2345a04dc09b064600240358b1f05d643f44fe40a980d62c7a04dc1a5007701ac01d87f7200d00ee01d832300122dbc52587430eae250c0f28c3680cf01ac5b74061817614ea01dc67b070a00ec03086a1074a0cd43fa8801092606843a6876d07620aac076806680c300ec2ff809b00c208541918009142216cc9c191b481370c8c004803b00d6026c162915516d5026e04d937880cf019c31c409ba3d21daa033c7650f8205a40b78067065900ee191803b01364de43b587f90066444204dc06b070a0c8c004801d0c0a0e9419a86370c6a152c0d080ed0e0a01340f890db167a224c0a3403b806600ea030c385263a1b6c87d403b80120e1433d86a1066a1fdc3fa8743201600ec0e48551146e0e3c0d8806b137900ee33d86a110021db41c283a50c6a18dc51f83b1038a06f44b4867b0d421fdc3a180d9261200fa019c605003900860358afc8017008400580330c86093412a94b30482368400084ff0136178c6cd40338066002c0a18646806701840058643004200cc05494b30076372a054c5db0042093412a82410137008400591591b02363c00087bd1ac10186336803309f216842854021804219b401985a10a2900ce0058646804319bc010866d02aa03a41f8402182aa00840308033015237340058643003a107c337866d096e1e3409384b50b2e19c40ab8159049601340bb818f013604d446890b31ac9026e35786b11af2026c6d241278016364c09a81571ae503a625b8514815319b428a8597015204d40ab8d76815306840058d9101d2018c6d3848f1b5a0aac0b487c302860684357866f0d6219b4338851109c6159c35c8da322420ce404d812f1ad9018600e803302aa19bc33681571af604d428a80611b5d0086010803302aa19bc00e8dcd096e12d41f88d99083e10ac6cd8d9f09fe186420b4061883e12dc1f88da8806719b4288806102aa1284005866f0cda372c1fd8497003a373425b83f11aaa354c18780a922ba190c6e5800b0d5e195c338824b0c3223440269289006642cc73a9480815304dc0e88785086101866ac81550cda354c28884e309fe14546ab848f00d2002c6a8866f096e00741f881271aaa06846ad83c31aba01848648409047e02a20aac6af0cda169428a41478c6600fa0a1c66d0a2a14442d08dca826b19b427f8510824f049c3f68d56824f10742128d548017002ca594021804235d2083c3871619002e00586570c32041c11b85f4820f002c30c866f0cae367c8da85f50c82007411c8d530856366423283f08043055c6a9400b8016008409380f90cb20b4c78c86408043094c093400b824e094c09380f900421abc33786b10cda19c412781350286002c083825e828737342bb8dcb00f6008c2c241358cae19749e84127804219b41718155026a48ec048814303e2049c8ae819b1b16356c0ce814702ae35f20cec2d3040236c42f18db683370b8c010866d02aa04d491d8091028607c4093915d05a6066c6a7894d033a08063f38640833b051c0ab8d70833719b409a80910bbe178416c8f471b65050e16c81430336090c6bf85df1b09066e357866f0d6219c412e8d53000211b42f091191b3630941124135804219b4171815505a60b6432c8135028604dc0ed8629240609720aac24704a2049a0a1cd830486367a09ac2e3004219b40f8812722ba04dc1288d8b00ce356c19186411b6e0ad470490e90a2a16846da84930342039c0a141278d5e19bc12e8d530c7e367400e8429084636646cd83f112be243423c40a99a9e355c2f18d5c804308dc11c82bb0d5e19bc358866d0ce2354c054822d004200c409a8225025e0554083c6af0d6239b2054c237047219b46a9823b1b3e04dc04880a909fe366c2ee8da08153055c6ba40a78aa202a200ec01d0fde029a054c4c52461029e00e80e1024e02a44408107003a029c3668623259a00a4537864325a2234c1628aaf1caa2ab2083c10728760072083ca970336029a00ec19b003a041a007c67503a21fd480587f70e8604dc88192db1eb600bc00781f3044d00760ce819b003a14520eccf350402135c0ec40ab870202aa00ec01d024d06760358b33180e067465d8cab0baa06fa0cec19d033716ec0cd419d92121bac09394a3015204246268295180e14fc668806b033a2ccc0f5c37903d508360d283bf1a19061603586c3045e1b0415e84b30582191c32c862b09da0614222842f1745082e106943c840304dc82e41f7970e1b140fe41e98a8612dc883941d05ca080a0dbc0ef18c213620d9c6890d2614420d8c04d245a2752078c0f109b902067c4808104ea3ac20d3c221231906961f494d0833f2e045868c29183a19ec7fa41938cde0dec833407d9c1e01f2070c0e10c3a032c99c82431add062e9e58a0c81c348040c592010c3a192423280e08317187416441898d0628520c3c1f7007106162338646830707443fb874309e6440c245401998c60062077c0ef03061452077c7ef00d603bc0f88b17153607d46b78c6681df0614633861d030603ba0c2c183030a02e463586310fde2a6a0c2c185259a31aa0c2c1d10fee1d0c5f69103053d060e0658c67030618bc7b18c508307032c971417f98160c6c4f040b7816e34f20bec167183905ae4b6886280ab) (ReplayFast.packedGroup 6 0x63c93a81750af21a242bd820280f3063c93a81750af215ec045868900d6036c03c809d213249941e780cf031a05bc83084e70b5a0362067c6df279616b40884079831e49d40ba857b0af2036c2ce85090356038406786ab02f201e40358133003a41dc72740cf82ea167434480ce80f3456403c894b08f905d607085090d12063c31192931cb206440ba86488323150c067418f8b424b2a0bcc61b1cb105d60ba824f04a63ffa0bac3f101e200720b7c18d0a3e074a0b4c16902de31cc31887ef153905be070816982d231d201ad103221607c401a4169802e01ac58c81d10fee1d0c077812522162fba005c00b20310596005855c82bf002c190406d801601b20aac00b081904d60058456825f002c497412b8016404a093c00b203504460058110820f002c9d74105801617ea07ec00b206503ae00585e681b3002c33540a9a2e6037a052c1c31491027e5a88a2d21f23082024c499005f14fc00940178042187c01091db005e008402485ad07ee027c2d691db003a191440a8016813f4634232920080930084a1e804902be4fe2024c1c7004100be1038e70804301ac01080b9003a181c017869d02820fc405491110fee1e8402483e50c5e4d2404f8012809300840a080a50d3a00740108607015244443fa874d0fee1d0c0a083f1005e076c0d28049070a2e9c07e83a31f8d02a60108141034a007430386a50fee08143a1862f176e4d5c5a140a58c5e2eaa04fc08b03b60e8c6588fc68097002c1e44049801600bc01080b900120f240a0870280430694017804b00ce00bc0258021005e012c0d280a50fea402c024809f1ba207342a5806b00a2298c31987051679027e017804b01510126017804b0152002c017809b003a012c0d280a510021db43fa900b0fee1e849bc8dd1058a07342a58d19013e004c18f8dc900920f241ea404b8096069405287f50e9a1fdc3a180af01de2e9c5de40af834a029404187f68097069406c402f803a4df4017804b034a02bc06ccbe11752343a05fc00b0d6902be33a804b034a02943fb874301b21ffc3e587f520161ecc05f80131fea2ef449a8325023e03ac057801a81d7012c5de8373034a02943fb87570a8a06440ad90f7033d03664168f35025502fe00581a5009602943fb869d01062ef41928397025d02be2a886dd0aa2504c822890b0f160e341c59453094e05d405e8791216a42f48fb8521099610e2052d07b1c8501be0058b76805f4df4025802f14c60b8c57e801d00de18cc8838b3c80df298c01c82e3034a2dbc2408b6b0c0a18cc59e806f0932004a037c107020900be171937d034a012c5b7801d09022dac84a87f70f4200bc03780390932004c0848b4b167a02161f0882d09c101be005837100da004c0258447167a43145a5402f80160dcc35a892f0a8e2d2c00990c51679005e1228c088027004c070806f005e31ec00e806f005e03bc1f28017171e2fc4177806b26822c6a037d37d010a004a034c73f003900be034802f002601ac0708b5c80d3002c0528069203600bc0574069805e18c40358a5e805f01bc31880bf0b2e00bc0348017024d02fe0758017002604d407080bf01b233f209ac017005e01a45e640d98026049407585091e2e0362093c0bf002503ae318806f805e004c0378069039a4b345e6406f802601bc075850915ad03ae017806f002e29dc1c282eb20ca1d3c5608aca80df002c1e480a480d307341c289570036253c9ab81250e821d0c003900b0ed23f846e883b1056a0684249803381da05e2017c0eb0025005e9668013824e004c0d280168027049c017940d02aa444400980331a59004e093802f026a004ca068bcf18520bbc63d8385290e098c7038366805f002c0098127028216ec05280b907920d22009c12703a220043b687f520161ff43e987f70eae04dc1918675026a02940bb806f02d22a7c42e8a8d222e00bc96d81a1055603b4249806902ca1b8c383801303be058c9f34169824e0744a06863102ab1fdc3a1813518f601ac6148b5d028f440c17680e880df01bc0a3806b024e07443fb87a10e86029458481d91831051e03786eb0da230a2037c6eb024e0744400876d0fea402c3fe87d30fee1d5c3a18137064619d40528177028e445c01792db01da068416282ab092601a413183a903e2440c0374147801602941bc813518f618bc80a8c5480df01ac0a3406987024e941b5865105ea0bcc0b1870d216a1f0403780bd0c7201a42f241478dd6049c09b8135014a2d7458d833326d504d6093806b281a051c5ae81351e6a33f20a3c127028702cc025413580d62d740928cfc824f04d4671826d0dd6049a09ac135281a34ba09ac00b014a151c8258c2b026a31f41c080a50c622b7c0b8806b16bd04d600b80a51ca2049e56f81951e1d03de1f2801c81d320043b687f70eae445c63b93a4814b029400e40bf81c22f3a052c0e9017e029407b81c118f903de0748127038203dc05280cb18f5049e07b8597043e03a40938121014a181c86c81c117e103a605f8a3b00d626e40748f35144502fe07b8509017e04d40e08a23024e253c96689d0826b03dc28480bf024e0294077894f259a2e3a05fc0a5017e31ba093c06b014a2c6c0e089b881ef049c6e080a501ed049e05280f713f103a609081251445029605280b380d602ca052d43f01d250ec0528a3b17a2)) (q (ReplayFast.packedGroup 6 0xe4004838122a21a8c4ad88ad201e1fdc400854b0aae155400981cf0eae1db42a0911705562ad44498b57007e118c13c8094809b00245ea402580122dbc0128b57009a004c14a81090dfe00e2026c1d10fee1ecc004855b20de0574586402580122dbc04782fb169604ac0098025007101266e49219002500de0048d0f01de2d2c51380751839009683d87f70f661e8432640158a96003e2f98012801b152405f4009801e003405c804b001100360358025034a0054317800d25e62d0a006c1d10fee00dc00681f1026e1f44024862f009a1d5c00a92f3160a087408b85cc809b00540078b150ad2012c4fa404983a21fdc00681f1006e1d0c00a862f00922c548818bea8093005400681f103a21fdc31781a50e8601245a19103182d012600680250092005400681f10c5e07443fb8743030e10cc0e887f70e8604dc881817e809307443fb81f10c5e1d0c00a800f030e4bcc0e888010eda2c14456895b222e06ec0094025801a07c400a862f03a21fdc3a18b372206302a006c03703a21fdc3d081a5002a1a7400e804900264d24077800d004a18bc66c88ad1815003601b81d10fee1e8400e804900264d2407781a500d6003c00a804d06f21d5c3a1800d0c5e2cdc66c80ab181501260078015009a0de403694d0806f11cc0074015801e05040e887f7026e005402881f11dde047c96483df034a223416c801d07ca1d0c88183030d3a0e2401b812b017e0124012403783e20dc417f8297051a1114660803680a301e400a8303001e0b64068869d29a204ac2178510806f0694009830303a21fdc3d98743030e060c183865308b618aa00fc1d110021db497e9116802b01e4035814103a21ffc3e5800f03f6024c16c923b011a00dc222829505f6014400a801f01460eec3f1801d09821284443859b16a2154c5a24015888a14fc220801524c214cc90c91b32102197c02e40378282003c16c809324760234114809d0d36046c007814105b201ac03c80932476023404e808f195204ac02881fb014a098c04f805506fa100434d803714120b440a286cf0689027e0e887f700261e843ab818326de027a052c443028201ac03c80932476003c16c809d011e0a740958299014601440f881cb1412060c168814500aa1b3c9e9409d80f201ac0498013028208a400782d903a21fd43d4900b0fee1ecc00e809d13862c445ac8987220e014204ec013014a027458784ef160d029659084ef02d1027696d854b0e0a2b12049c127001d01e6059814080ab07443fa900b026e424473e8078801f050c0358055001207443fb87a10e860274318800f012626542be8a5281270154004809d0c6207443fb81a5001e1d0c04989a9284229a2049c05500120274318800f012629540e489908127015400481d10fee1d0c31882ed220615a4074899680ab069402a86310a9e0154381810303a203f4088848c80ab024c318810300aa2a9c044cb870f1e0c141cf81fc80ab16ec08180550c62024c0e681d110021db4550816b011202da049c0550c62024c06f81cd1505024e03580550c62040c09b80a500a2295445680930025029608181d101fa1d0c176910301d24bcc0774055820607443fa900b01fa1d0c08384b7017a015431881210cea02941769103221603a411487051e8e2a8c2a586bb0c82191c11d851904a60564a174121820e040c05e8631096e100407e87a1003a16ec0f38ad52692004a02ac1030c62015454441078206074407e8107014a18c4381854f02231d0c2dd82ed220603a42b541078116057a081c5bb004103f62dd87f701b3074401040a58c5e18c405294cf14b10296318814103a21fd48058545096e041c1bb8a5314aa29a419592da813b0274035837b025601ac3178009009a07c40e887f70e8618c44a983b2813b0024035863103a21fdc3d087430d3a00e4012857d134101e621d8012801f03bc0d28a5b10aa2b54007816680df0f8400e4047808e0274037804701fa01e2023cd3b008e0292067d11528e1027603c8c35013a004c38b8d0c808f011c61a40bd8d2a467c0fb404780d62db417680470026491468640ad8d2652dc0d78134813b06b4023c047099a01ac5b68111013a07bc30480cf24c230d415f815b015902760888c8b00960542023c0471a8e04bc1bc809c808f348461a867f0222322c0358b6d07020bb402386bf101a1d5c06c8368808f01ac5b682ed0222322c1c0854102ee145c2a58561017a1d0c3ab8309060e4e941b48103008e075c0ad81630a6e1c2438f81f904e611140f740bd8ac2157c0888c8b070219fc0358b6d12fa1da440683b10d7a03b415580bd216a04848b981251a1904862b0806b16da0bb40888c8b070219fc0bb851702c61f7426485730612098c3a085f10da504462a080f081fb29240908d0d022214f461a910b24821d043a48d2121c61c5446f81c102b6322c8e991e701fa09fc5734111802630d46868219149101be0378c8a815b322c056817121ce0a0c57340f186e602fa06dc1a9025d02b6056890081b330d43a1910b2206150408f815b04562b9c3ab82ed04fa4e94067cd47013b07b40f7407980d62db2030c175013a01e40c7801d0d1203c44bd80610a1201e404e818f003a05e4078409d82ea15e42bd94c9013a12eca6f4061a3724a1c030409d831e191a03cc07901c20fc203cc079018a) (ReplayFast.packedGroup 6 0x264020806b006e0bb4017800f020a049c08c8c43005605d4022402f801e0414020800d002a5034023805d00ce03dc03582ef00ea00dc62182e1007d0056020800d281a011c035803705da005402e80f726810056017801504520242017c04100d600dc176800f020a503402380ff070203dc093810325e1005633e806b006e003c0828051008250340238631002a004c35f880d10261d0c3ab80350eda0134885917702060ec40f991628027056c2a58089002602dc2a8815d013d005633e804100d600dc176800f020a01441b491730eb21d7408f8745102622340b8910506521afc00a80d8801f0144020800d281a011c3188093010a023407b809d236a02442d4867d00ae00bc068807124ce00ec260800f01fa152c0ad806b006e012434d92f10c4e046c33380f102aa02d4396404982220124067877e81a30bb407240578cfa13142a88dc924ce1ed43cf836300ad027621a8ed901b50146020800d281a011c3188f630126021420089df086a036c262804701ee18c473880910b5219f476b926702ba0bb401b94cf013901060208f63281a011c318805080835034023863100a20414093804101a2072406f402b82d203a4170802a82eb3bfc00740d981b200ac0e48168809b440c026830c82e300240c0415f82be04dc0a38e2a82bf057c7174109817204a405140a79bbe3ce409b8f30809b0104094804c805b00340b785470a8a03340bb8055017202ac052806d070201ac01682ed281a011c08482d922aa024433e85a9014d05be317940d008d0396035803681c703940718f1482d73c840b58f1b26fe3c7409b81471baa454c78f416b826a04c478f8ef51e39059e07b835882c7054c7a8415f828a3f8a0a8d2690a21004e01780db002500761fe801c828f108400e4145884600720a1c42900390506216801c826f109400e4135884e0072098c41d003904be215801c82570ffc00e40138a6e004a07ec5390025036e2228012819b150400940bb8a7a004a05bc54703d501fe1e7807e815b16b40d3409b841a343a01bc09b020a00dc318943f008d026e01681c1013500b601680ad013600b4a0680470c6200dc02580b3839a00e2056c10506e600dc3188633008e0d1c0594089817a152c07e85530be605a2006c0bb0c4602dc05d80ad001a022205bc00d015f0654084400d8176003430f8127008e02bc31780b8815f00340bb80db0026049c05d861f008e01ac31780550e2e02ca01ec189015d003605b800d170e1a5403587210d861b04066837b0372127405f852903fa04d2006c0b7170e06cc91d803d0176022c732808b296e023c00640bb816e48ec3b940ad8c4602b205bc3bf015b065405b80ad03da0422056c0b7011602ec0568512817704ac13380ba825702dc098843500260654023808b094202ec34986c10a9618c4046825b012502ee0458512816f022c08282d90c8e02dc05d81271c92061205dc08b267a077427683a104121b1a05bc195008e022c19d80b70c5e029205bc33b020a0654023808b0c5e02ac0e480db024102a60548038811704bc7b180610196011c097810504b202ec04885a9009601ac89b812b0116004c05980af0156028c05b84c700aa0bac9aa815d06fe49aa097d23b0366467c0f4806101960422095c0610255041616e864706e2041428a40358e861d5c01a412b819618bc023400980125292023c009008d036e00480da8133002404c412180120aca05ac0090169046e004839c822300241f3409180120242084c00903dd041e00481a881a7002406941038012373a07fc009278903f6004939c81d300245e440d980123472068c00917f102f60048c848173002466b40b780122ed2059c009168102be0048cdc8157002462e40a5801233aa051c009143d027e0048a42813b00244d3409b80122c8a04ac009177d024e0048ad2811b0024571408580122bb203cc00917b101d60048c9280db002467b406780122f9a02ec0091a2501560048c1480a30024549404d8012307a024c00914fd01160048a00808300244f7403f8012293a01dc00915b100de0048a66805b00244e0402b801228ca012c00913b100860048a2a803f180c00e4017a712004a004cab5004a005c979802100a2007c00b800900560de42a28c1d203e036416587f680570144004806b034a026c5de803703a1009600b81a500120102010c051002e4bcc026801a803f2ad401081d1004a00240158c67034a343c00b801f02f900ae0598020804b009400b8009015d009600b812503a21fdc3a18f27002d007e3fb8743028d005e0358009003e00fc33a8017137a0c7c0128a63105a39148e6801320f618cc3fb8b3d0f4249cca24804509b50096004801700d6009458f8473004100960358009002e007c4de81a5075a00ec57e8025167a00740e887f70f42007c0358009002e021418f40178dd6005c9fe802d24c616b40e887f70f42007c03580cb287a0fb491280390056064c1ef8049036e07244da403f834a002403385ad041601ac5a888a30c3e50f491281ff07be1b645ac801704d64fe200fc03f0a8a002c0d28009007e032c033854500d6298c0788b1f161a005c065806b0012007c25b8448807f00fc028c06b01fe0d4c00b403f80d6002401f8ab5161900fe34e81a5001200fca068066807f01ac004803f156a2c7a01fc67500d6))) (q (q (ReplayFast.packedGroup 6 0x2ac321806700da0074010801f03ea3e1c2f18f92806f176c016864080130c8c2ed86b70012004c3208643005a00847d786b901120062018c0f7012100b624b895f07b2104a000c0870001009e28c8000804b027c0004023849e0002010c237000100761218000802f013c00b81470282376a00bcde3028a3cca00ac015026a04c47f540159fce051c7f240118022005409a81431c75005671b812f1fdd00467f38e3302823fa2001c001008201ac31786310026000c538805f14fa004453c8543096e011423b803114ea002400f928d0266025c30a4011800218c40208003039a01b2001c001008216ec00180af1ec6049c02c81c30131000e31785bb0002010400181c11b7e07340258bb0800700040208f63024e07344e94001807a00440ca800100d6004c058809d28be053c0a6802d01aa0b643ba4001800600042864005839a0122001c09d0161000600e8003008a022c0008415082e391c0128e2280030004002806b00ed00060358005002a103c00b80010042054c2f080131ea900860a98f4e802f45640359003046608e4040829b1b190056035800502660114009816a800701ac0458005002a04cc022816b1dba17e48ac8003049a094c1208efb1e22044c00040158602025c1c2803f02460242002c013000a008c01085a1008a00749bf806b0bf2062c791807f021a005c00a805a80470074002806b0026018432f804b0ba617e49a3831d04c100160398023008a007420a91590116454c09c8005214a3f240a38fcd006e009c1f84073808a007420a91590a8a022c03580230272031407c819706f2029405c8fb9017609c2011c08b011201cc02280bf0b42377407d807b004640745a680b5015a028c7a68fd309d602f205fc009251900860228151004102f67e781391c4d010e0218d1500f102ee05d80c0805f00bc06f80390b7a006a05dc03703fd028e05180f7015100fe01f81148013241c00440b9807e0b3a05bc03f03c502d601f83c6816341fc00440af807e36e2055c7ef001100a60148008815300fc4a140a7807e20f2052c03f1ecd028e01f889e814300fc178409f8d52002204ec68d0011026601f89c6812b00fc4ff4093807e05a2048c03f01dd023e01f8b14811b00fc4d74089807e0e8a042c03f163d01e601f8b2480eb00fc6444071807e2e52036c03f14d901a601f8af080cf00fc5c940618d5a002202ec03f14a9016601f8b9080af00fc6464055807e3242029c03f1601014601f8bf68057171c015404f800a014478a80571e72013c11e82491e123bf40ea8054809f014c027805782960022029c009000a014c3558f3880a7015c00480591e6200141ab8ddf025e014c79540598bfe0fec0538057800a08f478482491dfa07540288f1504aa3ce402ad1590006038c14091691e750146004800504a20144284824f1bbe3ce40ca80a7025e40c479583cd00b1014e8df80d7029e0d72028c005049e0944053850d09fe0d72027c35d09fe029a026c047144d010e01f8aef270d00c62ca85a4804f397c029851f01822aa4932401d8012142430d8150802317ac004400580d600447158159255a3c7c002806909fe009c06b90b308210046004803f00d600c40b18f1f009e20148ac8e6f018a030c75c8fc300220184a309347026604342a28f8101e60de41d382711f9605847dd40118a1a00242849339001201ac01881631e3e013c7378fc322b23ae440280dd018e518408784d1020242cc2848f5100ca0904126801101d600047c78fd11fb207543de82a700860f0c00e817302d900c6004806b009a3c7c028868d0a1200bc8ac81c3039a3ae43568241049a094c018800080a30024966945e809b042ca3040498012038469e8049003e05ec6a04049807e00240708d3d003603dc03592cd0c460c541d18fe909ca00bc7924047807e070407740458a120022020c357001100fea1d8008807b4b34004403b81ee4bc201bc621001100d608b847e80633e3c8788fc2805f028401c402182be4dfc010402d806211b413040219c4e057c0108fdc805717146fb4025a6fe3bd47e381431f9500860a08fd8802b04dc46340138c460022007c06f207d002600480af001200540108177001e09cc004800d002600aca1e80470c5e02e4036838100d600dc0848569004a15cc3b481f3038a437488b402b802600840078009001a07c410380470c5e02e403680e5004b05dc08282ed060e04849c987410176098c05f94870be2023c01e809080270414004801301550086004800f0dd6011c31780a300170334005400f820a0024007801580aa004e31786eb008d003e004800d001e01b402e862f0026011c01b861f019246348ed8107007e0f7c0f8802d27aa16f4131828f023e3df4718400f801e002405c80ff0c5e004c02380370c3e032c05891db003602440f893c90651003e004800f00d600dc0b780ab014a0e04025821b0145003e38b8037001e004e3178047041e50f2007c1cd01550026a068047001a0104028800f020a0054069802f00d600dc009800900f20254093812d0049002601080f70b7a084c05e80b70011008600d80ef027602dc010401380d600dc017800f020a01440208013003603bc05b81c90041004e00a8099008201ac01b802f001e041400680d300a200ac05e80b7001202a400985ec8057503402380f7002a) (ReplayFast.packedGroup 4 0x384c3a6872306621c1c0df81a28013001402f8074800b000400a82eb000a003c0b385a905d600340048631003e2b54005804b01ea006a007c01500020074048800d001e33e402281cd0035007600280150002004609282eb007500260078090800b00540ca8001000a0244007809a800b000400a800d032a00740048d2300ae011400240098002020c0ca8009001a00f4008401d8d0a0bac261813f02562b040a44015801a00f40ca800317c200045de80090106004640680a92441003e004880e8003004c00780b3004e065401a83f10156011401e800d008602247f4802500be00047d48011003a3f942f083b316d5004600884150029003e007805d032a18c4042400f8122003c01c8195010a008400680790062070c046800b0aa241c2007c03d00d202440458079008a3d8c049808f001e1e7c3a6872b00a500862508ee2803f011c5164007a0d21d0c3b487410e9a402c9e680071ba23f841c2813d09260ad401983b0803b01ac24b81648013004c004401980de4d02004c06b007a00240ca801900062bf200cc009007a007431a86370bb61adc01486410c8600b416282d30046008403e8faf0d7200641d888ed01421da40cc8743003e177c2ee8f06803f018c073811d2156056418681571c123d1200ec009006e00f40358069032a)) (q (ReplayFast.packedGroup 3 0x140fa801300160064561400b801200441c280f7001e002c0258213005d004e00081f5001200440078127000a00044338a91024a07340df8006802300040028d4500222f92007c015001e0fc40008133002e011c09480f7002600ac7964017802a003c002805f140900560078001009a005450d801905d600f44ea401583820022003cf17000d003e02f800f000a02da007c05f002612dc0028045076a0be4011840f0266005a004c00901220014000800f00be025401e812900e20bac00a400f82ee017c0074015812200c4978400f812200140008051001a00f4176805500e2029c340812526ae45cc0f085730e82) (q (ReplayFast.packedGroup 1 0x400480050022000c4bc8bdd024a07340da80068007000c008800100120014005934b25f209a489881a109260aac076806508f60472005c00105d6) (ReplayFast.packedGroup 0 0x1ac0ca805f0002001468580ab0c622b42000c00d007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29325 : (runProg 6 (evenMask 217) (s29325,get4 s29325 0) p29325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h93 h100 h106 h108 h117 h119 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z897,Z4989,Z897,Z897⟩,⟨Z1779,(R (R Z5524 u93 93) u100 100),Z1779,Z1779⟩,⟨Z2668,(R Z6769 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4274 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5221,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5632,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R Z6916 u119 119),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R Z4486 u100 100),Z387,Z387⟩,⟨(R Z1282 u93 93),(R Z5327 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2225 108),(R Z5767 u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3427,(R Z7097 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z684,Z4687,Z684,Z684⟩,⟨Z1557,(R Z5425 u93 93),Z1557,Z1557⟩,⟨Z2440,(R Z6362 u28 28),Z2440,Z2440⟩,⟨Z3653,(R Z7357 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4067 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),Z5011,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1824,(R (R Z5550 u93 93) u106 106),Z1824,Z1824⟩,⟨(R u84 Z2707 84),Z6836,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z291,Z4311,Z291,Z291⟩,⟨(R Z1128 u118 118),Z5240,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2030,(R Z5662 u100 100),Z2030,Z2030⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6968,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4535,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1340,Z5347,Z1340,Z1340⟩,⟨(R (R Z2318 u46 46) u61 61),Z5805,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3498,(R Z7135 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4930,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1600 u93 93),(R Z5446 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u108 Z2485 108),(R (R Z6566 u28 28) u119 119),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3708,(R Z7592 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4115,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1006 84),Z5037,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1902,(R (R Z5588 u100 100) u106 106),Z1902,Z1902⟩,⟨(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),Z6860,(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4379 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5262,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z5688 u100 100),Z2083,Z2083⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7003,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z512,(R Z4587 u106 106),Z512,Z512⟩,⟨Z1388,Z5371,Z1388,Z1388⟩,⟨(R u126 Z2384 126),Z5846,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3563,(R Z7217 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z4950,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1659,(R Z5472 u106 106),Z1659,Z1659⟩,⟨(R u54 Z2566 54),Z6719,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3756,(R Z7690 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,Z4227,Z88,Z88⟩,⟨(R u84 Z1022 84),Z5201,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u54 Z1940 54),(R Z5608 u106 106),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4431 u106 106),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u84 Z1225 84),Z5291,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5726,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3353,Z7046,Z3353,Z3353⟩⟩,⟨⟨Z620,Z4643,Z620,Z620⟩,⟨(R Z1443 u76 76),Z5396,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2420,(R Z6062 u28 28),Z2420,Z2420⟩,⟨Z3609,Z7273,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z840 65),(R Z4968 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,Z5498,Z1723,Z1723⟩,⟨Z2623,Z6745,Z2623,Z2623⟩,⟨Z3823,(R Z7754 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R Z4993 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1791,(R (R Z5531 u93 93) u100 100),Z1791,Z1791⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6796 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4283,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z5225 u93 93) u106 106),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5638,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),(R Z6922 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4492 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5332 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2274 108),(R Z5773 u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3445,Z7102,Z3445,Z3445⟩⟩,⟨⟨Z695,Z4703,Z695,Z695⟩,⟨Z1568,Z5432,Z1568,Z1568⟩,⟨Z2446,Z6422,Z2446,Z2446⟩,⟨Z3663,(R Z7502 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R Z5016 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,(R Z5560 u93 93),Z1831,Z1831⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R Z6842 u28 28),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z295,(R Z4322 u100 100),Z295,Z295⟩,⟨(R u7 Z1137 7),(R Z5247 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R (R Z5667 u100 100) u106 106),Z2052,Z2052⟩,⟨(R u108 Z3107 108),Z6973,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z459,(R Z4558 u106 106),Z459,Z459⟩,⟨Z1360,(R (R Z5353 u100 100) u106 106),Z1360,Z1360⟩,⟨Z2323,Z5818,Z2323,Z2323⟩,⟨Z3505,Z7146,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),Z4936,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1604,(R Z5453 u100 100),Z1604,Z1604⟩,⟨(R u57 Z2509 57),Z6618,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,Z7597,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4195,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),Z5045,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u117 Z1909 117),(R Z5592 u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z6866,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4391 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),(R Z5268 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2099 57),(R Z5696 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,Z7019,Z3318,Z3318⟩⟩,⟨⟨(R Z540 u76 76),Z4595,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,(R Z5375 u106 106),Z1392,Z1392⟩,⟨(R Z2396 u106 106),Z5868,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3569,Z7241,Z3569,Z3569⟩⟩,⟨⟨(R u16 Z774 16),(R Z4954 u100 100),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u1 Z1674 1),Z5479,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z6731,Z2576,Z2576⟩,⟨Z3760,(R Z7734 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4235,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u53 53),Z5207,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1954,(R Z5612 u106 106),Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4447,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,Z5302,Z1235,Z1235⟩,⟨Z2206,Z5733,Z2206,Z2206⟩,⟨Z3373,Z7051,Z3373,Z3373⟩⟩,⟨⟨Z629,Z4649,Z629,Z629⟩,⟨(R (R Z1470 u30 30) u61 61),Z5402,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2427,Z6126,Z2427,Z2427⟩,⟨Z3615,Z7290,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R Z4972 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R (R Z5509 u93 93) u100 100),Z1735,Z1735⟩,⟨Z2643,Z6750,Z2643,Z2643⟩,⟨Z3833,Z7774,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3885,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R Z4997 u100 100),Z909,Z909⟩,⟨(R Z1813 u100 100),(R Z5535 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 Z2693 120),Z6813,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z267,Z4288,Z267,Z267⟩,⟨Z1110,(R Z5230 u93 93),Z1110,Z1110⟩,⟨(R u7 Z1996 7),Z5646,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z6926,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4510 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5339 u93 93),Z1322,Z1322⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R Z5781 u106 106),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,⟨Z3452,(R Z7118 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z701 u80 80),Z4921,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1579,Z5436,Z1579,Z1579⟩,⟨Z2451,Z6502,Z2451,Z2451⟩,⟨Z3670,Z7531,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4087,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),Z5022,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1843 u44 44),(R Z5570 u93 93),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6847 u28 28) u119 119),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4343,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5252 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,(R Z5674 u100 100),Z2058,Z2058⟩,⟨(R u126 Z3206 126),(R Z6982 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4563 u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1364 u28 28),(R Z5358 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,Z5827,Z2339,Z2339⟩,⟨Z3524,Z7153,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),(R Z4940 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5457,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6646,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,(R Z7626 u119 119),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4205 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1014 84),Z5193,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1924,(R Z5598 u106 106),Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z6876,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4403 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1213 84),(R Z5272 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2125 121),(R Z5707 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3324,(R Z7026 u119 119),Z3324,Z3324⟩⟩,⟨⟨Z545,Z4614,Z545,Z545⟩,⟨Z1424,(R Z5381 u106 106),Z1424,Z1424⟩,⟨Z2404,Z5986,Z2404,Z2404⟩,⟨Z3575,(R Z7252 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u16 Z782 16),Z4958,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u65 Z1694 65),Z5486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6736,Z2602,Z2602⟩,⟨Z3776,(R Z7743 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4259 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u93 93),Z5211,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1963,Z5618,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6898,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4463,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1250 57),Z5314,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2212 u44 44),Z5741,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3380,Z7059,Z3380,Z3380⟩⟩,⟨⟨(R Z649 u93 93),Z4655,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1541 126),Z5410,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2431,Z6182,Z2431,Z2431⟩,⟨Z3633,Z7336,Z3633,Z3633⟩⟩,⟨⟨Z864,(R Z4978 u93 93),Z864,Z864⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5513 u93 93),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2659,(R Z6754 u28 28),Z2659,Z2659⟩,⟨Z3841,Z7794,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4055,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),Z5005,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1817,(R (R Z5543 u93 93) u106 106),Z1817,Z1817⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6818,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z271,Z4295,Z271,Z271⟩,⟨(R Z1124 u118 118),Z5236,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2012 71),(R Z5656 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),(R Z6949 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4523,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,Z5343,Z1336,Z1336⟩,⟨Z2308,Z5791,Z2308,Z2308⟩,⟨Z3472,(R Z7128 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z705,(R Z4925 u100 100),Z705,Z705⟩,⟨Z1588,Z5442,Z1588,Z1588⟩,⟨(R u16 Z2463 16),(R Z6538 u28 28),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3691,(R Z7588 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,Z4099,Z35,Z35⟩,⟨(R u84 Z1002 84),Z5031,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1894 u53 53),(R Z5579 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6853,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4363,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5258 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,(R Z5681 u100 100),Z2071,Z2071⟩,⟨Z3231,(R Z6996 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4571 u106 106),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1373,Z5365,Z1373,Z1373⟩,⟨(R Z2346 u125 125),Z5838,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3546,Z7165,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z751 71),Z4944,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5465 u106 106),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6713,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3741,(R Z7645 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4215 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1018 84),Z5197,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1931,Z5602,Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z6884,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4422 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5283,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5716 u106 106),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3337,Z7040,Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z4623,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R u84 Z1431 84),Z5389,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2412,Z6018,Z2412,Z2412⟩,⟨Z3593,Z7265,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),Z4964,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u118 118),Z6740,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3800,(R Z7749 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4267 u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u54 Z1080 54),Z5215,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1974 u118 118),Z5625,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3021 57),Z6905,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4477 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z5319,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2220 108),(R Z5760 u106 106),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3386,Z7084,Z3386,Z3386⟩⟩,⟨⟨(R u16 Z653 16),Z4673,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u126 Z1546 126),(R Z5420 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2435,Z6206,Z2435,Z2435⟩,⟨Z3645,Z7341,Z3645,Z3645⟩⟩,⟨⟨(R Z887 u20 20),Z4983,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5519 u93 93),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2663,Z6759,Z2663,Z2663⟩,⟨Z3860,Z7825,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),Z4990,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1787,(R (R Z5525 u93 93) u100 100),Z1787,Z1787⟩,⟨Z2669,Z6773,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4275 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1089 54),(R Z5222 u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1984 7),Z5633,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z6918,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4489 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R (R Z5328 u93 93) u100 100),Z1288,Z1288⟩,⟨Z2226,(R Z5768 u106 106),Z2226,Z2226⟩,⟨Z3428,Z7098,Z3428,Z3428⟩⟩,⟨⟨Z685,Z4688,Z685,Z685⟩,⟨Z1559,(R Z5426 u93 93),Z1559,Z1559⟩,⟨Z2441,Z6394,Z2441,Z2441⟩,⟨Z3656,Z7364,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4071,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R Z5013 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1825,(R Z5552 u93 93),Z1825,Z1825⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6839 u28 28),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z292,Z4312,Z292,Z292⟩,⟨Z1129,Z5242,Z1129,Z1129⟩,⟨Z2035,(R (R Z5664 u100 100) u106 106),Z2035,Z2035⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6969,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4547,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1341,Z5350,Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),Z5806,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3500,Z7138,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),Z4931,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1601 u93 93),(R Z5447 u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u108 Z2491 108),Z6570,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3710,(R Z7594 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),Z5040,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1903 117),(R Z5589 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),Z6861,(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4383 u93 93) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z5263,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z5691 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7006,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z519,Z4590,Z519,Z519⟩,⟨Z1389,Z5372,Z1389,Z1389⟩,⟨(R u126 Z2388 126),Z5855,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3564,Z7220,Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z4951,(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R u1 Z1663 1),Z5473,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u54 Z2567 54),Z6720,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3757,(R Z7692 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4228,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5202,Z1023,Z1023⟩,⟨(R Z1946 u46 46),(R Z5609 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4435,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5296,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2189,Z5730,Z2189,Z2189⟩,⟨Z3357,Z7047,Z3357,Z3357⟩⟩,⟨⟨Z621,Z4646,Z621,Z621⟩,⟨Z1459,Z5397,Z1459,Z1459⟩,⟨Z2423,Z6078,Z2423,Z2423⟩,⟨Z3610,Z7275,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4969 u93 93) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z5501,Z1724,Z1724⟩,⟨Z2632,Z6746,Z2632,Z2632⟩,⟨Z3824,(R Z7761 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z905 84),(R Z4994 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1803,(R (R Z5532 u93 93) u106 106),Z1803,Z1803⟩,⟨(R Z2690 u20 20),(R Z6808 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4285,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R Z5226 u93 93),Z1104,Z1104⟩,⟨(R u7 Z1992 7),Z5641,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6923,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4494 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5333 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R Z5774 u106 106),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨Z3446,(R Z7106 u119 119),Z3446,Z3446⟩⟩,⟨⟨Z696,Z4704,Z696,Z696⟩,⟨Z1571,(R Z5433 u106 106),Z1571,Z1571⟩,⟨Z2448,Z6442,Z2448,Z2448⟩,⟨Z3665,(R Z7512 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4081 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R Z5019 u106 106),Z958,Z958⟩,⟨Z1834,(R Z5564 u93 93),Z1834,Z1834⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R Z6843 u28 28),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z296,Z4327,Z296,Z296⟩,⟨(R u7 Z1139 7),(R (R Z5248 u100 100) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),(R (R Z5670 u100 100) u106 106),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u108 Z3117 108),Z6976,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z472,(R Z4559 u106 106),Z472,Z472⟩,⟨Z1361,(R Z5355 u100 100),Z1361,Z1361⟩,⟨Z2332,Z5822,Z2332,Z2332⟩,⟨Z3506,Z7147,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),Z4937,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u93 93),(R Z5454 u106 106),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2535 121),Z6622,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3718,Z7598,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4199 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1011 84),Z5046,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u117 Z1911 117),(R Z5593 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2940 57),Z6867,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4393 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5269 u106 106),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2100 57),(R Z5697 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3319,Z7020,Z3319,Z3319⟩⟩,⟨⟨(R Z541 u76 76),Z4598,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1393,(R Z5376 u106 106),Z1393,Z1393⟩,⟨Z2401,Z5958,Z2401,Z2401⟩,⟨Z3570,(R Z7248 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z4955,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨(R u1 Z1675 1),Z5480,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u54 Z2579 54),Z6732,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3762,(R Z7736 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4247,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5208 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,(R Z5615 u106 106),Z1955,Z1955⟩,⟨(R (R u121 Z2964 121) u125 125),Z6894,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4450,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),Z5305,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z5736,Z2207,Z2207⟩,⟨Z3375,(R Z7052 u119 119),Z3375,Z3375⟩⟩,⟨⟨Z632,Z4651,Z632,Z632⟩,⟨(R (R Z1471 u30 30) u61 61),Z5403,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2428,(R Z6130 u28 28),Z2428,Z2428⟩,⟨Z3616,Z7320,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z854 65),(R Z4973 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1736,(R Z5510 u93 93),Z1736,Z1736⟩,⟨Z2647,Z6751,Z2647,Z2647⟩,⟨Z3835,Z7777,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R Z5000 u100 100),Z915,Z915⟩,⟨(R Z1814 u100 100),(R Z5537 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2694,Z6815,Z2694,Z2694⟩⟩,⟨⟨Z268,Z4289,Z268,Z268⟩,⟨Z1114,(R Z5233 u93 93),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5652,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3056 121),Z6929,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4515 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,(R Z5340 u100 100),Z1325,Z1325⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5788 u106 106),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3454,Z7120,Z3454,Z3454⟩⟩,⟨⟨(R Z702 u80 80),Z4922,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1584,Z5437,Z1584,Z1584⟩,⟨Z2452,Z6506,Z2452,Z2452⟩,⟨Z3674,Z7550,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4091,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z5027,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1844 u44 44),(R Z5571 u93 93),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6848,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4347,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z5253 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2059 120),(R Z5678 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 Z3209 126),(R Z6993 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4564 u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R Z1365 u28 28),(R Z5361 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2342 u125 125),Z5830,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3525,Z7156,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z746 71),Z4941,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1633,Z5458,Z1633,Z1633⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6650 u119 119),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3735,Z7630,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4206 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1015 84),(R Z5194 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1925,Z5599,Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z6881,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4414 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5275 u106 106),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2126 121),(R Z5710 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,(R Z7035 u119 119),Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z4618,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R u84 Z1425 84),Z5382,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2407,(R Z5990 u28 28),Z2407,Z2407⟩,⟨Z3579,(R Z7254 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z811,Z4959,Z811,Z811⟩,⟨(R u65 Z1695 65),Z5487,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u118 118),Z6737,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3789,(R Z7745 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z141,Z4262,Z141,Z141⟩,⟨Z1076,(R Z5212 u106 106),Z1076,Z1076⟩,⟨Z1965,Z5619,Z1965,Z1965⟩,⟨Z3018,Z6899,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),Z4467,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1253 57),(R Z5315 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2213 u44 44),Z5742,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3382,Z7060,Z3382,Z3382⟩⟩,⟨⟨(R Z650 u93 93),Z4667,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1542 126),Z5411,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2432,Z6190,Z2432,Z2432⟩,⟨Z3635,Z7337,Z3635,Z3635⟩⟩,⟨⟨Z873,(R Z4979 u100 100),Z873,Z873⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5514 u93 93),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2660 u119 119),Z6756,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3854,Z7798,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),Z5006,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,(R (R Z5544 u93 93) u106 106),Z1819,Z1819⟩,⟨(R u84 Z2701 84),(R Z6819 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z287,Z4306,Z287,Z287⟩,⟨(R Z1125 u118 118),(R Z5237 u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2016 71),(R Z5657 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3060 121),(R Z6961 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4525,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,Z5344,Z1337,Z1337⟩,⟨Z2310,Z5795,Z2310,Z2310⟩,⟨Z3475,(R Z7129 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4926,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1589,(R Z5443 u100 100),Z1589,Z1589⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6542 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3692,(R Z7589 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1003 84),Z5034,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1895 u53 53),(R Z5580 u93 93),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2850 u56 56),Z6854,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4367,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z5259,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2072 120),(R Z5685 u100 100),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6999 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4582 u106 106),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1375,Z5366,Z1375,Z1375⟩,⟨(R Z2347 u125 125),Z5841,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3547,(R Z7166 u119 119),Z3547,Z3547⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),Z4945,(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5466 u106 106),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2560,Z6714,Z2560,Z2560⟩,⟨Z3750,(R Z7647 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4218,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1019 84),(R Z5198 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u54 Z1934 54),Z5603,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2952 121),Z6885,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4427,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,Z5285,Z1222,Z1222⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5718,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3339,Z7042,Z3339,Z3339⟩⟩,⟨⟨Z599,Z4624,Z599,Z599⟩,⟨Z1433,Z5390,Z1433,Z1433⟩,⟨Z2413,Z6022,Z2413,Z2413⟩,⟨Z3595,Z7267,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z825 1),Z4965,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5493,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6741,Z2613,Z2613⟩,⟨Z3818,(R Z7751 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4269,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1082,Z5216,Z1082,Z1082⟩,⟨(R Z1975 u118 118),Z5626,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3022 57),Z6908,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4478 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),Z5320,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2221 108),(R Z5761 u106 106),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3388,(R Z7085 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u16 Z654 16),Z4675,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1547 u93 93),(R (R Z5421 u93 93) u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2437,Z6222,Z2437,Z2437⟩,⟨Z3647,(R Z7342 u119 119),Z3647,Z3647⟩⟩,⟨⟨(R u84 Z891 84),Z4984,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,(R Z5520 u93 93),Z1765,Z1765⟩,⟨(R Z2664 u119 119),Z6761,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3861,Z7830,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),(R Z4991 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1788,(R (R Z5526 u93 93) u100 100),Z1788,Z1788⟩,⟨Z2674,Z6794,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4279,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1092 54),(R (R Z5223 u93 93) u100 100),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1986 7),Z5636,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z6919,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4490 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1296,(R Z5329 u93 93),Z1296,Z1296⟩,⟨Z2233,(R Z5769 u106 106),Z2233,Z2233⟩,⟨Z3430,Z7099,Z3430,Z3430⟩⟩,⟨⟨Z686,Z4691,Z686,Z686⟩,⟨Z1560,(R Z5429 u93 93),Z1560,Z1560⟩,⟨Z2443,(R Z6398 u119 119),Z2443,Z2443⟩,⟨Z3658,(R Z7491 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4074 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z948 84),(R Z5014 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1828,(R Z5558 u93 93),Z1828,Z1828⟩,⟨(R u117 Z2764 117),(R Z6840 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z293,(R Z4315 u93 93),Z293,Z293⟩,⟨(R u7 Z1132 7),Z5245,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,(R (R Z5665 u100 100) u106 106),Z2041,Z2041⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6970 u119 119),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z456 12),Z4551,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1355,Z5351,Z1355,Z1355⟩,⟨(R (R Z2320 u46 46) u61 61),Z5809,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,Z7143,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),Z4932,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1602 u93 93),(R Z5448 u100 100),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6574,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3713,(R Z7595 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4119,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),Z5041,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u117 Z1905 117),(R Z5590 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R (R Z2927 u118 118) u119 119) 120),(R Z6862 u119 119),(R u120 (R (R Z2927 u118 118) u119 119) 120),(R u120 (R (R Z2927 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4387 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5266,Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5692 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7013,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z535,Z4591,Z535,Z535⟩,⟨Z1390,(R Z5373 u106 106),Z1390,Z1390⟩,⟨(R u126 Z2390 126),Z5856,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3566,Z7225,Z3566,Z3566⟩⟩,⟨⟨(R u16 Z772 16),(R Z4952 u93 93),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R u1 Z1666 1),Z5474,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2572 54),(R Z6721 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3758,(R Z7695 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4230,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z5203,Z1044,Z1044⟩,⟨Z1951,(R Z5610 u106 106),Z1951,Z1951⟩,⟨(R u121 Z2961 121),(R Z6891 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4439,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5297,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2200,Z5731,Z2200,Z2200⟩,⟨Z3359,Z7048,Z3359,Z3359⟩⟩,⟨⟨Z623,Z4647,Z623,Z623⟩,⟨Z1461,Z5398,Z1461,Z1461⟩,⟨Z2425,Z6102,Z2425,Z2425⟩,⟨Z3613,Z7276,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R Z4970 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z5502,Z1726,Z1726⟩,⟨Z2637,(R Z6747 u119 119),Z2637,Z2637⟩,⟨Z3825,Z7769,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z906 84),(R Z4995 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1805,(R Z5533 u93 93),Z1805,Z1805⟩,⟨(R (R Z2691 u20 20) u56 56),Z6810,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4286,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R Z5227 u93 93),Z1107,Z1107⟩,⟨(R u7 Z1993 7),Z5642,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),Z6924,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4495 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5334 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R Z5777 u106 106),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108)⟩,⟨Z3447,Z7107,Z3447,Z3447⟩⟩,⟨⟨(R Z699 u80 80),Z4707,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1572,Z5434,Z1572,Z1572⟩,⟨Z2449,(R Z6446 u119 119),Z2449,Z2449⟩,⟨Z3666,(R Z7522 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4082 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z5020 u106 106),Z969,Z969⟩,⟨Z1837,(R Z5566 u93 93),Z1837,Z1837⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6845 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z297,(R Z4330 u106 106),Z297,Z297⟩,⟨(R u7 Z1141 7),(R Z5250 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u56 56),(R (R Z5671 u100 100) u106 106),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3119 u128 128),Z6979,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z483,(R Z4561 u106 106),Z483,Z483⟩,⟨(R Z1362 u28 28),(R Z5356 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2334,Z5823,Z2334,Z2334⟩,⟨Z3519,Z7150,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R Z4938 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6626 u119 119),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3719,Z7603,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4200 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1012 84),Z5049,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u117 Z1914 117),(R Z5596 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2941 57),(R Z6868 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4395 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5270 u106 106),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),(R Z5700 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3320,(R Z7021 u119 119),Z3320,Z3320⟩⟩,⟨⟨(R Z543 u76 76),Z4602,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1421,(R Z5377 u106 106),Z1421,Z1421⟩,⟨Z2402,Z5962,Z2402,Z2402⟩,⟨Z3572,(R Z7249 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z4956 u106 106),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R u65 Z1689 65),Z5481,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u58 58),Z6734,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3763,(R Z7739 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4248,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1056 117),Z5209,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R Z5616 u106 106),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6895,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4451,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u57 Z1242 57),Z5312,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2209,Z5737,Z2209,Z2209⟩,⟨Z3376,Z7054,Z3376,Z3376⟩⟩,⟨⟨(R Z646 u93 93),Z4652,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5406,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2429,Z6138,Z2429,Z2429⟩,⟨Z3619,(R Z7322 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z856 65),(R Z4974 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,(R (R Z5511 u93 93) u106 106),Z1744,Z1744⟩,⟨Z2649,Z6752,Z2649,Z2649⟩,⟨Z3837,Z7780,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3939,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5001 u100 100),Z917,Z917⟩,⟨(R Z1815 u100 100),(R Z5540 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u84 Z2696 84),Z6816,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z269,Z4291,Z269,Z269⟩,⟨Z1116,(R Z5234 u93 93),Z1116,Z1116⟩,⟨(R u71 Z2007 71),(R (R Z5653 u100 100) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3057 121),Z6930,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4516 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,Z5341,Z1326,Z1326⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),Z5789,(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,⟨Z3456,Z7123,Z3456,Z3456⟩⟩,⟨⟨Z703,(R Z4923 u93 93),Z703,Z703⟩,⟨Z1585,Z5438,Z1585,Z1585⟩,⟨Z2453,Z6526,Z2453,Z2453⟩,⟨Z3689,(R Z7568 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1000 84),Z5029,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1871,(R Z5575 u93 93),Z1871,Z1871⟩,⟨Z2842,Z6849,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z309 7),Z4351,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z5256 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2064 120),(R Z5679 u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6994 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4565 u106 106),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R Z1366 u28 28),(R Z5362 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2344 u125 125),Z5831,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3531,Z7158,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R Z4942 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,Z5462,Z1637,Z1637⟩,⟨(R u121 Z2547 121),Z6702,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,(R Z7631 u119 119),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4213 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1016 84),Z5195,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1928,Z5600,Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6882 u119 119),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4415 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),(R Z5276 u106 106),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2128 121),(R Z5711 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z7036 u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z548 12),Z4619,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1427,Z5383,Z1427,Z1427⟩,⟨Z2409,Z5998,Z2409,Z2409⟩,⟨Z3589,(R Z7255 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z814 1),Z4960,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5488,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u118 118),(R Z6738 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3795,(R (R Z7747 u28 28) u119 119),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4263,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1077,Z5213,Z1077,Z1077⟩,⟨Z1968,Z5623,Z1968,Z1968⟩,⟨(R u57 Z3019 57),(R Z6900 u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4470 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1254 57),Z5316,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2216 108),Z5745,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3384,Z7061,Z3384,Z3384⟩⟩,⟨⟨(R Z651 u93 93),Z4670,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1544 126),(R Z5418 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2433,(R Z6194 u28 28),Z2433,Z2433⟩,⟨Z3642,Z7338,Z3642,Z3642⟩⟩,⟨⟨Z882,Z4980,Z882,Z882⟩,⟨(R Z1761 u100 100),(R Z5515 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2661 u119 119),Z6757,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3858,Z7801,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4059,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u20 20),Z5007,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1821,(R (R Z5545 u93 93) u106 106),Z1821,Z1821⟩,⟨(R u120 Z2703 120),(R Z6829 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z288,Z4307,Z288,Z288⟩,⟨(R Z1126 u118 118),Z5238,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2018 71),(R Z5658 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z6964,Z3071,Z3071⟩⟩,⟨⟨Z436,Z4527,Z436,Z436⟩,⟨Z1338,Z5345,Z1338,Z1338⟩,⟨Z2313,Z5800,Z2313,Z2313⟩,⟨Z3489,(R Z7130 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4927 u106 106),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1597,(R (R Z5444 u100 100) u106 106),Z1597,Z1597⟩,⟨(R u108 Z2481 108),(R Z6550 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3696,(R Z7590 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),Z5035,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1897 u53 53),(R Z5586 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2851 u53 53),Z6856,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4371 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5260,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2076 120),(R Z5686 u100 100),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7000 u28 28) u119 119),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4583 u106 106),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1379,Z5367,Z1379,Z1379⟩,⟨(R u126 Z2377 126),Z5842,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3548,Z7170,Z3548,Z3548⟩⟩,⟨⟨(R u16 Z761 16),Z4946,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5467 u106 106),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u54 Z2561 54),Z6715,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3752,(R Z7688 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4221,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1020 84),Z5199,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u54 Z1936 54),Z5606,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2953 121),Z6887,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,Z4428,Z334,Z334⟩,⟨(R u120 Z1223 120),Z5286,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5723,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3341,(R Z7043 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z609,Z4627,Z609,Z609⟩,⟨(R u84 Z1435 84),Z5391,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2415,(R Z6026 u119 119),Z2415,Z2415⟩,⟨Z3596,Z7269,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z827 1),(R Z4966 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),Z5494,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6742,Z2619,Z2619⟩,⟨Z3821,(R Z7752 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z194,Z4271,Z194,Z194⟩,⟨(R u54 Z1083 54),Z5217,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1976 u118 118),Z5630,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3029 57),Z6910,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4482 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z5321,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2222 108),(R Z5762 u106 106),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3390,Z7090,Z3390,Z3390⟩⟩,⟨⟨(R u16 Z663 16),Z4685,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1553,(R Z5422 u93 93),Z1553,Z1553⟩,⟨Z2438,Z6226,Z2438,Z2438⟩,⟨Z3649,(R Z7355 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u84 Z892 84),Z4985,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1771,(R (R Z5521 u93 93) u100 100),Z1771,Z1771⟩,⟨(R Z2665 u119 119),Z6762,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3862,(R Z7831 u119 119),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),(R (R Z4992 u100 100) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1790,(R (R Z5530 u93 93) u100 100),Z1790,Z1790⟩,⟨Z2680,Z6795,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4282,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5224 u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1987 7),Z5637,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z6920,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4491 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5331 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2241,(R Z5772 u106 106),Z2241,Z2241⟩,⟨Z3443,Z7101,Z3443,Z3443⟩⟩,⟨⟨Z687,Z4702,Z687,Z687⟩,⟨Z1566,(R Z5431 u100 100),Z1566,Z1566⟩,⟨Z2444,(R Z6410 u28 28),Z2444,Z2444⟩,⟨Z3661,Z7499,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R Z5015 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1830,(R Z5559 u93 93),Z1830,Z1830⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R Z6841 u28 28),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z294,Z4319,Z294,Z294⟩,⟨(R u7 Z1135 7),Z5246,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R (R Z5666 u100 100) u106 106),Z2048,Z2048⟩,⟨(R u108 Z3105 108),(R Z6972 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z458,(R Z4555 u106 106),Z458,Z458⟩,⟨Z1358,(R Z5352 u100 100),Z1358,Z1358⟩,⟨(R Z2321 u61 61),Z5817,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3503,Z7145,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),Z4935,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1603 u93 93),(R Z5452 u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2507,Z6602,Z2507,Z2507⟩,⟨Z3715,(R (R Z7596 u28 28) u119 119),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4191,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1009 84),Z5042,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1908,(R Z5591 u100 100),Z1908,Z1908⟩,⟨(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),Z6864,(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4390 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,Z5267,Z1184,Z1184⟩,⟨(R u57 Z2095 57),(R Z5693 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7016,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z538,Z4592,Z538,Z538⟩,⟨Z1391,(R Z5374 u106 106),Z1391,Z1391⟩,⟨(R u126 Z2394 126),Z5862,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3568,Z7231,Z3568,Z3568⟩⟩,⟨⟨(R u16 Z773 16),Z4953,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u1 Z1672 1),Z5476,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2573 54),Z6728,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3759,(R Z7733 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4233,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),Z5206,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1952,(R Z5611 u106 106),Z1952,Z1952⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4443,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u120 Z1228 120),Z5301,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2204,Z5732,Z2204,Z2204⟩,⟨Z3372,Z7050,Z3372,Z3372⟩⟩,⟨⟨Z625,Z4648,Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),Z5401,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2426,Z6118,Z2426,Z2426⟩,⟨Z3614,Z7285,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z847 65),(R Z4971 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z5508,Z1729,Z1729⟩,⟨Z2642,Z6748,Z2642,Z2642⟩,⟨Z3830,Z7771,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,(R Z4996 u100 100),Z908,Z908⟩,⟨Z1808,(R Z5534 u93 93),Z1808,Z1808⟩,⟨(R (R Z2692 u20 20) u56 56),Z6811,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z247,Z4287,Z247,Z247⟩,⟨Z1108,(R Z5228 u93 93),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5645,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z6925,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4506 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1320,(R Z5335 u93 93),Z1320,Z1320⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R Z5778 u106 106),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨Z3451,Z7110,Z3451,Z3451⟩⟩,⟨⟨(R Z700 u80 80),Z4730,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1574,Z5435,Z1574,Z1574⟩,⟨Z2450,(R Z6494 u28 28),Z2450,Z2450⟩,⟨Z3668,(R Z7526 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4083 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z997 84),Z5021,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1839 u44 44),(R Z5567 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6846 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z298,(R Z4331 u106 106),Z298,Z298⟩,⟨(R u7 Z1143 7),(R Z5251 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u56 56),(R Z5672 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3205 126),(R Z6981 u119 119),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4562 u106 106),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1363 u28 28),(R Z5357 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,Z5826,Z2336,Z2336⟩,⟨Z3522,(R Z7151 u119 119),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z742 71),Z4939,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u16 Z1614 16),Z5456,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2541 121),Z6642,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3722,Z7615,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4203,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1013 84),Z5056,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1919,(R Z5597 u100 100),Z1919,Z1919⟩,⟨(R u57 Z2945 57),Z6875,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4399 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1212 120),(R Z5271 u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2123 121),(R Z5701 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,Z7025,Z3322,Z3322⟩⟩,⟨⟨(R Z544 u76 76),Z4603,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u84 Z1422 84),(R Z5380 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2403,Z5978,Z2403,Z2403⟩,⟨Z3574,(R Z7250 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u16 Z778 16),Z4957,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u65 Z1692 65),Z5482,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6735,Z2596,Z2596⟩,⟨Z3775,(R Z7741 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4255,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5210 u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,Z5617,Z1961,Z1961⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6896,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4461,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u57 Z1248 57),(R Z5313 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),Z5738,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3378,Z7057,Z3378,Z3378⟩⟩,⟨⟨Z647,Z4654,Z647,Z647⟩,⟨(R u126 Z1539 126),Z5407,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2430,Z6146,Z2430,Z2430⟩,⟨Z3620,(R Z7333 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z859,(R Z4977 u93 93),Z859,Z859⟩,⟨Z1757,(R Z5512 u93 93),Z1757,Z1757⟩,⟨Z2655,Z6753,Z2655,Z2655⟩,⟨Z3840,Z7789,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3955,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z932,(R Z5002 u106 106),Z932,Z932⟩,⟨(R Z1816 u100 100),(R Z5541 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 Z2697 120),(R Z6817 u119 119),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z270,Z4294,Z270,Z270⟩,⟨Z1119,(R Z5235 u100 100),Z1119,Z1119⟩,⟨(R u71 Z2010 71),(R Z5655 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3058 121),(R Z6931 u119 119),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4518,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,(R Z5342 u106 106),Z1331,Z1331⟩,⟨Z2295,Z5790,Z2295,Z2295⟩,⟨Z3458,(R Z7127 u119 119),Z3458,Z3458⟩⟩,⟨⟨(R Z704 u80 80),Z4924,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1586,Z5441,Z1586,Z1586⟩,⟨Z2454,(R Z6534 u28 28),Z2454,Z2454⟩,⟨Z3690,(R Z7578 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4095,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1001 84),Z5030,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1893,(R Z5576 u93 93),Z1893,Z1893⟩,⟨Z2843,Z6851,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z310 7),Z4362,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),(R Z5257 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2070 120),(R Z5680 u100 100),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3211,(R Z6995 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z491 u106 106),(R Z4567 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1368,(R Z5363 u106 106),Z1368,Z1368⟩,⟨(R Z2345 u125 125),Z5837,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3545,Z7161,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),Z4943,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u128 128),Z5463,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6710 u119 119),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3739,(R Z7633 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4214 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),(R Z5196 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u54 Z1930 54),Z5601,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2949 121),(R Z6883 u119 119),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4419 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1219 84),Z5277,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2145,(R Z5715 u106 106),Z2145,Z2145⟩,⟨Z3333,Z7039,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4621,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u84 Z1429 84),Z5384,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2411,Z6002,Z2411,Z2411⟩,⟨Z3591,Z7263,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),Z4961,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5489,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u118 118),Z6739,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3799,(R Z7748 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4266 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,Z5214,Z1079,Z1079⟩,⟨(R Z1971 u118 118),Z5624,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3020 57),Z6901,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4474 u100 100) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),(R Z5317 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2219 108),Z5752,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3385,Z7083,Z3385,Z3385⟩⟩,⟨⟨Z652,Z4671,Z652,Z652⟩,⟨(R u126 Z1545 126),(R (R Z5419 u93 93) u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2434,Z6202,Z2434,Z2434⟩,⟨Z3644,Z7340,Z3644,Z3644⟩⟩,⟨⟨Z884,(R Z4981 u106 106),Z884,Z884⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5516 u93 93),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2662 u119 119),Z6758,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3859,Z7810,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4063,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,Z5010,Z943,Z943⟩,⟨Z1822,(R (R Z5549 u93 93) u106 106),Z1822,Z1822⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6831,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z290,Z4308,Z290,Z290⟩,⟨(R Z1127 u118 118),Z5239,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),(R Z5661 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6965,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4531,Z440,Z440⟩,⟨Z1339,Z5346,Z1339,Z1339⟩,⟨(R (R Z2316 u46 46) u61 61),Z5802,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3491,(R Z7132 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4929,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1598,(R Z5445 u100 100),Z1598,Z1598⟩,⟨Z2482,(R Z6562 u28 28),Z2482,Z2482⟩,⟨Z3707,(R Z7591 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4103,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1005 84),Z5036,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u117 Z1900 117),(R Z5587 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2923 120),Z6858,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4374 u93 93) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5261,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u100 100),(R Z5687 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7002,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4586 u106 106),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1385,Z5368,Z1385,Z1385⟩,⟨(R u126 Z2382 126),Z5845,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,Z7175,Z3550,Z3550⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),Z4947,(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5471 u106 106),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2563,Z6717,Z2563,Z2563⟩,⟨Z3754,(R Z7689 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4226,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1021 84),Z5200,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1937,Z5607,Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4430 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),Z5290,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5725,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,Z7045,Z3351,Z3351⟩⟩,⟨⟨Z615,Z4631,Z615,Z615⟩,⟨(R u84 Z1438 84),Z5395,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2418,Z6030,Z2418,Z2418⟩,⟨Z3608,Z7270,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4967 u93 93) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1712,Z5497,Z1712,Z1712⟩,⟨Z2620,Z6743,Z2620,Z2620⟩,⟨Z3822,(R (R Z7753 u28 28) u119 119),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4272,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1086 54),Z5220,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1977,Z5631,Z1977,Z1977⟩,⟨(R u57 Z3030 57),Z6911,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4483 u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1277 121),Z5326,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2224 108),(R Z5766 u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3425,Z7096,Z3425,Z3425⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4686,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1554,(R Z5424 u93 93),Z1554,Z1554⟩,⟨Z2439,Z6350,Z2439,Z2439⟩,⟨Z3651,(R Z7356 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z894 84),Z4986,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1773,(R (R (R Z5522 u93 93) u100 100) u106 106),Z1773,Z1773⟩,⟨Z2666,(R Z6763 u119 119),Z2666,Z2666⟩,⟨Z3863,(R Z7852 u119 119),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29325 ok29325)
