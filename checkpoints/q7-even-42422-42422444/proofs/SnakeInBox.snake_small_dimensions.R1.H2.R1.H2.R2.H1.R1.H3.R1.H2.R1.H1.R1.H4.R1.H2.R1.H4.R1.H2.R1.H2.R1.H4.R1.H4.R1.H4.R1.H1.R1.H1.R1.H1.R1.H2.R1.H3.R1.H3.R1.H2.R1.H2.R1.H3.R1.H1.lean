import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s41648 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342697) (lf 828747003763834900) (lf 90117)) (node (lf 125905692565637) (lf 1008889886529028120) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 109958276907072) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 1103475378334548006) (lf 7315742821) (lf 7315742821))) (node (node (lf 79791760605869320014209030) (lf 1105960) (lf 882787997316579350) (lf 79791760605869320014209030)) (node (lf 6936768500368374268044) (lf 1035951066443415592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 8486511192379956658252) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 1103503967247908926) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 981886982677020730) (lf 8781559997477323096102) (lf 1812127763)) (node (lf 136351858475160) (lf 123157785346106) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610379350227) (lf 1130511267736879112) (lf 122610379350227) (lf 122610379350227)) (node (lf 9408965512754617893054) (lf 7453160220494521352200) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 102815008776339) (lf 1117019160754192486) (lf 102815008776339) (lf 102815008776339)) (node (lf 46734412161093) (lf 8412553067204515938358) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 1130534358286712852) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 6051198665889813790732) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1138823) (lf 3391859) (lf 7305703368091958116372) (lf 1138823)) (node (lf 127005875298467) (lf 94565113888808) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980293) (lf 1026943867054456896) (lf 13758980293) (lf 13758980293)) (node (lf 69826438291535) (lf 1103512761730449446) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 139646432772103) (lf 882806692369694746) (lf 1155085)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 1035947768177016922) (lf 14295802005) (lf 14295802005)) (node (lf 1693419988264583272) (lf 1103503967784779846) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108257235077) (lf 125353654517824) (lf 882802290967740464) (lf 117108257235077)) (node (lf 105015911276699) (lf 116561655005256) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 1103466580496564236) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 7305649318299359805448) (lf 3383707) (lf 3383707))) (node (node (lf 253979) (lf 8043555118842196099096) (lf 253979) (lf 253979)) (node (lf 117111747289221) (lf 9371846809433940754486) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074083391570215076) (lf 1130512368188047382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 828744804203675660) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1071938082557460500) (lf 1409392645)) (node (lf 1400875) (lf 837769590141796392) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 8486421118188385828936) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 1130534359763107882) (lf 974931) (lf 974931))) (node (node (lf 385041) (lf 13691347020) (lf 7010555471708161441828) (lf 385041)) (node (lf 12550824083) (lf 7822320301741961707564) (lf 12550824083) (lf 12550824083)) (node (lf 16577716375) (lf 137998776573974) (lf 16577716375) (lf 16577716375)) (node (lf 1711434936395595868) (lf 138004682096744) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 100615582834835) (lf 1035937874786959432) (lf 1071965575314260038) (lf 100615582834835)) (node (lf 96111964126363120197550110) (lf 119860995244116) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 1130514566540247052) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7010528434717234380808) (lf 3211543) (lf 3211543))) (node (node (lf 999903581552459926) (lf 6863008534118911098904) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 113812943986883) (lf 102261695447098) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805189808295) (lf 138001058578458) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293515) (lf 6494001588452941152268) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7231862348606289805445) (lf 774702708119928856) (lf 828755799991205910) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 1008916274136809512) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843407) (lf 1026930673317609544) (lf 1843407) (lf 1843407)) (node (lf 2056403) (lf 138001461477438) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 837769590141796359) (lf 7305676356389798494246) (lf 1187857)) (node (lf 135802102669479) (lf 1035922479409578028) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950537) (lf 1130485978969063432) (lf 16711950537) (lf 16711950537)) (node (lf 2089087) (lf 6124985639985762959368) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462613) (lf 119853881704455) (lf 1071965570348154950) (lf 101715094462613)) (node (lf 4765294659) (lf 139653010145376) (lf 4765294659) (lf 4765294659)) (node (lf 14967070879) (lf 1130496974890811412) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 1071957875511640072) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 8265042148516679974936) (lf 11208532131) (lf 11208532131)) (node (lf 1646789) (lf 8486511182484352008250) (lf 1646789) (lf 1646789)) (node (lf 66527500509225) (lf 1130500274499485732) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244383) (lf 7453376395475658784780) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 7453178241490100633620) (lf 155659)) (node (lf 125355399856260) (lf 9371972893730832941080) (lf 125355399856260) (lf 125355399856260)) (node (lf 981896882577490058) (lf 1008918473160097856) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693613) (lf 134702523793446) (lf 7315693613) (lf 7315693613))) (node (node (lf 900803497552822404) (lf 102263641554984) (lf 8781541974282720559126) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 125351439925288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 1026932872340865100) (lf 1728659) (lf 1728659)) (node (lf 17114800375) (lf 1130534361105285182) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 102261695397895) (lf 792726999885283370) (lf 10403094675)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 1130514566271811592) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105593) (lf 6272586614173472079880) (lf 2105593) (lf 2105593))) (node (node (lf 837756402512576650) (lf 1144050654123114616) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926090784102505085681668) (lf 9371783759039157452854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 1130493676490096662) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 828743704692031500) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3375481) (lf 999900282278887444) (lf 1204363)) (node (lf 126456052375686) (lf 12482723880) (lf 126456052375686) (lf 126456052375686)) (node (lf 112713566560397) (lf 1144037459110920256) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 134702523826218) (lf 17114718439) (lf 17114718439))) (node (node (lf 5167489029) (lf 900814492802809900) (lf 8191210137324945391642) (lf 5167489029)) (node (lf 11215841098488869093392) (lf 126455380754476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728663) (lf 9150612004428334268512) (lf 1728663) (lf 1728663)) (node (lf 17249018041) (lf 138001997692998) (lf 17249018041) (lf 17249018041))) (node (node (lf 954846693886673028) (lf 136348502523968) (lf 882809992917844030) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 126457259802696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321741) (lf 1130494775330652172) (lf 6510321741) (lf 6510321741)) (node (lf 3260681) (lf 6272640657369000624136) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 102264782405656) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 9371927874227233570870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 1130525562327777302) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178821) (lf 8781325796003048243212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 8191048005539336503318) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1144014369366392872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1827023) (lf 8265096218100487585864) (lf 1827023) (lf 1827023)) (node (lf 679987) (lf 1130507971886301232) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 15033171975) (lf 855785095276511268) (lf 647215)) (node (lf 34638307680279) (lf 8412634126500250615852) (lf 34638307680279) (lf 34638307680279)) (node (lf 2040021) (lf 138000118751274) (lf 2040021) (lf 2040021)) (node (lf 2056381) (lf 6051162634893771505672) (lf 2056381) (lf 2056381))) (node (node (lf 12282175639) (lf 954875280517398604) (lf 882809987549134910) (lf 12282175639)) (node (lf 105015911309471) (lf 14227947604) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451359) (lf 137998105378828) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326231) (lf 8191120055436793167880) (lf 3326231) (lf 3326231))) (node (node (lf 532497) (lf 837753100688637976) (lf 532497) (lf 532497)) (node (lf 8486430125394151096454) (lf 7822320309438543102010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108012517094375590) (lf 1103490770692259866) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490125) (lf 7305676342096147333132) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 837753102903230488) (lf 7305703369191469744150) (lf 319495)) (node (lf 11068532859376786292772) (lf 954875276826345512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101173905) (lf 1117002666804592712) (lf 15101173905) (lf 15101173905)) (node (lf 1728691) (lf 138001998348358) (lf 1728691) (lf 1728691))) (node (node (lf 139273) (lf 100064886784054) (lf 855785095410728998) (lf 139273)) (node (lf 100617327796375) (lf 112162400469046) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1130493675550572552) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 7231790284410349322248) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416393367) (lf 1144034161448697946) (lf 12416393367) (lf 12416393367)) (node (lf 6644392003) (lf 139653278580836) (lf 6644392003) (lf 6644392003)) (node (lf 17114587295) (lf 138001058529300) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 8781505937789120135176) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 7822338305145354944536) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1026922976736215098) (lf 1663051) (lf 1663051)) (node (lf 59930565173323) (lf 1103489671851704356) (lf 59930565173323) (lf 59930565173323)) (node (lf 3375457) (lf 5682272796012252938260) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548883) (lf 3211631) (lf 6272640663966070390804) (lf 548883)) (node (lf 30239321546787) (lf 9372062965723380514840) (lf 30239321546787) (lf 30239321546787)) (node (lf 42336231399437) (lf 981901273039798336) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941677) (lf 1130511269750145062) (lf 1941677) (lf 1941677))) (node (node (lf 106507) (lf 109960491499560) (lf 1071939182069088278) (lf 106507)) (node (lf 4228259887) (lf 136347495776296) (lf 4228259887) (lf 4228259887)) (node (lf 12544308438262509879364) (lf 1117004865827848268) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783975) (lf 1103503967650562116) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 109960223064128) (lf 882798992432857130) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 14630469696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 120410684874907) (lf 137997836943368) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 7305604282303086018568) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539877081226) (lf 900803493189976088) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747289283) (lf 1026920777310011446) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 1130496975025029142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 7453151215494289850380) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3473785) (lf 7305793440084505690132) (lf 1597587)) (node (lf 57727112241189) (lf 14227767336) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906480269) (lf 1117019159478976576) (lf 15906480269) (lf 15906480269)) (node (lf 1958125) (lf 1130511270018580522) (lf 1958125) (lf 1958125))) (node (node (lf 112711552868493) (lf 94567328989228) (lf 828753601907441700) (lf 112711552868493)) (node (lf 11879678096) (lf 7379517379178834346028) (lf 11879678096) (lf 11879678096)) (node (lf 2023623) (lf 1144037459111002208) (lf 2023623) (lf 2023623)) (node (lf 1007723) (lf 134703731245130) (lf 1007723) (lf 1007723))) (node (node (lf 30238247673875) (lf 139646432968715) (lf 1071961177267748926) (lf 30238247673875)) (node (lf 12685107373) (lf 116561923440716) (lf 12685107373) (lf 12685107373)) (node (lf 761933) (lf 1130500272888872972) (lf 761933) (lf 761933)) (node (lf 3244301) (lf 7231871349203642138632) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 9371981917422762115126) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 1130534358420930582) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 828747003226963980) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 7305649325995941199894) (lf 11074084997)) (node (lf 102815948431523) (lf 119852807749672) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 9150539933640156676168) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 1130512369932877872) (lf 2007267) (lf 2007267))) (node (node (lf 1302673) (lf 15301640203) (lf 1071957877390688292) (lf 1302673)) (node (lf 11437512784544503578662) (lf 9371864818334892130348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843353) (lf 138003608412254) (lf 1843353) (lf 1843353)) (node (lf 2105533) (lf 828739306377019400) (lf 2105533) (lf 2105533))) (node (node (lf 12282224791) (lf 112159515033676) (lf 909834883848290372) (lf 12282224791)) (node (lf 105015844192414) (lf 125358956118106) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101321435) (lf 1130485979774369812) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 7305703361494888349704) (lf 3277083) (lf 3277083))) (node (node (lf 6510092305) (lf 1026904284635594776) (lf 6510092305) (lf 6510092305)) (node (lf 57729259986953) (lf 9371846811632964010042) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 134700510019610) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473749) (lf 855785093665898508) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 981868290710913048) (lf 882806692101259286) (lf 1368199)) (node (lf 103915460059301) (lf 1117004865827602472) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646737) (lf 8412670172889455689804) (lf 1646737) (lf 1646737)) (node (lf 958565) (lf 16443179112) (lf 958565) (lf 958565))) (node (node (lf 11879456909) (lf 1116992772475125814) (lf 999900283486847014) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 126456051843126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905995) (lf 1130496974085505032) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093884496544365527102) (lf 666607518621007880) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416393353) (lf 1117015862219309152) (lf 12416393353) (lf 12416393353)) (node (lf 15235326147) (lf 16643981418) (lf 15235326147) (lf 15235326147)) (node (lf 15101321437) (lf 1130512368053829652) (lf 15101321437) (lf 15101321437)) (node (lf 3244331) (lf 7453376393276635529224) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 9150503878454858579992) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 1144016568390074426) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801067) (lf 1103492970386636836) (lf 61030076801067) (lf 61030076801067)) (node (lf 3514795) (lf 6493929535256949604372) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 747678908983590932) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 954857684640038952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285601153092) (lf 1008926169741606976) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1957999) (lf 1130514568285077542) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 126453166161960) (lf 7305658335394219212826) (lf 1155211)) (node (lf 7449468971) (lf 102266124582956) (lf 7449468971) (lf 7449468971)) (node (lf 14295916741) (lf 9371972926716181774420) (lf 14295916741) (lf 14295916741)) (node (lf 16577781943) (lf 1103512763743715396) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 119852807749639) (lf 891813893100847152) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 868416) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224362949183415074970) (lf 1103463281961631756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3318163) (lf 6493992579054663139336) (lf 3318163) (lf 3318163))) (node (node (lf 1812111373) (lf 94568200896536) (lf 1812111373) (lf 1812111373)) (node (lf 125907840344261) (lf 1144014369366474806) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 1103486372377247766) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 6051207673089068548108) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 3219847) (lf 891794097059708948) (lf 872488965)) (node (lf 26940786647049) (lf 15435874344) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 7822338331533634011208) (lf 5302214727) (lf 5302214727)) (node (lf 2105521) (lf 1130525563669954602) (lf 2105521) (lf 2105521))) (node (node (lf 7527046280383705464964) (lf 524299) (lf 828755800930730020) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 900814488306450476) (lf 12550856883) (lf 12550856883)) (node (lf 14967005335) (lf 1117018059967381604) (lf 14967005335) (lf 14967005335)) (node (lf 2056411) (lf 134705073422430) (lf 2056411) (lf 2056411))) (node (node (lf 10256632915856673923090) (lf 954873081494143048) (lf 107764488405060) (lf 10256632915856673923090)) (node (lf 35738356244527) (lf 126457528238156) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 1103489670241091596) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 747672311913824264) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 126454038577176) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 918836583665762362) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 1130496975293464602) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490121) (lf 7453178237092054122508) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221601413) (lf 116557292929035) (lf 828753600967917590) (lf 13221601413)) (node (lf 837764100167843978) (lf 136347495432232) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101190349) (lf 9150566955237920948296) (lf 15101190349) (lf 15101190349)) (node (lf 2023651) (lf 134701986414640) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 1138794) (lf 891802893152731172) (lf 1302663)) (node (lf 101717107957911) (lf 1008900881645305900) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101239497) (lf 1130480481410842632) (lf 15101239497) (lf 15101239497)) (node (lf 1941725) (lf 7453115184498247565320) (lf 1941725) (lf 1941725))) (node (node (lf 13745439023113) (lf 1035944471588290644) (lf 909835983359918150) (lf 13745439023113)) (node (lf 1144019321196298398) (lf 125359358771296) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202833862863) (lf 1130493676355878932) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178785) (lf 891813890416492552) (lf 3178785) (lf 3178785))) (node (node (lf 2885984291) (lf 1143997876692058136) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 8412670162993851039802) (lf 13490512069) (lf 13490512069)) (node (lf 57731273269289) (lf 1130494776941264932) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391835) (lf 1071957875780075532) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79790579942186610048679940) (lf 1035911486507892760) (lf 7305766419586253045782) (lf 79790579942186610048679940)) (node (lf 97318390243469) (lf 119853881704488) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 8265123241897275113548) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 1130511271360757822) (lf 2007253) (lf 2007253))) (node (node (lf 1450129) (lf 102263910039610) (lf 882796793409601574) (lf 1450129)) (node (lf 9076653868811560468630) (lf 12482773050) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 138001058430984) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099734106334) (lf 828744803935240200) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6107127827) (lf 1144039658134208519) (lf 6107127827) (lf 6107127827)) (node (lf 14161633475) (lf 7379535399074901999670) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 1130525562193559572) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 909801898499457032) (lf 3522861) (lf 3522861))) (node (node (lf 55528357437477) (lf 9150566928849641881624) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 981894675969933376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609002) (lf 134701181108260) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457381) (lf 675621314945531924) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 7010456383720266088468) (lf 155653)) (node (lf 94569074278532) (lf 9150593950447406153752) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 1117002666804314176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742797) (lf 1130496976098770982) (lf 7315742797) (lf 7315742797))) (node (node (lf 684626317392527492) (lf 1138728) (lf 7453376400973216923670) (lf 684626317392527492)) (node (lf 8707709976289488486564) (lf 1117015860944044072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 1008918473831350348) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 1130525565012131902) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422773267) (lf 1008908580441292858) (lf 1071947978162110502) (lf 3422773267)) (node (lf 136351858475160) (lf 125356808634426) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610379350219) (lf 1103490769484300296) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249067257) (lf 8191029983444245594120) (lf 17249067257) (lf 17249067257))) (node (node (lf 120407194820755) (lf 1144040758518464614) (lf 120407194820755) (lf 120407194820755)) (node (lf 55530505183301) (lf 8486340043499488362550) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 1103466581167652886) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 6124985642184786214924) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3424627) (lf 792714905257377812) (lf 1204359)) (node (lf 100066766635142) (lf 1116987273641295912) (lf 100066766635142) (lf 100066766635142)) (node (lf 14832738507) (lf 1035951066443415616) (lf 14832738507) (lf 14832738507)) (node (lf 13503516619794991923246) (lf 1130534359494672422) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 24740152582149) (lf 139646432772107) (lf 909828290133966874) (lf 24740152582149)) (node (lf 35737416622121) (lf 119858310889516) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 9371981937213971415130) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161204) (lf 1130525565549002822) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 83572884127876) (lf 126452897726528) (lf 7453376415266868084784) (lf 83572884127876)) (node (lf 105015911211163) (lf 119860189937736) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869901) (lf 1130488178260787212) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 7453223270889304653832) (lf 3178761) (lf 3178761))) (node (node (lf 253975) (lf 8264916047727113371672) (lf 253975) (lf 253975)) (node (lf 125907840311429) (lf 9150503894947532996662) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820014244) (lf 1103492969447112726) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440961) (lf 7305586270103599759372) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 828747003898052630) (lf 2483134469)) (node (lf 58827831877675) (lf 100059853537320) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 918844282260521032) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 134702523875376) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 14228185172) (lf 7305703376888051138596) (lf 647185)) (node (lf 837769598262853778) (lf 900814490588217388) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568218308758) (lf 137999045009434) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105595) (lf 5460866824533992112136) (lf 2105595) (lf 2105595))) (node (node (lf 10268893331) (lf 109960491778120) (lf 111063023288394) (lf 10268893331)) (node (lf 96114251527134608856825886) (lf 123159530176596) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690034767) (lf 1103503963892465676) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 7231889363602151653384) (lf 3227927) (lf 3227927))) (node (node (lf 794655) (lf 819738699360550936) (lf 794655) (lf 794655)) (node (lf 15503794375) (lf 1116994970222854202) (lf 15503794375) (lf 15503794375)) (node (lf 1108016365720846534) (lf 1130507970409906202) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342667) (lf 828753600296828940) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 10200743943) (lf 7305676347593705472022) (lf 1105927)) (node (lf 24741897609229) (lf 1026930672914726952) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101173961) (lf 9150611991234194735176) (lf 15101173961) (lf 15101173961)) (node (lf 2056371) (lf 134703329247300) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 837769595577647158) (lf 828759099599880230) (lf 1140957193)) (node (lf 135802102669463) (lf 1144008871808679980) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950489) (lf 1103466580228128776) (lf 16711950489) (lf 16711950489)) (node (lf 69826975227999) (lf 6493920521460625080328) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10268893333) (lf 119856096428122) (lf 10268893333) (lf 10268893333)) (node (lf 5033730115) (lf 126459138850916) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612367) (lf 1103478675661520916) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162407) (lf 7231979435594699227144) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 8412616101106624823320) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 1008908578226700346) (lf 13490495625) (lf 13490495625)) (node (lf 13282128667113555558440) (lf 134702523777060) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277151) (lf 891789699013197836) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3506539) (lf 693635713455046676) (lf 286731)) (node (lf 1026915284114751620) (lf 9150620972045170425880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 1026932871938015296) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315497005) (lf 138001058676774) (lf 7315497005) (lf 7315497005))) (node (node (lf 900803498022609030) (lf 102263909990440) (lf 8191264178321450680342) (lf 900803498022609030)) (node (lf 8707709976289488437388) (lf 1144039658134208552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 9150611993433217990732) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 1103490773510832196) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 102263910383674) (lf 891813892698193962) (lf 12013707411)) (node (lf 34638576115739) (lf 13422362688) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066955) (lf 1103503963624030216) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105569) (lf 6493947543058389352456) (lf 2105569) (lf 2105569))) (node (node (lf 981871590588432522) (lf 774702701744554008) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681079912863791333380) (lf 900819985864589366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1035953273856082082) (lf 1103473178237517846) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522871) (lf 7010429357724455305228) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3408249) (lf 101165002719252) (lf 1335435)) (node (lf 1035927981061849222) (lf 524328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832738501) (lf 1035953265466703936) (lf 14832738501) (lf 14832738501)) (node (lf 16040911055) (lf 138001058709546) (lf 16040911055) (lf 16040911055))) (node (node (lf 5167751181) (lf 981879286095626284) (lf 7305793443383040573466) (lf 5167751181)) (node (lf 11215908654132681342992) (lf 11543593004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1827015) (lf 9150621011627589025888) (lf 1827015) (lf 1827015)) (node (lf 1153058410315284664) (lf 1103512763877933126) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116558232961156) (lf 136348770959424) (lf 891817192172601406) (lf 116558232961156)) (node (lf 9224227824150619963546) (lf 13422641224) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794717) (lf 1103475376589717516) (lf 794717) (lf 794717)) (node (lf 3293449) (lf 6494001586253917896712) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 10201071640) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 9150593966940080570422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 134700241584150) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 6051225687487578062860) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 6272631657866327261206) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 102258876825640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958095) (lf 8412670170690432434248) (lf 1958095) (lf 1958095)) (node (lf 111830139851395718072385586) (lf 1103489672657010736) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723245044590002182) (lf 15033491552) (lf 891813892295540772) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 8486421102795223040044) (lf 34638307581975) (lf 34638307581975)) (node (lf 1745049) (lf 138000521404464) (lf 1745049) (lf 1745049)) (node (lf 2105589) (lf 6124949611188743929864) (lf 2105589) (lf 2105589))) (node (node (lf 100615985488019) (lf 981896878281670732) (lf 7453376426261984362564) (lf 100615985488019)) (node (lf 140200551866551) (lf 136353669906516) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913153249393756454942) (lf 1103512759985618956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 828759097586614280) (lf 3162395) (lf 3162395))) (node (node (lf 794689) (lf 9371783742546483036184) (lf 794689) (lf 794689)) (node (lf 1646665) (lf 8043681238323460374586) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 1130512368456482842) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375445) (lf 765688909446594572) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 83571943931928) (lf 7453277321781414592534) (lf 581639)) (node (lf 11068532859376786243596) (lf 1026932871938015272) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1679505) (lf 9372062992111659581512) (lf 1679505) (lf 1679505)) (node (lf 9224480056518695862450) (lf 138002266783818) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473609) (lf 981884783653765174) (lf 882806693175001126) (lf 3288473609)) (node (lf 105015642742935) (lf 116560447045686) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189259) (lf 1103473177297993736) (lf 52233044189259) (lf 52233044189259)) (node (lf 14093884496544902529118) (lf 7305577260705321746440) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094446217) (lf 1026943869403299936) (lf 101715094446217) (lf 101715094446217)) (node (lf 13356277955) (lf 15435907174) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161129118) (lf 1103486372243030036) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326247) (lf 7453367386077380771848) (lf 3326247) (lf 3326247))) (node (node (lf 12013854883) (lf 8265060162915189489688) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 9371972912422530613306) (lf 50033081294923) (lf 50033081294923)) (node (lf 59930565173291) (lf 1130511269615927332) (lf 59930565173291) (lf 59930565173291)) (node (lf 3408225) (lf 6051207677487115059220) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3244399) (lf 6494001592850987663380) (lf 548899)) (node (lf 30239724216359) (lf 11543085096) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 1008922871206674496) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676941) (lf 1103490771497566246) (lf 15906676941) (lf 15906676941))) (node (node (lf 221195) (lf 112159514787880) (lf 6493992588950267789338) (lf 221195)) (node (lf 7449485359) (lf 139646433312808) (lf 7449485359) (lf 7449485359)) (node (lf 12544308438262509879316) (lf 1144026463994724428) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2089207) (lf 1130525565414785092) (lf 2089207) (lf 2089207))) (node (node (lf 14161207443) (lf 109960491499584) (lf 7453376411968333201450) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 15033172032) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029675210) (lf 1103512759717183496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 7453178234893030866952) (lf 3252619) (lf 3252619))) (node (node (lf 221205) (lf 1008889885857480728) (lf 221205) (lf 221205)) (node (lf 125907840311491) (lf 1035927976698970166) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 1130500273559961622) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 8191020978444014092300) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3506553) (lf 882786897804951572) (lf 1597603)) (node (lf 26940786663433) (lf 14630469672) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 136347495776320) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105583) (lf 1103490771766001706) (lf 2105583) (lf 2105583))) (node (node (lf 112711552835717) (lf 1116987274916986924) (lf 747687705076613156) (lf 112711552835717)) (node (lf 1466419) (lf 837764092986343468) (lf 1466419) (lf 1466419)) (node (lf 1630359) (lf 9372063005305799114848) (lf 1630359) (lf 1630359)) (node (lf 1007707) (lf 138002266128458) (lf 1007707) (lf 1007707))) (node (node (lf 30238650343447) (lf 139647305891904) (lf 891820490707484740) (lf 30238650343447)) (node (lf 12685099180) (lf 119860458373196) (lf 12685099180) (lf 12685099180)) (node (lf 15101305051) (lf 134702523580428) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 7305658325498614562824) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 119856968712216) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1144014369366818870) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1103472078994309146) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 7010456379322219577356) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 7453223278585886048278) (lf 13221568645)) (node (lf 837764100167843978) (lf 123151745286184) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972615) (lf 9371900862525073948744) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 1130514568956166192) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 15301959780) (lf 7305793448880598712356) (lf 1695889)) (node (lf 11437512784544503578646) (lf 8265096202707324796972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040009) (lf 16442679400) (lf 2040009) (lf 2040009)) (node (lf 2007277) (lf 7010393326728413020168) (lf 2007277) (lf 2007277))) (node (node (lf 6715326495144419672198) (lf 1117004867103031372) (lf 999906876395864132) (lf 6715326495144419672198)) (node (lf 139650796044470) (lf 14630600794) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202833862875) (lf 1103466581033435156) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391773) (lf 792708308187611144) (lf 3391773) (lf 3391773))) (node (node (lf 10625756967207314849808) (lf 1035911484024553496) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 57729259970569) (lf 8043699252721969889338) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498665) (lf 137999044902938) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490133) (lf 891813890684928012) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 1008889888475185176) (lf 999900282413105174) (lf 1630343)) (node (lf 95119232770189) (lf 1026937269984591912) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843345) (lf 954875278302806092) (lf 1843345) (lf 1843345)) (node (lf 958549) (lf 16845832296) (lf 958549) (lf 958549))) (node (node (lf 1187981) (lf 1144014370239397942) (lf 101166210678822) (lf 1187981)) (node (lf 9076653869361651925142) (lf 12214681654) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 1103478674856214536) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310388959) (lf 5682272789415183171592) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 828746454143238280) (lf 1035953267681312868) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624729795) (lf 17046683754) (lf 13624729795) (lf 13624729795)) (node (lf 1843423) (lf 1103492969312894996) (lf 1843423) (lf 1843423)) (node (lf 3260715) (lf 891787499989942280) (lf 3260715) (lf 3260715))) (node (node (lf 8338730055520019054755) (lf 9371864807339775852568) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 9372062984415078187066) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 1130514568150859812) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 828744804740546580) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 6494019607249497178132) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 981879282806915112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285601153036) (lf 119853881704512) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826438324327) (lf 1130525563401519142) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1269899) (lf 9329000488) (lf 7010528444612839030810) (lf 1269899)) (node (lf 4228243495) (lf 11543248940) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1008926170412744794) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023607) (lf 1130534361507938372) (lf 2023607) (lf 2023607))) (node (node (lf 1220629) (lf 119856096297024) (lf 909828291610361904) (lf 1220629)) (node (lf 105016045559963) (lf 16643981376) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956382669815962) (lf 1130484879725854732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 828752500516749320) (lf 3350935) (lf 3350935))) (node (node (lf 172045) (lf 6862963498122637312024) (lf 172045) (lf 172045)) (node (lf 125908377215173) (lf 7527172402059630149686) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820260036) (lf 1130507970141470742) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309887) (lf 6124994649384040972300) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 8781541973183208931348) (lf 1409359877)) (node (lf 57727649128485) (lf 868392) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989323) (lf 8043699260418551283784) (lf 6375989323) (lf 6375989323)) (node (lf 140753462198448) (lf 134701583761450) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 918828891648401546) (lf 1138752) (lf 7305676355290286866468) (lf 918828891648401546)) (node (lf 12282388643) (lf 954857684640202796) (lf 12282388643) (lf 12282388643)) (node (lf 14161600663) (lf 1144039658134257764) (lf 14161600663) (lf 14161600663)) (node (lf 2056379) (lf 138003608305758) (lf 2056379) (lf 2056379))) (node (node (lf 10256632915856673923078) (lf 981894679258415176) (lf 1071964475802632260) (lf 10256632915856673923078)) (node (lf 69823350956091) (lf 13691076684) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 1130511268005314572) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 8781397851398063046664) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 10201415704) (lf 12819095703) (lf 12819095703)) (node (lf 12027736542807803314182) (lf 981886979388473402) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805726941383) (lf 1103478676064174106) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 6493992581253686394892) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 123154362793995) (lf 747680008495218710) (lf 11074183301)) (node (lf 102266058326154) (lf 139646432968744) (lf 102266058326154) (lf 102266058326154)) (node (lf 1695949) (lf 8412724213885960978504) (lf 1695949) (lf 1695949)) (node (lf 2023635) (lf 138000521297968) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 16643981323) (lf 8781541981979301953572) (lf 1695879)) (node (lf 105015777091751) (lf 9371954890327439704108) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239449) (lf 1103463281693196296) (lf 15101239449) (lf 15101239449)) (node (lf 1941693) (lf 8190984947447971807240) (lf 1941693) (lf 1941693))) (node (node (lf 1677910025) (lf 1008926172627337306) (lf 8781560015069509140550) (lf 1677910025)) (node (lf 4362592305) (lf 126458870415456) (lf 4362592305) (lf 4362592305)) (node (lf 140202833862815) (lf 1103473178103300116) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244321) (lf 909828288926007304) (lf 3244321) (lf 3244321))) (node (node (lf 2886000675) (lf 7527172385566955733016) (lf 2886000675) (lf 2886000675)) (node (lf 1646791) (lf 8486484160886587736122) (lf 1646791) (lf 1646791)) (node (lf 66527500738633) (lf 1103475378200330276) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440987) (lf 7305766414088694906892) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760533807327459983364) (lf 1116976279532273688) (lf 8191210135125922136086) (lf 79791760533807327459983364)) (node (lf 103915728511117) (lf 1117012562409111592) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933395) (lf 8412697194487219961932) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 1103490773108179006) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 900822189384204346) (lf 7453376409769309945894) (lf 1204243)) (node (lf 136901614297241) (lf 109963645616186) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357961242) (lf 1103486371437723656) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099734106302) (lf 7010438362724686807048) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6107389979) (lf 1144039659006836836) (lf 6107389979) (lf 6107389979)) (node (lf 15235375299) (lf 7527109351664846848054) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 134700107366420) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 1071931485487693832) (lf 3178801) (lf 3178801))) (node (node (lf 10773096719422698307588) (lf 9371927857734559154200) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291233317385855918090) (lf 1008916274136809536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261412394) (lf 137999715991588) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506533) (lf 6051225691885624573972) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 7231817312605183361044) (lf 286725)) (node (lf 125355869642914) (lf 9371954879332323426328) (lf 125355869642914) (lf 125355869642914)) (node (lf 927853687049044106) (lf 1144024264971190336) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742765) (lf 1103478676869480486) (lf 7315742765) (lf 7315742765))) (node (node (lf 7379382255801213173892) (lf 100059182333963) (lf 8191246163922941165590) (lf 7379382255801213173892)) (node (lf 8707655931444491223180) (lf 1144037459110920232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794259) (lf 9150593979034708475980) (lf 1794259) (lf 1794259)) (node (lf 8523800631) (lf 134702925938750) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570256915) (lf 1026922978950807610) (lf 7305703380186586021930) (lf 5570256915)) (node (lf 136351858475160) (lf 126456320278586) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610379350171) (lf 1130512367248523272) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105599) (lf 675614717875765256) (lf 2105599) (lf 2105599))) (node (node (lf 120409073901723) (lf 136348770959466) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042054213) (lf 837769593363054646) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 1130488178931875862) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 6272559594774731063308) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3539315) (lf 855785094202769428) (lf 1335431)) (node (lf 126455045701766) (lf 1144008871808172072) (lf 126455045701766) (lf 126455045701766)) (node (lf 15906480331) (lf 123152416636992) (lf 15906480331) (lf 15906480331)) (node (lf 13503584176538449985582) (lf 1103478677137915946) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3020038157) (lf 139647305891880) (lf 101165405372442) (lf 3020038157)) (node (lf 35737416605737) (lf 123156845821996) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827027) (lf 1144034160576118874) (lf 1827027) (lf 1827027)) (node (lf 206716307144808) (lf 108859503738950) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 954846693886673028) (lf 126453166161984) (lf 891809490222497840) (lf 954846693886673028)) (node (lf 102816351084699) (lf 123158724870216) (lf 102816351084699) (lf 102816351084699)) (node (lf 761947) (lf 1103472078054785036) (lf 761947) (lf 761947)) (node (lf 3211529) (lf 738665112659066888) (lf 3211529) (lf 3211529))) (node (node (lf 516127) (lf 9371720692151699734552) (lf 516127) (lf 516127)) (node (lf 125908377182341) (lf 9371864823832450269238) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 1130514567211335702) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 7453160222693544607756) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 7010456384819777716246) (lf 4630618117)) (node (lf 58827831894059) (lf 1026920777309929512) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695947) (lf 9150503904843137646664) (lf 1695947) (lf 1695947)) (node (lf 1007715) (lf 138001058758704) (lf 1007715) (lf 1007715))) (node (node (lf 385055) (lf 14228217940) (lf 7453277329477995986980) (lf 385055)) (node (lf 1499191) (lf 7822338316140471222316) (lf 1499191) (lf 1499191)) (node (lf 1843413) (lf 137999716098084) (lf 1843413) (lf 1843413)) (node (lf 2056429) (lf 5534653800828964536328) (lf 2056429) (lf 2056429))) (node (node (lf 100615985504407) (lf 1117002668079775816) (lf 122058139566174) (lf 100615985504407)) (node (lf 96114251527134608588390430) (lf 125358553464916) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701915) (lf 1130525561656688652) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 7305676339897124077576) (lf 3277079) (lf 3277079))) (node (node (lf 532505) (lf 9371765728147973521432) (lf 532505) (lf 532505)) (node (lf 15503777987) (lf 1144016568389730362) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846502) (lf 1103489671180615706) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440973) (lf 7305658327697637818380) (lf 3440973) (lf 3440973)))) (node (node (node (lf 73735) (lf 10201653272) (lf 7453250300183650320406) (lf 73735)) (node (lf 26941055082509) (lf 1035937872303685672) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679561) (lf 9150620998433449492552) (lf 1679561) (lf 1679561)) (node (lf 1859795) (lf 138001864130628) (lf 1859795) (lf 1859795))) (node (node (lf 139277) (lf 100064618348598) (lf 7305703377987562766374) (lf 139277)) (node (lf 105015642841255) (lf 102266795671606) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711753881) (lf 1130488177992351752) (lf 16711753881) (lf 16711753881)) (node (lf 69826975227967) (lf 828743704423596040) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 101715094462601) (lf 1117012563684425818) (lf 101715094462601) (lf 101715094462601)) (node (lf 5033746499) (lf 15301689444) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612319) (lf 1130500273425743892) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 7453340364479616499720) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 8486403077401597247512) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 9371954898024021098554) (lf 13490495625) (lf 13490495625)) (node (lf 61030211084363) (lf 1103486373316771876) (lf 61030211084363) (lf 61030211084363)) (node (lf 3318163) (lf 8781541968785162420236) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 6272631656766815633428) (lf 548875)) (node (lf 125355869642884) (lf 1116976278525526040) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 112157300195392) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 1130507971215212582) (lf 1941733) (lf 1941733))) (node (node (lf 900803498022609028) (lf 9060220968) (lf 909809595080851478) (lf 900803498022609028)) (node (lf 3288719403) (lf 1117019159478976552) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 9371972922318135263308) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 1130512371275055172) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 1144016568994218042) (lf 101166479114282) (lf 14161191059)) (node (lf 34638576050203) (lf 13690830912) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 1130525561388253192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 828747002958528520) (lf 3187075) (lf 3187075))) (node (node (lf 981886983952621706) (lf 10200875032) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 112713432342723) (lf 918834384642506806) (lf 112713432342723) (lf 112713432342723)) (node (lf 1876069) (lf 1130494776001740822) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7231790286609372577804) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3424633) (lf 1071957876316946452) (lf 1597579)) (node (lf 26940786663461) (lf 13422362664) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758931085) (lf 1117018059967332416) (lf 13758931085) (lf 13758931085)) (node (lf 17114718415) (lf 1130507971483648042) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017446539126980612) (lf 1026915282369413164) (lf 7453376403172240179226) (lf 81000834017446539126980612)) (node (lf 11215908654132681310224) (lf 136350985551916) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 2023647) (lf 9371981940512506298464) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 1130534361642156102) (lf 2056315) (lf 2056315))) (node (node (lf 116558434312324) (lf 139646432968711) (lf 909831590682116158) (lf 116558434312324)) (node (lf 9224218816401005428890) (lf 136352864600136) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820749) (lf 1130496974353940492) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 828753600028393480) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 109961363914776) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 9371972910223507357750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365607) (lf 137998776467478) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162439) (lf 6125012663782550487052) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 6493992586751244533782) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 1144016568389681192) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 8486457146985404858440) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 1130511270421233712) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 15033171979) (lf 909828290805055524) (lf 1187979)) (node (lf 65425170161703) (lf 918828889097732140) (lf 65425170161703) (lf 65425170161703)) (node (lf 1843401) (lf 138001460928574) (lf 1843401) (lf 1843401)) (node (lf 2105581) (lf 6272523563778688778248) (lf 2105581) (lf 2105581))) (node (node (lf 10671546515) (lf 1026932874287022156) (lf 8191246189211708604484) (lf 10671546515)) (node (lf 140200551866527) (lf 139652204838996) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658228184424664121374) (lf 1130534357749841932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195163) (lf 7010555456314998652936) (lf 3195163) (lf 3195163))) (node (node (lf 4362280977) (lf 900803493190172696) (lf 4362280977) (lf 4362280977)) (node (lf 57729259987013) (lf 8265042167208377647162) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 1130514567479771162) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 7305703363693911605260) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122439) (lf 900803497686532120) (lf 792716004769005590) (lf 1122439)) (node (lf 97318390292645) (lf 1035940071326973992) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843401) (lf 8043735291414593568844) (lf 1843401) (lf 1843401)) (node (lf 2007157) (lf 134705074077790) (lf 2007157) (lf 2007157))) (node (node (lf 401425) (lf 1035927979182309430) (lf 891813892429758502) (lf 401425)) (node (lf 135802505322647) (lf 123157516910646) (lf 135802505322647) (lf 135802505322647)) (node (lf 52233044189211) (lf 1130494775062216712) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529086) (lf 7453151213295266594824) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268876937) (lf 1035951068658057312) (lf 10268876937) (lf 10268876937)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1130507970007253012) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 882780300735184904) (lf 3162411) (lf 3162411))) (node (node (lf 15235080355) (lf 8486421091800106762264) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 1035930175990972474) (lf 58829174317131) (lf 58829174317131)) (node (lf 59930564976683) (lf 1103490771363348516) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440993) (lf 6124994653782087483412) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260783) (lf 828753600833699860) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 94562295316520) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458639373) (lf 1026937269984591936) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 1130512369261789222) (lf 15906676909) (lf 15906676909))) (node (node (lf 352267) (lf 123154631229480) (lf 7305649328194964455450) (lf 352267)) (node (lf 3154468903) (lf 1144050653250650152) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 9372062994310682837068) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783927) (lf 107759992111172) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013756563) (lf 112159514787904) (lf 8781541985277836836906) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 15301640256) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956933029675162) (lf 1130534357481406472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 6125057697579801018376) (lf 3260675) (lf 3260675))) (node (node (lf 221197) (lf 1026904284635398168) (lf 221197) (lf 221197)) (node (lf 125908377182403) (lf 100062672191542) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 134702523662358) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211583) (lf 666609717644263436) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7453376399873705295892) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 15033172008) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 139646433312832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958065) (lf 1130512369530224682) (lf 1958065) (lf 1958065))) (node (node (lf 774698310208405636) (lf 12483387450) (lf 8781397866791225835556) (lf 774698310208405636)) (node (lf 3959873587) (lf 8043618180232095678508) (lf 3959873587) (lf 3959873587)) (node (lf 2023575) (lf 1035953265735155812) (lf 2023575) (lf 2023575)) (node (lf 1007675) (lf 1103512764146368586) (lf 1007675) (lf 1007675))) (node (node (lf 84022336846697872777953286) (lf 918844284206678088) (lf 909834889216999492) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 1103486371706159116) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 7453232278088559411208) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 9372062982216054931510) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 1130493676758532122) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 7231817308207136849932) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 83571943604235) (lf 8781388851895389683734) (lf 10000375941)) (node (lf 94569476931722) (lf 125351036977192) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714439) (lf 8265123239698251857992) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 1103503966308384816) (lf 2007219) (lf 2007219))) (node (node (lf 1302667) (lf 15435874315) (lf 882795693897973796) (lf 1302667)) (node (lf 105015777091763) (lf 954857686116761644) (lf 105015777091763) (lf 105015777091763)) (node (lf 1646745) (lf 138004682154094) (lf 1646745) (lf 1646745)) (node (lf 2007261) (lf 7231754255613330292744) (lf 2007261) (lf 2007261))) (node (node (lf 1253401) (lf 1008922874092453972) (lf 1071964470836527172) (lf 1253401)) (node (lf 139650796044446) (lf 136354072559706) (lf 139650796044446) (lf 139650796044446)) (node (lf 17114603743) (lf 1130488178797658132) (lf 17114603743) (lf 17114603743)) (node (lf 3490077) (lf 855785093397463048) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 83569997774872) (lf 1335331) (lf 1335331)) (node (lf 1477237857281687560) (lf 918836585679126586) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 66527500755017) (lf 1130534358689366042) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539285) (lf 999900281742016524) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 1026904286984699928) (lf 101165136936982) (lf 1122313)) (node (lf 103915460059277) (lf 1035944469373550632) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008919579920498832) (lf 9150539935839179931724) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2040053) (lf 138004682702958) (lf 2040053) (lf 2040053))) (node (node (lf 11879456905) (lf 102258876825607) (lf 1071957877524906022) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 136351656640566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1130500272620437512) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388927) (lf 6124994647185017716744) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269787) (lf 1035953267949748324) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 139654620758136) (lf 14161600707) (lf 14161600707)) (node (lf 1843421) (lf 1130514567077117972) (lf 1843421) (lf 1843421)) (node (lf 3309867) (lf 8781541966586139164680) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 9371900836136794882072) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 918844280247222336) (lf 58829979607107) (lf 58829979607107)) (node (lf 58830516477995) (lf 1103503965503078436) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391845) (lf 7305586274501646270484) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 7305676346494193844244) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 1008900880973791272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939107644646129676) (lf 1117012562409111616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076833871) (lf 134701315325990) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1400971) (lf 136348502523944) (lf 7305676349792728727578) (lf 1400971)) (node (lf 7449468967) (lf 109962706092076) (lf 7449468967) (lf 7449468967)) (node (lf 14832804037) (lf 9150593986731289870426) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 1103492972668338246) (lf 2039929) (lf 2039929))) (node (node (lf 5704458261) (lf 123154362794048) (lf 101166881767472) (lf 5704458261)) (node (lf 103916399583387) (lf 17046683712) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 1103464381473275916) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 7010501413119470108680) (lf 3449251) (lf 3449251))) (node (node (lf 1279072873453092876) (lf 774702703086764056) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125907571875973) (lf 7822320307239519846454) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820260004) (lf 1103489670912180246) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 6272568601973985820684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 909808495569223700) (lf 2483101701)) (node (lf 57727112224777) (lf 16643981352) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 8265060189303468556360) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 138000118644778) (lf 1007735) (lf 1007735))) (node (node (lf 918828891447050372) (lf 13422878792) (lf 765702103586127908) (lf 918828891447050372)) (node (lf 12282388627) (lf 1008900880973955116) (lf 12282388627) (lf 12282388627)) (node (lf 16577716423) (lf 1144040757645885542) (lf 16577716423) (lf 16577716423)) (node (lf 1007725) (lf 1130534363252768862) (lf 1007725) (lf 1007725))) (node (node (lf 10256632915856606773254) (lf 1008916276754251848) (lf 909835988728627270) (lf 10256632915856606773254)) (node (lf 69823350956087) (lf 136353133035596) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 1103490769752735756) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 6494019600652427411464) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 1008908577555349562) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941351) (lf 1130500273828397082) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244363) (lf 828752500785184780) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 83572212170776) (lf 8781397859094644441110) (lf 13221666949)) (node (lf 1417261) (lf 918844280247222312) (lf 1417261) (lf 1417261)) (node (lf 15101190345) (lf 8486511190180933402696) (lf 15101190345) (lf 15101190345)) (node (lf 2023603) (lf 1130534360165761072) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 16644137080) (lf 1071946878650482724) (lf 1695903)) (node (lf 105015777091735) (lf 1026915280154820652) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711852233) (lf 1130484879457419272) (lf 16711852233) (lf 16711852233)) (node (lf 1810621) (lf 630578721601978376) (lf 1810621) (lf 1810621))) (node (node (lf 1677893641) (lf 1035947770123173978) (lf 999907975907491910) (lf 1677893641)) (node (lf 175926223028272) (lf 15033253984) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 1130494775867523092) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 999900281473581064) (lf 3178789) (lf 3178789))) (node (node (lf 3422904355) (lf 7822320290746845429784) (lf 3422904355) (lf 3422904355)) (node (lf 13490512009) (lf 981886980462428218) (lf 13490512009) (lf 13490512009)) (node (lf 66527500738601) (lf 1130496975964553252) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490139) (lf 7305793435686459179020) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605864921497911300) (lf 1143997877296545816) (lf 7305793441184017317910) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 1144034160575987752) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 981896876067078220) (lf 1745107) (lf 1745107)) (node (lf 8523817079) (lf 1130512370872401982) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 918836587893719098) (lf 891803992664358950) (lf 1543675923)) (node (lf 12416630936) (lf 112162668904506) (lf 12416630936) (lf 12416630936)) (node (lf 104576584825608357357895706) (lf 1130507969201946632) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099733975230) (lf 7231799291609604079624) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 50031738740763) (lf 126453166194790) (lf 50031738740763) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 8043618185729653817398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 137998642249748) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 5534689831825006821388) (lf 3211569) (lf 3211569))) (node (node (lf 88255274378863047984037892) (lf 8412724187497681911832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1026930672914726976) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288167125515646877738) (lf 1103512761596231716) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539301) (lf 6125012668180596998164) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 7305604288900155785236) (lf 548869)) (node (lf 1026915284114751620) (lf 8486529178191163850776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982156300426) (lf 954875276826345536) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693645) (lf 1130500274633703462) (lf 7315693645) (lf 7315693645))) (node (node (lf 900799099506311300) (lf 100064886702120) (lf 891795196571336726) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 1035953265466703912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 9371954907919625748556) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 138001460822078) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 1035930178205564986) (lf 7453277332776530870314) (lf 10134659219)) (node (lf 16644513944) (lf 12483117114) (lf 16644513944) (lf 16644513944)) (node (lf 121510733439179) (lf 1103492968507588616) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249067233) (lf 6125012661583527231496) (lf 17249067233) (lf 17249067233))) (node (node (lf 120409073868947) (lf 139647305891946) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042086981) (lf 9150422830154240180278) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 1103472078725873686) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 6493920523659648335884) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3252619) (lf 891813891221798932) (lf 1597575)) (node (lf 1035927981061849222) (lf 12214255656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980237) (lf 1117015860944044096) (lf 13758980237) (lf 13758980237)) (node (lf 13503584176538181550126) (lf 1130500274902138922) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5167521805) (lf 837764098019508268) (lf 7453340374375221149722) (lf 5167521805)) (node (lf 91880723694654925561987088) (lf 125355869110316) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728711) (lf 8486529217773582450784) (lf 1728711) (lf 1728711)) (node (lf 16712130745) (lf 134703462809670) (lf 16712130745) (lf 16712130745))) (node (node (lf 116558434312338) (lf 9060565056) (lf 8781541988576371720240) (lf 116558434312338)) (node (lf 9224227824150620029098) (lf 125357748158536) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321749) (lf 1103473177566429196) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 8781388844198808289288) (lf 3227913) (lf 3227913))) (node (node (lf 778271) (lf 100065759117336) (lf 778271) (lf 778271)) (node (lf 8412670172896167502018) (lf 8486484158687564480566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616135) (lf 1103503964563554326) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 675616916899020812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 7305604289999667413014) (lf 2483200005)) (node (lf 58827831861283) (lf 1116992771199516712) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695943) (lf 8043735289215570313288) (lf 1695943) (lf 1695943)) (node (lf 811091) (lf 1103486374122078256) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 14630871130) (lf 792723701350400036) (lf 647199)) (node (lf 34638307680295) (lf 8265060173910305767468) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745097) (lf 137999850315814) (lf 1745097) (lf 1745097)) (node (lf 2056413) (lf 5682227753418909384712) (lf 2056413) (lf 2056413))) (node (node (lf 10671562903) (lf 954875280248963148) (lf 130854232637544) (lf 10671562903)) (node (lf 96114251522628260181950494) (lf 126458065109076) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451407) (lf 134699570495500) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293463) (lf 7453250292487068925960) (lf 3293463) (lf 3293463))) (node (node (lf 794649) (lf 837753097870065688) (lf 794649) (lf 794649)) (node (lf 15503843527) (lf 7527172404258653405242) (lf 15503843527) (lf 15503843527)) (node (lf 1071983720075411622) (lf 1130511268944838682) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457357) (lf 747674510937079820) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 10201686040) (lf 8781415873493153955862) (lf 188423)) (node (lf 59926672416805) (lf 1144024264971190312) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843405) (lf 9371981927318366765128) (lf 1843405) (lf 1843405)) (node (lf 1859763) (lf 134703463465030) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 100059853537291) (lf 792724800862027814) (lf 3288473613)) (node (lf 105015642841239) (lf 12214337590) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867118911640) (lf 1103472077786349576) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 69826975096895) (lf 7010429355525432049672) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10268893321) (lf 1144034161180262490) (lf 10268893321) (lf 10268893321)) (node (lf 5570650179) (lf 136354743648356) (lf 5570650179) (lf 5570650179)) (node (lf 17114587343) (lf 134702523645972) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 8191210127429340741640) (lf 3260711) (lf 3260711))) (node (node (lf 15235063971) (lf 9371846792941266337816) (lf 15235063971) (lf 15235063971)) (node (lf 1646729) (lf 8486529196882861523002) (lf 1646729) (lf 1646729)) (node (lf 61030211084331) (lf 1130507971080994852) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342687) (lf 1071933684510949388) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3162479) (lf 6493992585651732906004) (lf 286739)) (node (lf 1368103) (lf 1143997876692402200) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 1117004865827602496) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941709) (lf 1103489671985922086) (lf 1941709) (lf 1941709))) (node (node (lf 1138699) (lf 9328656424) (lf 8781559988681230073878) (lf 1138699)) (node (lf 3288719399) (lf 1144040757645852712) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1035940071595622476) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1130514570298343492) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 1144016569262653498) (lf 7453340383171314171946) (lf 10403111059)) (node (lf 32439015923739) (lf 14227767360) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 134699302060040) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 7010456377123196321800) (lf 3195139) (lf 3195139))) (node (node (lf 981886983751221386) (lf 83567179005976) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907571876035) (lf 981884780365217846) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 1103475377260806166) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 7305577262904345001996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3449251) (lf 855765300040679444) (lf 1335443)) (node (lf 22542605918217) (lf 13690830888) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738445) (lf 1144039658134208576) (lf 14832738445) (lf 14832738445)) (node (lf 139654017630414) (lf 1103489672254357546) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 95117487743109) (lf 1035922481624170540) (lf 6494001601647080685604) (lf 95117487743109)) (node (lf 11879686289) (lf 139649520484396) (lf 11879686289) (lf 11879686289)) (node (lf 1826967) (lf 1117015860944126048) (lf 1826967) (lf 1826967)) (node (lf 1040507) (lf 1130525565817438282) (lf 1040507) (lf 1040507))) (node (node (lf 1237015) (lf 139647037456448) (lf 104465953521726) (lf 1237015)) (node (lf 9224227823600260169882) (lf 139651399532616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761941) (lf 1103478675124649996) (lf 761941) (lf 761941)) (node (lf 3195149) (lf 7010510420318724866056) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 112160387203096) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 1035927976967716918) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65428391780391) (lf 1103512760656707606) (lf 65428391780391) (lf 65428391780391)) (node (lf 3211591) (lf 6272586616372495335436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 828752501456273430) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 109955995140136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 954873079279550536) (lf 14966972619) (lf 14966972619)) (node (lf 2056437) (lf 1103490772168654896) (lf 2056437) (lf 2056437))) (node (node (lf 1187975) (lf 15033524320) (lf 101166076461092) (lf 1187975)) (node (lf 65425170161687) (lf 9150503889449974857772) (lf 65425170161687) (lf 65425170161687)) (node (lf 2040033) (lf 138002266234954) (lf 2040033) (lf 2040033)) (node (lf 2105565) (lf 6493884492663606050824) (lf 2105565) (lf 2105565))) (node (node (lf 12282159251) (lf 1035940073810214988) (lf 8781541999571487998020) (lf 12282159251)) (node (lf 140200551833759) (lf 123159932829786) (lf 140200551833759) (lf 140200551833759)) (node (lf 12913288357382577569822) (lf 1103464382010146836) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244315) (lf 7231916385199915925512) (lf 3244315) (lf 3244315))) (node (node (lf 6510092313) (lf 918817891968090136) (lf 6510092313) (lf 6510092313)) (node (lf 40136939708425) (lf 8412616119798322495546) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 1130525562596212762) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424597) (lf 792710507210866700) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 918817895927611416) (lf 855785094336987158) (lf 1237127)) (node (lf 97318390292621) (lf 112157300195368) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101141137) (lf 8265096220299510841420) (lf 15101141137) (lf 15101141137)) (node (lf 991349) (lf 138003608961118) (lf 991349) (lf 991349))) (node (node (lf 9731940489) (lf 100064887128118) (lf 909828290939273254) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 125356540198966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398212635) (lf 1103475376321282056) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902398014) (lf 8191020976244990836744) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393365) (lf 1117015861950873696) (lf 12416393365) (lf 12416393365)) (node (lf 14161584323) (lf 139653412798566) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818524) (lf 1103489670777962516) (lf 193520556818524) (lf 193520556818524)) (node (lf 3195179) (lf 8781532959386884407304) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 918817893981454360) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 9371981919621785370682) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076801099) (lf 1130512369127571492) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490145) (lf 6272568606372032331796) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 7305658332095684329492) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 918828887084204072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551661581) (lf 116555346772032) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 1103492970520854566) (lf 15906480301) (lf 15906480301))) (node (node (lf 614411) (lf 126452897726504) (lf 828753601236353050) (lf 614411)) (node (lf 4228243499) (lf 100067101294636) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509764628) (lf 9150611997831264501844) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023655) (lf 134703328591940) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 116557561364544) (lf 855785096081817648) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 15435874368) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956933029609626) (lf 666609718516678668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 6272631650169745866760) (lf 3285391) (lf 3285391))) (node (node (lf 761883) (lf 1035911484024356888) (lf 761883) (lf 761883)) (node (lf 117111747322053) (lf 1116992771199598646) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304034852) (lf 138001058545686) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3244351) (lf 8781316788803793485836) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 3187075) (lf 8191246162823429537812) (lf 1089541)) (node (lf 57727112241161) (lf 15301640232) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1144050653250650176) (lf 1695823) (lf 1695823)) (node (lf 1941681) (lf 1130514568553513002) (lf 1941681) (lf 1941681))) (node (node (lf 918813498284261508) (lf 1105984) (lf 6494019616045590200356) (lf 918813498284261508)) (node (lf 3959840803) (lf 8264979109117012951084) (lf 3959840803) (lf 3959840803)) (node (lf 14967005383) (lf 9371981942711529554020) (lf 14967005383) (lf 14967005383)) (node (lf 2089211) (lf 1130534361910591562) (lf 2089211) (lf 2089211))) (node (node (lf 10256524826167014998022) (lf 954873081225707592) (lf 999906881764573252) (lf 10256524826167014998022)) (node (lf 35738356244535) (lf 125358016593996) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 1130507969470382092) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 8191102041038283653128) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 125354526933016) (lf 12819095707) (lf 12819095707)) (node (lf 12027628456416746422278) (lf 900822184887844922) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526567) (lf 1130494776270176282) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 7305604284502109274124) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 112159246352395) (lf 6494001593950499291158) (lf 11074117765)) (node (lf 102266125508746) (lf 126450682822696) (lf 102266125508746) (lf 102266125508746)) (node (lf 16040845519) (lf 8412697192288196706376) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 1130525564072607792) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 15436177510) (lf 7453376408669798318116) (lf 1695883)) (node (lf 101717107957927) (lf 8486511174787770613804) (lf 101717107957927) (lf 101717107957927)) (node (lf 2039961) (lf 1103458883646619656) (lf 2039961) (lf 2039961)) (node (lf 2007229) (lf 7305541231908302716936) (lf 2007229) (lf 2007229))) (node (node (lf 1677910037) (lf 1026937272333533268) (lf 8191264204709729747014) (lf 1677910037)) (node (lf 139650796011678) (lf 139652607492186) (lf 139650796011678) (lf 139650796011678)) (node (lf 15101321375) (lf 1103472078591655956) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 882806691161735176) (lf 3522845) (lf 3522845))) (node (node (lf 2617548835) (lf 1116976278525181976) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 8265096210403906191418) (lf 13490512069) (lf 13490512069)) (node (lf 66527500754985) (lf 1103473179177041956) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359067) (lf 101164465848332) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926082057) (lf 1035911486239457304) (lf 1071957876451164182) (lf 40134926082057)) (node (lf 103915728511141) (lf 1035947767908483112) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 9371900864724097204300) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 1103489673596534846) (lf 2007269) (lf 2007269))) (node (node (lf 1187977) (lf 102258876825611) (lf 7305793449980110340134) (lf 1187977)) (node (lf 9076653869361651826838) (lf 139650191573046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 134702523547656) (lf 50033349713947) (lf 50033349713947)) (node (lf 140203773386943) (lf 6272568599774962565128) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3959644179) (lf 1117018061242564708) (lf 3959644179) (lf 3959644179)) (node (lf 15235342531) (lf 837769590544482358) (lf 15235342531) (lf 15235342531)) (node (lf 2105569) (lf 1103503964429336596) (lf 2105569) (lf 2105569)) (node (lf 3326251) (lf 8191264170624869285896) (lf 3326251) (lf 3326251))) (node (node (lf 55528088969251) (lf 981868288764755992) (lf 55528088969251) (lf 55528088969251)) (node (lf 99739700883462732043010058) (lf 954873077803057216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176133265261609034) (lf 1130525563267301412) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424613) (lf 7453160227091591118868) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 765693307493105684) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1035922479140667432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285601103884) (lf 1144034160575987776) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826438324303) (lf 137999850209318) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1663115) (lf 136348770959400) (lf 855785094605422618) (lf 1663115)) (node (lf 7449600047) (lf 112161729380396) (lf 7449600047) (lf 7449600047)) (node (lf 14832803989) (lf 9371954915616207143002) (lf 14832803989) (lf 14832803989)) (node (lf 1693419988264583272) (lf 1130514570432561222) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108257235091) (lf 125353386082368) (lf 7305793455477668479024) (lf 117108257235091)) (node (lf 105015911276715) (lf 112163608428616) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321755) (lf 1130485979237498892) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 7231862342004387381256) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 7822194189957278826520) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 8265042165009354391606) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 1130511268676403222) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375425) (lf 6493929530858903093260) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 999880488116797460) (lf 4630585349)) (node (lf 57727649128457) (lf 17046683688) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 8412634141893413404744) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 1103512761998884906) (lf 974947) (lf 974947))) (node (node (lf 139271) (lf 13422911560) (lf 828759099465662500) (lf 139271)) (node (lf 12550824099) (lf 7527172396562072010796) (lf 12550824099) (lf 12550824099)) (node (lf 14966907031) (lf 137998105485324) (lf 14966907031) (lf 14966907031)) (node (lf 893021) (lf 134706147213416) (lf 893021) (lf 893021))) (node (node (lf 87421443301523) (lf 1026930675263766600) (lf 108864000032838) (lf 87421443301523)) (node (lf 69823216705591) (lf 139651667968076) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008927827197329612) (lf 1130512367516958732) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3162391) (lf 828755799051681800) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 139648178307096) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 1026922976333267002) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 134702523695130) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260747) (lf 738667311682322444) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221798021) (lf 774702707851493400) (lf 6494019608349008805910) (lf 13221798021)) (node (lf 26941055131685) (lf 954873077803057192) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695945) (lf 8486529204579442917448) (lf 1695945) (lf 1695945)) (node (lf 2056419) (lf 134702926594110) (lf 2056419) (lf 2056419))) (node (node (lf 927828394321723526) (lf 17046790270) (lf 828755801064947750) (lf 927828394321723526)) (node (lf 101717107859607) (lf 9371972904725949218860) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295834777) (lf 1103464381204840456) (lf 14295834777) (lf 14295834777)) (node (lf 9445858999802391134396) (lf 5682263782215928414216) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 84122774184073) (lf 1035947770391609434) (lf 8781650087062056714310) (lf 84122774184073)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 17114587355) (lf 1103475377126588436) (lf 17114587355) (lf 17114587355)) (node (lf 3195173) (lf 101164197412872) (lf 3195173) (lf 3195173))) (node (node (lf 6644129827) (lf 8043681219631762702360) (lf 6644129827) (lf 6644129827)) (node (lf 13490512009) (lf 9371927876426256826426) (lf 13490512009) (lf 13490512009)) (node (lf 57731139051561) (lf 1103478676735262756) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211615) (lf 882782499758440460) (lf 3211615) (lf 3211615)))) (node (node (node (lf 79791760605869319544422404) (lf 94567328481320) (lf 7453367393773962166294) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 1026943867054456872) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 9150566957436944203852) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 1130514569895690302) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 981886982408585274) (lf 8781541983078813581350) (lf 1812111379)) (node (lf 16644513974) (lf 119859250413626) (lf 16644513974) (lf 16644513974)) (node (lf 104576584816600607743361050) (lf 1103489669972656136) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445881521099197104318) (lf 7305586267904576503816) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 85232590957989897410068490) (lf 1117019160485757030) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 8264979114614571089974) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 1103512760522489876) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 5682263784414951669772) (lf 3244337) (lf 3244337))) (node (node (lf 125905692565667) (lf 8486511163792654336024) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 1035937872303685696) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 1130534359360454692) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 6272586620770541846548) (lf 3457383) (lf 3457383)))))))
set_option maxRecDepth 524288 in
private def p41648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc3898743027949f6065873b055649ee38c8782a4f349e46e781b11b0949e60d481ad1b5149de00383b8a4e7024c04a8db8a4db078402b82029bd71aec35b8deb06a9499e30d8aa8a4cb20dc39f4deba4ca1b24362809924c60a0c038925701a2067c0df81bb036e499c04a829924e649b411182db1bd649d602680b4a4e701c46f08d891b6a37dc0768443249205540ab815b1ab233a402a8082a4db495c04c926324ca499c14c8095036e06ec0df819f01a21b2436282830d7249b46de8d931cae110c9388cf5009a02e42138e530be613d453c524980ce4922938c067007a03a40ad921380f2032c9098722a4db495c04c926324ca499c0dd81bf033e01c412f926901da0a6404a926d0ef61c34399926f9b2e39bc0338443019549b614c82a8a4d701c4934c2db0445499e038822305b638aa932c01d24c91d4640b8750a4cb1b24362809924c60a0c92880b49bd7391411c8cf8944b37ac67483cf1bdd287e35b8a21144a186c50f52638d7607a412d52578e2e22ac73a521d83b2025421684271d363adc02583630029479e2d283be91571aec35b82db06a51c5e8f38dff1c461c5c1188ec08e2f487471186bb0d6e499472e871706aa22ac92b826f1c820a5404a80690d761adc0df8ebd2416032c39b87130eca498a38bce231156495c9328e5d04de390414a91e71bfe075c92886bb0d6e03a468a804d245e06ec0db8db11baa04041a9806d00d20b1410b876701061c5c0aa8745026949968f38dff1c46075c92b809911561b2436286bb05420a0c12d802f24823754049926501da48f2932c6bb24ae026412d802524a210dc90580df037e3af291ec28f00d21aec35b80cb0e6e1c4c1a98765058a085a8f3d25724a222ac35d86b704e609e402b8e411cba0254146922f01b2067c0df81bb036e3af46d88dd52416019c07680cb0e6e1c4c3b291e71c4648f4931d21b058a0d4a91ec2331a2a020c0aa923ca42348443b151e780e207848f38222a4c306a409a525f8e1a1cfc09b525d906e1d8a92dc06d0105495e6a6922f036e495a92cc8390e99495e0ca8dd4a4ab1b2436292538d760a1c145924d813a4932928c6bb0d6e47e2927c28b249b078c12d524b906e1eb2922c0cb0e9a490e41c8734915722ac73a523d8202019c922520fa41e065404c8d4ca40f198c32b806f00e20bd490348ab8d761adc4558e5d06aa480606882b0915748d472088ab04be37fc1308d4d00ae026414686bb0d7248749218d15016a0344900818d058a0b7416d8dd51b62388c08081db2479492608092478196491639b87130e8604da921c057013203bc05a5241836e47a291fc057016948f6034815b046604d410b923b8e8a205c3b35239826a01e4915c73f242320dc39148aba45e48ac35c88ab01a206dc90852379096207a91ac6bb2467027412b5231884e101a8ccc09f233148be35d86b706a948b638c8768a4571ae43308657037e06ec0db8ebd1baa13d475b9229a362130a913c0ed019548960268082900b20fc40252198ed2032c38c873a841b1aec35c9218840b081400e820ca4471aec35b82dd06a5488635d86b9243f026c0c6521d833e1aec35c81a1034637546d8809b2431486e0ed8216a433043c0c85217854e4856065877b242720dc39952119baa483e0c981951b023534906c0550169482e35c843f0876482675691b11d6d481e35d86b701b20d62902d1fd1bfd480e35c86b7144a286c4c5854509a22872900c6bb0d6e03441ac51ff80e247f60f08222811301b404451fb894204a28fcc0d106a947de33e86ed23eb45bc34f51f3803e47c60198202a3df014c8c451ed8d0647ae376872190921c8441dc83b0d8147a635d86b9013606428b8c67d22e1479e16d8e74a3cb1aec35b83528f171c1431486fa8e3f1c7c3c551e383d607b433551e182920bd28efc67f0baa1a7a8eec67d23ad472e8e5878c8e3b20b438e87a306b9476e8cd80348f3f1c843cf51d98d0a1bba3c2c84b0f09475e35786eea3ab19bc35151d38a6e1b7a8e8c60f0dbd208e411864a8f9f20bc3e751cf8d6e1a2437d51cd8f961f5e42587d6a397212c41451c98cd6471e01780310b1547160f88254a38715bc416882f0fd9470638186aaa37f1a1419e82d0a37b006c01883a8a377469c8dcc09d03c60952129c1e304e2094a8dbc4bf096e04628dac06d01ea020a8d9c10b024546461b99190a363027c2268373081546be5348c750bba31c28d6c123005e08228d5c2a923531d8c41b877a865b1aec198832ca34f1aec19651a580e61a5c1e451a38f66468640b8744a33f035c06d8034a33b1b043fb882f1081466e0f281e70cd54666227840aa32f115c06f51958d6e1aec5f8519380da03d40435191813e1134201518f9a1213d46865183813e0db48c1518d888e462e03983d706d60f228c4c06d01ee0f8c043518780da111c1ee83c8a30b01b407b83e30109460e210844508054606360835d107a20fc3d0517f8a461acc1f8860322fb13e436087d722f7212c41d51798cde1a842c9917790561fd641f87f4a2eb14ec36f51738d66148c1f884fea2c716fc8b1446f8a3e13ea22ec45d08de037a8b8c6a10dda45be414916d909621228b5c117031545a6332865b044617228b3c66f0d021a8a241c481090600d28b2c6b5056a0cdc188516383d208aa34fc66f0d3d) (q (ReplayFast.packedGroup 6 0x63a948c8170e71465606880d925211e363c6879f17651e363c691e52642370c35c86bb121639849948d6d031a1ae435d8bdd232a06e4741854502ae2f8c26889c8a6531ae435d8bdd232a04248f481b91d0615145f1816f099e0c0a8dfc67d0d411e363c68b188fb320fc3ec47918d6e2dca3c6c6b70d760d4c5798b730d5a0ad41898791105e1e2451d878d237e08d474349f78d721adc50789f70a8a133c50053278542186431d5325905e20b2991c73b01954c866e1820d1b354c7e337867d0d4611e4290882b09261f3641f87cca63b102c73f531b84b638b23cfc6bb0f3e4c6c8ca4bb38d761e7c5e04b959b6e370c33186570d76361417c82cb170a1e7e35b879f066e0cfc61a479f8d6e2ecc19d8b948f1b49041ae879f0f194c6e19e8b84a633486c19e82aca62f39fc21e8e88a62b026c35d8256a6270f4c01f807ca623173c8bc420d836a0832987c09b261b1ae435d9308a617026c35c86bb007635b4984c109031d490615a833f0625287e21680b89093212c42491dc93170a8432f86572482495c6f5898b143d4ae66dc85f31b99262e15092411bd6262c70582351ce5490635b86bb24820d528c7d18f19c949064c586570d6e198406e81bb037e18bc96f92a29437112c06f4a19851a0a3c7014a1380ce33c471e8e3502b60f44040498b8542262c96e92231436284c9208a1923ca0b6c6c68db725ee33b40ad92b8a5ef013c4d052d5887e10ec96a4a19a446195c35b86bb0cc2286403882db06b208a40df92df8b7e130a920c6b70d7606dc9208359005e006c16d89a119da080c11c8dd8a47b03bc93a52038212490250dc2a113164b7435b922f01ba06dc0dd81bf143618ba8d5c1e10405286e0aa8a1b02d635648d5819519ca373c901920d847e374a8d5ccd91a8a480c11f8d489ab3034406a920c9437195c33084c30b7e286696f8db69337266c68d81931a45266e0cd81951aa9262e50d817114364c2497e92350d8e193c33089a10036013c028805324824c1c25180ed13162864939822d133528666ac81571b11266e91a91ab143204746b0498b931608b44cd49a180da03dc041499b8d76266c35c89a100a205ec6da4a1ba6124bf491a80ed1436006c920927325ee4c1c91e91ab04664ba402b805b19b2066c66e52f7a46a286c00d924124e64bf498486b70d76055497b4a1ba46a4bf498486b70d76286c985924102aa49cc97bc35501da4bdc0df92352356480c71c530b94364c2c983c06f03764c1a985d2351436490493992fd01da4c2491e92f723554ae635c86bb134205ec4cd523d99e23644119815b131546ae14780690d6e076c91e84370c5e16948d592a894374bf40769309051e083c03492350d721adc0178029006248bc06880dd0c5e102c2d281b7016a49cc10192e924a21ae450d8a21242a0fcc95c53098d721adc35d819f06b20b7490f9304a60f0b740a952f784664bda982c1a303423612981c135020203f46aa530184964bfe06592430edd1db641b876ca5fb0a8496552fb81de020a97cc06d01ee0f7404552f7846a344297ac6b923624b346d0803902b601e2979c6b91c6e46c471a52f183b616c410f52ef80d2486c10e85b11c694bb64138764a5d7040493f4a1f8b8a287a974c22d046633a2973c16501054b960c98d60a5c7209c39352e18d7234248d88d04a59301a411992c8a5bb488c96e52df8326357296ecdeb253e03b46c681a325b94a7e35d808f012602546db8e03036e4a7a96ecdeb1b1a4b3c92b92d705261aec35b8353058a49fa96dc067026d4b662f98e18a5af1ae421e844125ab38648d88e14a4ff019c93f52cf81f6040496752d390961e32968c5a90b623aa2967d2411b6d4b3635c809f2362101c2138d3ea5971b14361863aa59300ec03c52c79c3216c474f472f90721cba90ad21505514b1635c8db71b9a16c48d88dcaa2f7192c360917b103d1bbe39086eea58719bc39091dca58334fc25f8d44a46f164c32592370fe54afe079923ea57b20e43b75289a5121d9295dc06925514ae670c8d09255203ac8d552b78e6620dc39652b581ce09941545275813249d2918c44524611c6e21e84411d3d1c663db80cb0e361cf2386c7630ed21c3438c87230f6a49da959c73701951c4e06587330e6e1c3438987230f6249de93b807ca563209c3d852af8ed21f943da52ad80d201ac70a52ab83aa096a954c1db04314a9e72892a58b624a82918c0990d7248c2951c6bb0d6e198c32b82f506a54a861b283bea53f47a494ec02f04b54a6e35c843d08824a6672991b11ca14a162f9836509ea0ff2106c09b041939168d88ea29bd737ac92a923511563914715526f8e8604d2722d257115601c435d86b7012a39141a98355058a0bac068819f037e06dc6cb926f250a05540ab8083009e35a294bcdcb2362373294ac079000604d2949c72f10721df2722c8ab1c894a460278082a51f027c943c44501bd49a60ca8d30a4a334b40ca8db89bd701c46f581e124d237ac92b86bb0d6e4944917819f037e06ec0db8353058a4a1a945d28b01954a0e94180caa51b209c3a152878132498c9398e45250e015c038808302aa49be1498d971b82019c08080ed026a49bc945c7432513209c39b5287a4e6365c942ccf900ce0a4c0758dc124de056c08092838e72468409a528199f208fc739527f8196) (ReplayFast.packedGroup 6 0x37cc8d8840b1bde0d7c1b68a25076d4e2e9a493831bb94e269c09349058a4c2c0db819f01ba036406a86b9044600cc2058e7f1c6e025414b9271047a3aca9c0d349058a4c2c0ba86a3036e067c04b93810be638b414f9383270f37749389385847a38f29c1c0d923f94e0616280d900ca4e049c193850b4a4a8490285bf23fa37ba902c2c501b248129c2c0dd01b21adc115862f03c237fa9c1c09726924c2c0db819f01ba1adc9c2862f012e4d2403285a5254216fc73e93831c694e167448e4127070a5c938538181b20194111822903c21694950937f1bfe08f4760537f8b7e37bc11e8ea8a6fb08e411f8dfaa6e70f3c1dc530b841a06e46d49363036e366c4738d8d2692364414b80e9033e019404a80cb0e761f9440c8737104e1ec439988370e4605d435180dd01b2035435c930b24ee36c42f98da5081600cc9b393698b4a089293bc0dd00ca1adc31785bf0b4a36846d683d124ed4c2e106930b1b2608fc6d6530b841a06e46d49363036e366c4738d8d2692364414b80e9033e019404a80cb0e761f9440c80d9261636240f082250b4a4dbc9b3c6e90c4d4c2e106930aa67b102c018818ea61708f46d648e7841a035435c86bb2616239c9b393691a3d23de06a86bb2436085c9558d9091cf08340db930b1b360a6c07488f70cc6195c10782f900ca364c119835b11ce4dca985c0e9267a23dc0ba86a30372067c06e8065261608cc117937d1bc14c2e47b819f26160a6c0ad923980ca4a543f28769042e003c0029238a67b23dc0dc819f01aa019435d937f26160a6c074933d02b64a543f287692436085c9558e38a52b0194395874725294cf69bf930b053623dc0cf80dd00ca1adc99e88170e721d9c10b821d00161694065862f26f3110c905533d91ee4de2944d28904394c2e47b81b7033e019498580e902b64cf403c537f845e08dc07488f702ea1a8c0dc819f01ba01949ba937da6ba205c9bc537b8d721adc35d8ba906762df29bcc745033e4dde032815b02754dd66fd93471c794d8640b8798972b067c06a80650d721aec0ad8b95026923de0db88f705964d849b6c2371d0d23de0db820d00ca1adc35d8d9b01d20a6c9b6935f04660d6c9b988f7067e24c29b9c20d036e366c1ad81b91b524d8c0cf937181961ccc41b877b05594dbe31a8db0a6db08349b38d1f01aa1ae435d9369a6d2063a9b5c25d05614da61068109033635429b3c20d037236a49b181b71b360a6c074819f00ca4d9c0658733106e1c8c9878d510076057403c822f247e36229b3c095012236449b2d3511a3d4d8e35c843b087e36948d88da0a6c306dc03282cb261603a40ad80790e4620dc39f930c8f471e8c12d530d836e056c0cf8065261a35b407e8136a61b0354986535f9c920b2c6c9535d852a076c04a86b70e721d9c065821f0b4a1874317920b1d794d6e946874ea6b31e7c5e05243802a032c921870ea6af1f943ba4de18d7637849268e26a68f078c9a353558816394a9a9c1e3050d1ede3ce87b6a6a3026435d826f04ad4d3e20680b6a56f4adc065534d80ae09cc0f18202a697389c1868e48a693027493153478d7602741368258a68b07849355343832a34a29a0c1951a3d4cfe9718730a677040409a52df861a0922906c6b713ef1aec416c1b706a91e8e017818e8f23025412446a394761e343c889c925be01d44fb920d267619f433786a3105a20bc3d18b1906ba1aec19d8b06a67708fc1198e1f05b63a1c1ad8b18a37f19bc8df53358c56197c32b9330831b026c35c86bb056203440c6532981361ae435d9328a663111c2e152f786760d7296fc9c90f1a01d44fb920d05f62dc2906c20d0cc6195c0b9920305e5355696f862e972b03ec0c7478f907e1e3a4fbc9c9137608340ae815b261e35424e4c78d147627dc6de920d172a33941198dc11b6e0b6c16f8dc31b0a056c4e44b95a41a2e5497b8d54a41b28ec5ca8d5513ee36f4998920d19c94cc60b58dc093ef2e546aa89f700da013c07a816d010527de6728a3b13ee4cd43c682df1b8127de4fb933b02b636124fbc9f700ca1e3416286b70d760d5499880e9033e06ec6c2815b00f64cf639188370e7e04ea4fbcb951aaa28ec35b86bb00ee4cec1aa81bf1b9e37040b789f7060d4cee5ca8d550f1a198c32b8dc3139205bc0b182f293931adc35d89c8a66f016c0915331807200f46919303a47e36d25cacdc10f1a2e540d2930505ba370a5cad3371b7a046c6e0878d2662266c91f8db501e202640aa82c5267a370c5ca82df1b0a498c1588067260636e4939825d0e8a0a5c0ec881726752e569988dc1147636dc5ca822f02ca339299ed3371b7a046c6e0878d2662266c91f8db501e2055416282db05ba36dc6c282b100d2075c981825d04de1d146dc9273102e0a5499dc77304954ce611a8dd2a66f046c4cd80ed0f1a4cc46e08155058a28ec0b481711b0a4c146728067260608e4119873f1b6a36dc41b805705b607843bd8dc304060a441ad825d055548fe04c80f104f248fa998cdc1266236d408d933719ca01b402892fb13354cde3c686b70d762c1c5b98b1913760cec0ac8dc305ba361299acdb7266708dc6e949c9941e272419d89d4a6631e3451d86b70d762c1c5b98b191b820cec6e182db1b6e08c46e9532f879e371a350c6a1265b1b04415883f10794cae04193298036))) (q (ReplayFast.packedGroup 6 0x3a447b829b0ec620dc3bd8797055a4d7a3cbc1bd043603a41158d85012636340df8d9b0536067c03287690fca1cec0658765104e1e5c3b893911b22076c1868343049e187c9b75391845606f49a0cd8526a24d0247bc0930536067c06e80d50d721aec47b87690ec61d943f28837104e1cec3bd879701960d041868d9104b6095c019825d08160a9c6d28d93087a4dba9c0c25d04ad46a606e86b70c5e16948d4821ca6f717cc7165371853a01940759370a5bb0a3c06e86b70c5e169410c91a9a3520ab2967c3c9079601f2951c83f1042192a94fc7690fca1d1c09e525f8d6e1aec5248a41867629028f2c25d04912e3e35c86b70d764dec19b833d17bd0a8e35c86b70d762e3c60f833f1775086e15191e524be0a8c10d81bf1c364b5494f822b1b6e056c074819f00ca4cec3a28195102e34a439c93510196380c14c86351c45497e151821b259e056c074812f033e0374032865f0cae1adc70392a325ba18bc70f85c9047e497c0408079270a0f2c01b8039007638446948d5d085a0dac25083a8a6eb08cc11b8e5aa637016c985c16f0245086e10d91e5858a479239fc065045e00f403c42a385464c2c10d42a3a61608ac151815b01d2067c0328db71c1a4cec39f87431a52064c4138d5d0f2e356498d8e03052e4d761868340a61708ac151815b01d24c2c6db8e0d0e7e34a40c98d5d1ab24c6c1158db71c1a380c18686bb15f14cce11f8e1ea6370974032935104e6381c6ec8291047200f41538079261b4b8c3bf473f845606546db42a38d6e1aec15182c506a61cfc985c2cb143208ac6e1810102b603a40cf8065261601ec92fd25f0e454c2e06880d5006e00e401f8d3711ce39e26aac0d50d7607540ed931a943304bc11581c1143239e41e78ab9895639f250cc22b1b86034406a8193032a35b469b805511cf10b405b473f8d761adc15182c506a6056c7068337067a382c4e5822b1b6e064c0b78d5c8547056c074812f0456067c032821b1b6e024c99d873f0e8a20dc40b87230e72239c06582a31bb200f403c823d1c3d0a8e07480d101aa01941518079006e00e4694923f016a381c1398a18854708ac6db82a31c0e48fc9a148e781ba1ae4331865f0cae1adc96b92d51c46386c31781bf05f238349bd879f07e638648d885c88437056c074822b033e4c0c4738dbd043636d49a38db9052a4ccc91c421b82b603a4115819f01ba019435b822f03ae48e494a829d0fca37543b4821a91cf067c98188e702b603a4032809326761cfc3a28837102e1c8c39c8767157234c46aa8039045e01e2981c15b01d208cc1479238957301940ad819f26761d1440b87670e7e20dc39180e901ba1adc55c9303247201e414e8005007a37ec10dc21b0b4a18ba981c22f046e4dd2914c1951a5937ee72093471bfd2ae6032815b033e4cec3a288170ee61d9c39c809301d2037406886b703b60a54065821f0b4a0ac4317825d049609249ae861d061a06fc74448e782b603a40cf806511ce024c99d873f0e8a20dc40b87230e721d9c55c8233045e08dc6aa923f1bf535560cf80dd0d6e37840ed82950196087c94d85a5172b18bc72e4ab982b603a40cf80dd00ca1adc91c8079051e0a5414e8005007a378410d93510b4a18bc72048e782b603a4115819f11ce48e414782951b7a4d446dc48e7845608cc11793031b7908ae06a86b90d7606e4473822b2702386a115c1b9036e083406e80d50d921ae435b86c526922e546aa822b0876110c21f920b25e618bc2df8ea91cfa3a7c31a8407259a48c421082871ca21194746835b04c20f4c55c4d558d72195c3308095012e48a471b422ba69206e40db820d033e01941158e2d01d2355498580ca9aab4d2406e86570d6e198414f8d551c814c2e985815b261908ae985815b01d208ac98581b7033e037406c80d500ca1ae435d818f005e00c407d840b026a1d1440b87390f66032c14b8299044a39fc74485a50b7e4a8473e533d852e0a34724530d84564c2c0cf80650e6e209c3a1813a972b4d24115930b037206dc0cf80651d0638e40748095052e4c340658737104e1d0c5ca530d8372037406a86b90d764e5c99e8eae84574c2c47381b9036e067c06e80d901aa019435c82c5261a386c741934901d2056c71c8095052e4e0c6fb803d272249c403c8723106e1eb49cb8eaf2362102c751803306be0db41158e930b4a0f3c1dd539781ba1adc21c843d1d463af49cac5bf0c5d4e4698681b9058a239c70d93831bee08f475d538b8be63aba986c8e701aa1ae435d930d27034e043d18e02a703239c9c592d52616056c0db8e0d01d205d4351819f00ca025414b80cb0e661cdc41b88270e461ec49c08e190be6388c70f8079047e18d4703538b80764c3c6ae538580ca00fc1e9807aa703239c96a80dd01aa019435c91b1081638541af836d076e0f3c70852d58d724b52986c0dd01aa1ae435b86bb261a10ec221843f241618bc2df933d1d3d4c3698593810f66205c3a2930d271600f49c087ad106e1c8c9a4930b00ca4e44074815b270a01e29c9c29f1c814e469c087b1104e1cdc0cf806527214e2e9c087b1104e1cdc16281b7033e01949c1938b1bce4e4604a8297271f03a4065538da6921b0c362863b0b7e38d47288e7d052e03ac9c4c35b05594e0616280d927024e248fe8a2581ba035403280750d72) (q (ReplayFast.packedGroup 6 0x1ccc41b877b27123984940c2df270549de99e82911c591e5e06592150e6620dc3bd93891c5a097c6f3475d832e22ac0cb86b70a8206ec10d93490d760d4c162875d051a38aa3aec22b032e4d24939819f00ca032c3998737106e209c39187b10e8649dc0ad933b1b8118769a48e3d051a032c39988370ef64e2474388ab1ce5086e0cb822b00ea4df4940938305be0b6c0e041978456067c032861d0f2e06ec3ae821b1b6e383470d92d5012603a40658733106e1dec0cb8e0726664e220cbc635032d086e0cb861d01aa019435d821b26da03a49b186351cae0d6c96e81d503b6096c71c536d8eba037435b81970c5e1694115819f01aa019435c86bb26c64db4074929726de096c01981d50816367c04b8dcca6df49cc6dc81db1b3d4a5e35c843b087e4a5a9b6c09326c6086c3ae80dd0d6e065c31785a5033e035403286b90cbe195c35d80e90b920ecc8d8936d03aa003c00281db04b64bcc21d84f501961ccc39a87370e7220dc41c8827102e1c8c3a687650fc601e40bf821d067e071c2a6536d9b3e086421d8763106e18d43bd93891ca54d8e0cb8233046e18d472d421b8eba037435b81970c5e16943cb81bb0c3a086c0cf806526423554741809301d239149b68d9e9c8b1ae421d843f1cfe24c68d88e7c8ebb1e5c0dd821b0eba0a6c1478295264238b49b78e488ebb1e5c0dd822b1b6e383414b82911c06381c9a89342832f1e5c0dd81970dc71b8c14e829f1c191b8e711829b1d11065e074879703761874115819f01aa019435d81971c4637547448ebd2416024c0658733106e1c8c3ae86e31c82096c12b81d503c609746ff822f007a367c03e81fd0ba23b02371c22b1baa024c0cf80652416032c39a88390ede034418681db04920974907419781d21e5c0dd861d04561ae40cb8e1b1d06373c3718e39061a24c421e84411bc3391475749318dc638e40ed822b1b9e024c0cf80dd01aa019435c80cb0e6a1cdc41c88270ede1ec412785f31d5e46c42058ea306be0db42d893731d251b8e1158dcf0126067c06e80d901aa019435c86bb04b600cc0ea81e3081637dc757822f007a10f46cf80cb0b4a16c43998ea3106e4b3a0cbc0e90f2e06ec0cf80650d721adc2219363032e24c404980cb0e6e209c3d886e31bc2383470c8e070dd24e6a9b8c35b183d37869ce9371046608bc6f0539d8376035435c86b70d7607540eb8d5504b637843748e3727370d6c27a8c1ea6e3110c0cf80650126032c39b88270eca1ccc41b877b0376085c162937101aa1aec7168e4904ae097415453718dd24dc41ad939b171d4dc604984430d721adc60f9371273713d472949318f2e06ec221822b033e1adc6db8dc31b7a1ba4119835b12624dc20cbc79703764d8c221822b033e02540cb8db71b8636f4119835b26e14d8e22180e90456067c06e80d500ca1ae49b186a31b6e4e6c9398db92572032c2f991b108161cdc9628dcb06be0db44138dc70f624dca9cdc22b033e037406c80d500ca1aec12d9351268e00cc0ea8d231b6a024401c822f0196367c39985a50b6220dc6e592cf8e464b3a9b1c44301d2067c032809301961cdc41387b1032e1b8c39c88170fc61e5c0dd93910dd24d8c27a8e3726a24e660ca8d40a72338b49b7d35126cb065469b5363833e153a69dc6b90d6e38b471b86e909ea328a371c0dd01aa019435c86bb07d2102c019835f06da096c7188e030dc64bca0cbc44301d2067c032809301961ce440b87990e6e209c3d8873510721eec3b787970376037406a86b9032e46c4205835f06da48c49a18d3b032a34fa69dc0650b620ee41e78ccd832a34ea371c5b126e5065e0498443033e1ae435686b70d764d8c7068d55199a39fc27a85f317ba092c65283fb07fa0c3c3718196a6c71ae435686b70d761ba41868bdf068e2fc427a84f309da17c42f38e19199e4bd616682c722f548662f98bdc8f2f187410d822b033e035403286bb1b0a36346d4809311ee4d8c3cb8d9104b6078c6c4822f243236c414e92f51b3e03ac07193651b254bd62d48daca433086c1158d850c3a36a406a80dd0d761e5c6c8825b1b1a078c6c4822f26c623dc049819f00ca1adc31785a526de367c14792f49b3f486410c4797843618746d493631b1a23dc1158d850126067c06e80650d6e0a546cf8db10c5e16943cb82190ed21f9439d80cb26df03ac97ac6351b25367e10d8d8d052a18746d4936311ee08ac6c280931982067c03286b90d5a1adc35d8d9f1b4a13d42f98ca517ba1b8c18780e901961cd441c876f0f76092c1fd83fd032f182c1b38369032e45ea6cfc22b1b0a024c0cf80dd01aa019435c91b1081636841af836d0b62367c1e783b90f62209c39b938e8c3b086c0de8d8d0c3a1e5e11b8dac8c3b086c0de8d8d037e366c331865705f218741ad879f171e364c9b788f704563614049829b01d2067c06e80650f2e1da43f2873b0e56032c1f9844125ea36923cbc29b0d6e1aec10b8337067a293230ec21b037a363447b822b1b0a024c0df8d9b053603a4331865705f2067c06e80650d721adc3cb82190b4a18743178d931b6216c46d091b11b4a10f4065873510721dbc9c88d91061a17cc127461d91ee08ac6c2809301d2366c0cf806517664b746d8861d26e123de06a86bb03aa076c12d8d908f2f019410d81bd037e366c1158d851b1a) (ReplayFast.packedGroup 6 0x48248d88193032a35d46a0923f144a3562904c179033e04dc6d051e5832e08ac0e088ab02ee03747468e688687065c10d81770686239e35c863526f23a8c9cb877c8687065c9a481770eba06ec4738297061a08ac939819f00ca1ae406587350e7220e440b876f0f32287c1a18ea31d7a35e68d88193032a3abc6bc8d450be6356412e824c8687239c14b830d09ea38c437483430d6e1aec0c981c5139605a40b18d689c631ae490448e78d7239f474191b109ea39fa3aed2f309ea38e20bbc22b032e4d24939819f00ca287c90581771baa36e48f28299019505de4738a1f032e4d2435c86bb02ee1d745ee8e31037e38b474492810be639fa718d28526391d76942920b143e05e43ae81bf1c624dba9b9ce2d05323a22718c197269208ac0cf80dd01aa019435c81c124ae0a646c88e3909ea04dc71b87450816205c1af836d0f660edc1e78e30a50b239c9058a1f0456065c9a49273033e019409781bb055638b4744829901961cd441c87bb25024a1473f52818456065c9a492732416067c03288e7143e3a2471682990196037406c80d50d72102c940836d1cf105de0bb875d037e1d740dd931ca6df1d740dd81971156482c1158d97a69249cc0cf806501961cdc4138743026e365a3aec8e72416287c10d822b032e4d24939819f00ca38b47448299032606540658d6d1a6e1cd491f8d591072379c12e870f0ede1d729b6c6e90a9d289612e822b032e4d249398249049a07646ff85f3144947969058a1f032e08ac06e80d901aa1ae49b4840b25020db46e34ddd881a101a6b0cd911a3e36246ac8ccd83b2479209bc06502b604da473c22b032e4d24939920b033e019450f932f019633349b4936d1c6e49441b2873510721eec3878733106e1ea4391920b043608ac0cb934924e6034406a8065032648fc6b08ddd00aa00f447380b71c6210341e783f7071601f40bc81f700294db650f8ccd26d208ac0cb934924e6482c0cf8065265e032c39a88390ede0c349b7824904ba4db29b7ca1f032e0ecc06c81d50cbe195c2e18224a6db480410d536b80ca032c39b88270f621cd441c876f079e0d841dc85a5044a07549b58248a6d3065c9a4822b26c71a8c9aad2b91ba94cce2f983fc91cf034406a88e6a4a3065c9a4822b24a14cbe14b9392999b482c50f822b032e4d24939819f01ba036406a80650d72101c2058421246233347208e31053e4a040654ccda41608ac0cb934924e6067c06c8065052e032c9408ccd1b8d4c761d986570cc2130a940c737104e1ec41af803300ca0f3c9b483b8a4df06546a2526d858a088a905ca1f076608ac220861d1baa48c46f5c1951a99287e31a821b832e08ac0cf80dd00ca1adc10d8dbd143e39240dd81bf1bd6364c72b862f1d1a056c08085a51cb639441e8843f026e468c1de4a1f832e086c1158dbd01ba287c94d8e5d1d1a394421c8e53246249a250fc1972692086c7138297045636f41868ccb24e6067c06e80650d721ab435b86bb01961cd441c874d0ede1eec50f8e512362394c5ca8e8d1cba17cc5f88bdd049e09341fc86e509de13dc754c1df03ba182c8bd4e8d8d6e4e525cac297061a0044009817f07ea093a50fc22b032e4d24939821b1c4e0a5c0cf806501961cdc41387b101ba035435c8e5b07a2287c1dc835f06ca4d5250fc0dd0d6e16942d38b94942708fc1e8871380ca1c4a167c35f06da4cbc1db42c9859e0b248bd4783a5d636423bed1b11d5d1d760cb93491c5a08ac93980dd01aa019435c803d03b20054125835f0be64c72393c101104e49ba10dc6c30d8a086c31d471b82b64cea30ec71b1d5a10e475b42ab9d0606f46cd421b8eba08ac0cb934924e6067c06e80650d6e18bc2df82ab04ba1df4146825f04c21c9c30e81bf1d76086c6a2878324621c8c7578837272e1dfe39980ca8e4f065c50981bd1bee4a04737461d85561df4130825d032e187411f937d24da352230ec2ab0efa098412e819701ba1adc31785bf04564d24939819f00ca1c9c3c18ea90c3a352421c92311d651c9e155877d04c20a340cb80dd0d6e18bc115934924e6067c03287230e4e20dc41387330efe032c9c69389087234dc9188e7e9427056c68f926d1b111e0e06880d500ca02049c2807907a23a3401b8a1f1a7d1df60cb80dd0d6e18bc2df875d269201d471c8e3d037e06f411f92771c5a36449c4930d14250aae362819701ba1adc31785bf0eba08ac9a49273033e0194364920b050e48c41558e391c7a38d471b81bf047e10e493b921485571b140cb86c92692482c143923101ba1adc31785bf0eba08ac939819f00ca0a343be81bf0f060aac1ad8dcb1b9a10e493e477d832e037435b862f0b7e08ac9a49273033e019410d8ea31d5e10e490a42ab851a1b140cb86c92692482c143923101ba1adc31785bf0eba08ac939819f00ca1ae435d878306b60c3493e82ab17762f043bf877d07e6209c41c8eb31d3e1c9c3b7823f07a20924002807ca417065c3ae934904561aec4c592770f060d6c50a823f1ba62acc71e4783832e037435b862f0b7e01947418e871cfa06f411f83d11b360aa40ad878301021f943954ab386b60c34559475d832e08ac06e86b70eba110c21d843f252e482c31785bf1d3e4b560ca92cc8ebb1b0c362863b0a8208ac0cb934924e6067c032821b0eba070493b80cb0f2e)))) (q (q (ReplayFast.packedGroup 6 0x1ec495243ef8b620efa133c09d053e032c39b88270eca334435686bb242a097412c81d503c6367c10b8df70b5e16b4163826722f505e604e873510721c3c39988370e5a39a404980650d764d4412b825b1a8a09740ea803909e60fbc0bc4ddd84c2377290ec17717a537766ee84f29d7738542d38e1e97a7027c35c8bd29cd33aec0bb84451cd12f4e22280f917a6102a744d2571d11482e0328e231d5a397474d8233007e0f3c03e4ccf813e05dc35d80e101c6086c12d8025250d17c6222840a89e700e405644ed89ea386435b86e90d760c345f885f10bce333c27684f3035a1ab439c88170f324bd41a3520981961cec3f288190c4d3aee0cb84f51d6e13b42799379035a024c0bb80650d6e1aec75d8e370532482c4868e7f06b20b1407480cb0e6a1cdc39c8839104e205c3b787430f324874942490d9c6e1adc35d830d0dd2243c48680df01f24822905c19709ea3adc75d8e3705324de40d6809300ca482c9c74bef888e3a7c35b86bb266a3acc2d38beea417065c27a8ebb1c6e05dc35b86bb24164b3e39d87e510323adc14c93790dd2111c74f8eb70c4e169c75952819d6e197c32b86b70d764b3a75dc19709ea3adc9bc81ad01264b5475d9280a5ab03ac0718e5326a23502967c5cd258e2fba942c1770d6e1aec9058e1903b60a6466781ad01261ab418686e90492093c1a386050be24bd2940c0650d760274931825b1c32009401981d503c60a746f980cb045e00f43998d9f106e169496792c69d77036c06b819709ea3adc9bc81ad012605dc03286b70d76498c12d8e19005e07540f1829d1be6032c117803d0e661cdc41b88270e461d9403c821702aa0b140a983591ab20b2c73f419782ee065c453c09f08a21ae445341978896065c757817b012605dc31a8e57143e3aec71c81a1051a08fc07586b70c5e169403292511d463a3470d81db2552367c3b283f3104e1dc4127525181d610e4509521d85d61c6c6ac417982f20052907c0eb087e16ac509474f8e9e032a0cbc4f502ee1adc35d81970896482c734c6b91cd1482e1aa8e7e832f13d40bd81770d721adc225862f0c6a169450f8197111239a604f88a78816009c734488982ee112c31a8a1f0d76394c9048eb3047e229c44480de914f394c36486c50d76229a0cbc4f5035a024c979821b032e38f421f80e30522284a50fc6bb013a096c0128a1e914f02646a0828704c2229a904ce531c6e1b2436286bb01e648166a08287156709845594e698d72027c5128406943f1b2436286bb013a095c12d80df03c6287a666c011076d2f4e01380de944b11ac06f4a1f81e60a2a50cc6bb013a096c01986b908a2102a473c44b0cbe195c35b809d24c61d762e4862e8e9f1cdc971807c87db3a3431a8e50845748c46a2421b9c7234b427a92311c6d065e31a8e2682ef03a40cb822b01ba1ae40bb821b1b9646c47469368868736c47448101061a05fa10dca1f11ce06f40df834302ee08ac0cb934924e6067c06e80650d721adc35d8a2504360fac8d8875d262e04041868bdf17ba05fc30f874f1c62209c0ca815b07da1c443a18d4d26762f4c90e920487d74b5430e421b944a287c06e819702ee239c0df83eb037a0d0c10d822b269249cc0cf80d100ca1ae406587330e6a20dc41c87230e9a1dbc3dd8ea9199a46c46cb810102fe0c3473f8a1902b64ccc003807a9b2f366c6d28b952665333673e830d1999289650f80dd032e05dc47381bf07d606f49a48d511449239e0cb934911ce287c06e817707d6495c14c88ab1c55239e50f8197043605dc473834304564d24939819f00ca032c90488ab0376495c1158197269249cc0cf806501961cd441c87bb06861ae49058e692362365c0088101266636926cbc22b1b2e065a734c1771cd1482e0cb93491c55482639c88170fc61cd441c87bb0ede1d34939819f01a2035435c8d791d52482473e91b10326065473f8d6d1a6e17cc02a934f07f5482635c86b70d760c346668bdf17ba46c48f2c6e927153aa6744920f061a09740bf800f049135e635c86b71c5a38e472086e90a9a072c60f473d8e7a032a6bac525061a1ab435b86bb0be613d427b8b9517e2093412783f919a21b947544d599b5213d46d2475d9b6210f46d243eb87d60a5c14c8e7d1d1a3a221f5d3491c5a38d4746932e86870d0c0de875d143e065c9a481771aa203240bc817b043608ac939819f01ba03440328193032a0fac21e92cd1b4a35d46a0923f1ab237cc12e81d904921dc44138743026d0fae0ca80c902f205ec35d8e31241e35341f983eb04ba09e45ea824d1bfe48743b888270e213546979843d1c811d761a181bd037e065c9a4875d1aa2358699793729aa30d0c1158197269249cc0cf806501961cd439b8839104e1dbc3a1817902f606f410d822b032e4d24939819f0326065409b8d511a3e48fc6b04ccd832606546b88d3f247e35646668dee944b08ac0cb934924e6067c10d8d9124a248fc9c3475d82ee086c1158197269249cc0cf80dd0d6e18bc7468da11c6a39f40ca82971a7e48fc9bf92711bdd0d0e1158197269249cc10d817711ce067c032875d068607048f292570532032c39a88390ede1ae40bd8a251af23a8a512c17b0456065c9a49273043605dc473819f00ca1d741a181c123ca495c14c80cb0e6e209c3a187b10e6a20e43b786b909ea) (q (ReplayFast.packedGroup 6 0x1cdc4138743088e1c6a65fc1050efa4d2403882a102f205dc96783ed1d5232fc6f78e309d533a2407c8bd31d5137be35c86bb1bdd38c635c86b71c8238b437480f91c614b3e224844b0dce37ec9558e9b24314aae2238e7c9d371ae435b86bb061a1ba45ef4dfb8896111c75646e7888e38d2082c2670efa4d240bc809302ee019431a8d6101961cd441c87bb0dce4aac04980650efa4d2408286351ac2032c038817902ee1ae435d8dfb1bdf0c344808cd581f2037a082c77d2692024c0328105089635840658cd508923a0a66ac73510721eec225877d2692112411541058efa4d240bc809302ee01942258d6101961cd441c87bb020a1b9e7168e8917a64a2473f410581260194065873510721eec3b7874d01a61df403881790d721ab435b86bb1bf60c345ee8bdf26d605fc37486e71d3600440078105020633548c18249259e18142fa8def07ed2ae655c8e82997f4d240bc81770d721aec90c8cbf17a64dbc1868bdd0be64dd290cc6b90d763a8c71c8ebd23620c3490c8eaea5571cd441c87bb0efa4d2496a822b82f2024c75e8e3904564a24757471b8e363682944c365266537ee39c88170fc605e49b68dfaa3cb06ac0d68e828efb05dc35b86bb06aa1df24b3d289019524c614a921a8efb05e40bb86b90efa03e44b384370c6a4c5c4ae893092cf1df407c8179012605dc03289671d0611240d086350dc625740658e7d0e6e12fc4138d9b0e864e7a4b3c77d01f205e40bb86b9035a259c31a8e8912ba39f403991b11d5339fc4af80de9bdf14c48bd495f8d7202749bd896292bb3a2470686b90cbe195c1d985b10b9a25744af80de92cf1df4706809300ca1114223844b1cfe39f43718e8906ca16c40658737104e1ec41dc83d11d0d1df60bc817712ce4e0c3be4b9589560fae21b83ea8efb10dc35c863526f23af4220843d0efa4eb24b3d2d502f205dc35c86b71bde18d45ca8e1b1c461ba407c89671c6325a406f4b958356024c0328def0c6a1b8c0658739102e1f8c0bc86b90d6e1aec75483b323622e54718830d17ba47945ef4e3180e605dc71892aaa74b03e49d84e31835605e49b64b958356024c03280cb0e6a20e43dd876f0e9a05e435c86bb1bf638c407c830d03b62e541fb890104921034055825d01763532754c6e302f205dc35c865f0cae1adc35d85cd275a3aa42d8895d17b6328c18686e925574ea471c4ea98e6a20e43b7874d035605e40498dfb01f23aa26f7c44b0dc64aac2238deea55706ac049806501961ce440b87e302f2197c32b83b30b9a4e940d5809300ca032c39b88270eca035c0bc86b90d6e1aec9dc85b117b6328c186833f0dd238e4955821ea77306ac049806501961cd441c87bb0ede1d340bc86b90d5a1adc35d8ebd19aa37ec22292cf061a4ede5ca8bdd17be05fc1fb85ed0bea1b9c2988105020645ea9dac7af276720e43dd53b1813a037a9d7c09f080d3336666817ea75b1ae435b86bb1d463ab43748bdf12ce0c349d48e34a75701940658733106e1c8c03e80051b3d4ea635d809d04ae4e9e15780dea74b386c9b68e229bdf05e435c86b70d763a8c70a8ead0dd22f7c1868e35268e37bc1178a7ca747380c9a88d28a74334dc9a88e2ca73f040409b539d81961ccc39b8837104e1c8c3d8807b000e0eda9cdc0f927154e5635c9393813e102a9c7c2cb271b17cc5c2538b80e2037a3aec65f0cae1adc3ae41dd8e9a1dbc3dd81dca70f0d6c5e053838d721adc0bb8437199d4dd62558e9e998b01942d293751b3d065e0d58093032d32fe2558eac83bf034c15841dd861a0a5c0d580930d5a1adc35d84f709de2e542f983f9049e242c1268bf1081a182c0ec81df03ba097437280ab22f632fc662805701794dfe1199388a6fb48c49145373889e4da29b7c4ab1c694da60bb934f8d724cee35b8ccea66b12ac70a4e11813a1cd441c870f0e6620dc391809300ca1aec12d801d005e07540f18dd9007a08e400a807900fa03fc0aa83cf1aba47ec70843ef86ca01940658737104e1ec41f752f580ca16c41178d9e9d270a7c04981ab00ca032c39b88270f6238dc70192f51c6a12fc74952f580ca4a920bcc17925ab05dc35c86b7250f11246674dfb8e6e209c3b28733106e1c8c720809d24c6388c19a86e302ee019435d8dfb045e075c39f825b042e0554012802f058a0b2c0a98db0a50b0b2c91c45af876610e42d7521d85220a6c7034e93832e3642734c6b90d6e05dc22b8ccf8ae615aa2d7c8e71c6d065e08082cb24fd05e60cb8e6902f2333c2d7822b8456024c0d58e928457038c1154e939d7a0a6435c91b11d46110404f806501961ccc41b872d243a395c91884451bba3512667c1971cd23af435c817923623a8c220809f012638e49318e1b053a16c466782671d0606ac7494ccf999e05e2749c09f24c6386c74986b923623a8c90e87130466395a749c6b923623a8c1e791831d2505e607481789bef169c5f64d759c363af432f86570d763a8c2e68cd18b622fb20bcce691d5e05e42d7ce8304cf05dc9174179832e39a475e843d012601940d5829f01961cd441c874d0ede1eec0bc93491aea38e20bcc1971cd23af421e80930356019414f80cb0e6a20e43b78e1b02f238e42f9830d03b6093a0bcce691c36065c75e843d012606ac032829f019613bc27b81791cae08cc13345ad904e) (ReplayFast.packedGroup 6 0xfae0d781b31b5208346e742ad9c6e4d1c6f940ff81d203fa0bcce0d1d121ae432f86570b9a39f42d88ca0820b49643d740ff84ce03fc08281790d721aec15683ed06861d3407f83ed0d724c5c74491b108820faa1f6c0ff07f60fb47228ab887db0fb415681790d721aec3a6c30d0e370d6c5dd43fb87da0ab407f843907f639fc918936487f703fc21f8439020a05e4186938304821b2435c86c50d763abc91882871a8a098455a43ed81fe10dc082817707f60fb445384391ca50fee0828e4901fe05e4331865707f63944754843b1cae12fc17c877c87f703fc0828439087e394c9b98e56855b03fc08281790d72198c32b82ad26f20d0c1fd8441087a354404e92630b5e0fac8d884bf05f239fc151c35b054516be35c8de087f71ae47448e41013a498c711823306b629421a1d29b1cb90ab607f810502ee08ac15692f3087639a471c42ada6fa16ba115c437143d03fe133822b020a05e404980650d720684156934924ee032c39a88390e9a1dbc3dd83430e36222407f8e891cfa46c473f895f0be64ccc1fd8013081a092c12e82611a6e03cc05d40ffa59e49dc0d080930d721aec1868bdd120205fc00780ff0202092412e826104be4b343c18d971d3617cc90c84bf1d3d222638d83430342024c032822b020a0ab49a4927701961cd441c87bb0e6620dc39681790d72222474492891cfe027c91884451bba34da444c71b06860684049806504560414156934924ee032c39b88270f621cd441c876f0e9a05e435c86b70d760c345ee8bdf120205fc008800f01fe092412e826104be1e0c30d83be8f0736046a68dff00b6376238dc2ad269238ac15693491c5a0684115810524ee05e438d877d971e0a8a38dd34901260b1416f878286870684049806504560414156934924ee032c39a88390ede1d3435b83430e36112c3178e8d0b4a39f45098e868e3701c40bc809302ee1ae435b86bb061a24040bf800f0492098422588a70c5e037c44485a501e6352474692511a7d0d0e9a486b7089618bc74685a51c6a284c71e42ad834208ac0bc809300ca1ae438d86e301961ccc39a8737106e20e441387230ef61d343b787bb0eca1df453e82ad1cfa383474491b1046639fc95493330b4a0d8c8c68e78855b05e412092cf0dc6068404986b90d760c345ee817f001e092413092cd055a4b6471142ad8342024c0bc830d02fe000c07d86bb0d7223fc35b8bdf02ee0194119921b255201e416282ad02aa054c1a14a7d8efa04140bb8a7d25562e5253ec77d0342024c032871b0dc6032c39c88170fc605e453e8e23266a331253ec77d0342024c032871b0dc6032c39988370ef608ac0bc86b90d6e08cc72d8e11199a29f4156c6b90d76186c5ee833b055933366668eac9cb71df438d822b02f21ae435b8e4125e60fa474992191c9b1ba49b84e11813a032c39988370ef61aec4b38d9f058a07545c7825904ba0a9a3bec1a10126019438d86e301961cdc41387650e6a20e43b7874d0e6620dc391822b07661df4708830d1c1a3a2411985b12551384632b865f0b9a04140bc80930d721adc35d8bdd17be24040bf8bdb001e03fc30d82491b02482c12e826100ba35346ecc0f301691df638d86e3034208ac04980650d761df47068e2d1d1208cc04e85b11b3e25a60ea825904ba48523bec1790e36068404980650dc6032c39c88170fc608ac3be8e231c0625a49b48cc5a6da386a4b4c4451c220d9470c477d82f21c6c32b865f076617340d0809300ca1b8c0658737104e1d9439988370ef608ac35d82330efa027490a82ad04ba2e3c12c82c503aa085a3bec3b30d721adc35d8e4125de16c45ed833f19451c6e0d0822b020a024c032871b12d24cf40658733106e1c8c3be8e7d1c1a08cc0ed8cc5231a39e49898e868efb024c03280cb0e6a20e43b7874d045605e435c86b70d760c345ef890102fe003c124825d04c2097c3be8d6580ca032c39b88270eca1ccc41b877b04664c624b4c44b020a05dc4b48b95943e38b24b4c1a1089608ac082809300ca0a440658733106e1dec5ca937f1c051df669492bf1bb11c6e1d9844b0eb908ae13381050126019472481ab0efa397414f80cb0e72205c3f1822b1ca2392472e81ab02f212ac9b68e568457041472481ab012601943be8e5d053e032c39a88390f7605e40bb86b90d6e25a49a48e270e364a1c1154969a5aa25a23bec1051c9206ac2258d6526920fb4713877d07a2396a6b2c105089639240d58ccb02f2024c0bb80650d721ab435b86bb243a032c39a88390e9a1dbc3dd8d651ca23aa450f84ab1c4e4d2c9db8e569acb041472481ab02f2024c1d988e71c4e4d2c3be817f079e03ec07f81011c9a35946c9816323f701748fd4ea98d724a62666c4b3032e36c265fc2571c592e560bb8a1e92d30ecc32b865f0b9a1ae435b8e491c0e397472b89638dd216c4651477d81260194082933d01961cdc41387b10e6a20e43a6824102f24d2c666471b9c923a6c72e410582f205dc35c86b705421df40389349020a10dc38d83ed172a3a2407c80df12d2187c4b14b95a6f205e45ca92188e370ecc5e986350c3904160d0877d269201c4150817902ee1ae435b86bb020a32fc1ac82c505d61c6c1f692571d5203e45e980df0132258c2f993989d5305dc07c80df013248a238dc09300ca1b9c6fd82990196))) (q (ReplayFast.packedGroup 6 0x38646d28eb700d2076c08082cb17122e1430d929f043d028e331865705f20b3c18685af01ea028c35d8889061a1aec16585f126b1092627a8d590596386a051c30d0d721aec47088e316fa2e141f985f10be60fd40808e2303b6065c09e8745102e1c543b98015049200dc051825d016a3532278c4ed0c6a1eb432b865f0d76173427887a91cfd13c632b86350cbe173427687ad0cc6023417c86bb061a13c470c8da51d6e4b1c1658b8289e313b431a87ad0cc6195c04682f9061a13c432b865f0b9a1aec35188899c461b9e2f993588d471aec1658da11b6217c466844f18cae197c2e686bb170a2e0c2f98e2309e23ab22d7c0ff0d7633b4670938f1a2913b631a87ad0cc6195c04682f9059e03fc6788e2d1c6e380c6c88e4100da03d4165843d07da065c1ee80e51a5a11ee026808687db390466486b90cbe195c35686b70d7638d42e6895f17062e9c5d88baf061613dc27786e50bde17948bd408d87da18d43d686a30dce11ec16784ed07ba02349b244ed897e0ecc3d692731112229c70c85af00d24de474d84ed07ba032c04680e51a81229e18684bf0d721aec21e85f312122f7427a81dd10721cd406580e51a8a0f74046488987ba02346f546e78cae197c2e6847b01ea1aec4448e7f1c1a39f4744895d0b6217cc3734889861a222475b92810dd212bc7574889895e17d618686b70d7617d42f98bf10dd235d22fac6570cbe17347568ebd09ea17d23d6d35513911a8e1f6863508921a8a3d4ce0d1cfa3a242d885f30f0705e4373c17b17d91a8e22386a31cfe3abc75b830d0dd24a02351c6a31d063af418685f31ae91a8e32b865f0b9a13d496785f502f217cc74445f58d721aec1868e9b17b6388c278c5ab1d8111ee07f86b90cbe195c35d8ced19fa342468a830d0be62f748c784bf0b9a334468243ef9c82197c32b8e350b9a257c69d43ed9c6e18d4720843d1c0601a407f8cf101ea36e416792730d72197c32b86b707da0fbc06580e51a5a0264026808d07ba17149688d3b1c7215ac23180b68817057c041408d809a03d404643ef9c8210f470180690e6e209c3d883ef097e38d41b2895f077d0fbe39c88170fc6390421e8e3909ea35e21f6ce410cbe195c3738449088e257c71c85cd1a7502360b3808c859f0b3c14b82951c190b3e47f8e2c84cf115c3ae40ff84ce03fa0bbc06502ee032a0c8c43708723a3473e417780ca1cdc413874324da04d207fc0ff02ee2e3c6e1417787da05dc1f781912692101c45381a50d7246c404f80ff02ee195c35d8661059e17d46e542cf8d7246c404f81770cae1aec330847b081603fc03282ce88f703fc032820d059f36f49398dd501d611040658737104e1ec422282cf272906460d283ed243a1ae41f791b1013e0fa407f81770d7611ec7548dcb1c2a03ac106819104660424278447b87da0fbc35c91b1013e05dc32b86bb0cc211ec2fac20d08170644018840b089e130a23dd21d08f60fa407f80651baa36f46db92c5088203ac1198445272a0db46e383cf27561c34005821888f71ae48d880ff02ee01942288a19272a00c41b691e91b8e36f46e58db71b7200fc1e780eb046601f439188370ec6222495443ef88f617d423d86e307da0fbc5c780ff1baa2ad46de8dcd1b9636dc04b843d0d4606bc1f584bf1b091a8e11980eb013a03fc03286bb01961cdc4138765096636141658969042d0fbe23d83ef0beb4d245c78ab48be3284c6d844eb9ca6389c2f98e5c87df0fb423d86e3171e0ecc30e80ff1baa37346db81a5012e03fc6de80eb07dd11ee07f8177089611ec3c1847b08960fb40bb922109d513c66d085f11ae113ae90e80ff1b9a372c6db84ab01fe05dc50f8db903b61a8c2f685f5012e36f411980eb1986019435c86ad0d6e1aec1f58dcf252e367c0658d650e6e209c3b292152436090c34382c717be13c4275917a88f705dc910847a8be30b2c0ac923888f7112c1f680ff0d6e36f46e68291012e18bc2d28dd3034a4942203d33d24ee389a1f6c0ff0d4605dc35c86bb0c6a101c6e18e890136064401883ed0be617c473f43ed87da101e31a8177080e4d249108a7c880f294407f81770d721aec203847b013e46c42058dcb0062064223dc4070c6a29440bb922101fe05dc6e58ab500e64ea2203c6350dc6294407f817700ca1ae435d8ab907d2027c203840b081a00cc018835f06da47a46e38dd51b6e4b1401f83cf08820efc3d687af0f6a20dc41c87e50f521c3c3b4838b0712096c07f86a30c0215f466180650d5a49cc6dc81db25524bc400a8237045e0b34163847b246d2ae60bb86350dc6488455c4b8f82ee488255cc3b30c3a03fc0328dd51b6e373455a85b106ca4d1c1df8db50f6a075c11787e50ed2086255ac0ff26c5294607f86a302ee29449a48ab9156a37ea55cc0db0c6a4d2453e86b90d76035c0bb8191005e089432f86570766170a53ec0ff0d4605dc6ea8bd32571294607f844901ae1a8c0bb86b90d7629446fd8a7d032200bc12d8ab58dce17cc5e984471d3d29f62238dca94a305dc5e980ff07d618d43718177244210dc06b80ff0d461aec6ea8db71b9a4ae404b934726a2096c6da8d2303aa038c97a4a138be636424afce410b62380a47fc29b1c0522262d58dd28f073a349108dca87f7492c39143ed81fe05dc35c86bb1b8638b404d929d0321) (q (ReplayFast.packedGroup 6 0xf740a380848beb03fc686843b0be911ee72b84f502a21df2231c6c50d92027435d825704b6078c145802504ba08ac90e81ab012611ec23185f581fe33b407692e900d20d6c90b447b81fe33d4231c0ef1435086e04684630436386471b81db00d2394c1ad80ed25ba08d4759421b8d6e118c06e862f01a2036404686630cbe195c10d81bd05f217d423d830d0c3a01343a6c5c90e370f74043461d81fe1aec6768cf519c20d6c1658b7688f706f423d45f58d920234331865708c6037435b862f043606f417c877d0b4a48740d580930d8a1aec143847b061a49a42fa8ab31a5117d603481db0bea4aa410f8235059636b22fac1db00d21da43b287e5104e1cec3b8824f07e6489a23dd21d1c4e380c6c88e3d00d20d6c07682cb046a46a2156c6c90d8a0a1c07f8cf10bea33d210dc08d055a11ec10d8e1b09ea1872231c08d08c638dc18680ff1a12394c35c86b706b61b94077804d0e36115c0afc56b00da057a38dc6b90d762eec35b8bc501fe34240368eaf0a8a057c5de46e59c6e394c36486c50d764812231c44b011a48740d5809301fe1ae435b86bb0dca33b47018e0700da03dc186835b01da23d45e08bbb07e20fcc27a8bb90196386c399856b106e15b4231875903a6064c0ca81551aba34a402a80848dcb086c35c844b26751b8e25f82f88beb03fc35d8ab319b1092639c80ca843701a4046921d0356024c35d82ad00da11ec026821b061a1b8c30e84f506b603b45e083f301961ce440b879926ba09242fa8e6e8c3b013403686630cae1872371c04d00da198c32b8e5709ea1876133861d0ef9086e02680a100da198c32b8e2704361a8e15182670c3b0be42fac16525f511ee36486c50d760a1c914830d24d211ec27a8ab31a8911ee35c86bb0e350ab607f86b90d7633c467a918f0e99099e331865705e21df20afc4d1099a0212046c6bb011a03540cf815f1b8637346db809700d20a6c31a87ad1baa4d1c9a8825704b610f46da8d2304ba0074021826701ca028a133c0ff19ca10448c48dc682bf023406a80ff0cbe195c35d815f04ce33f431a82ad1c5a096c019861c855b099c31a93171d121b8c0468e0d1aaa39fc07f8cfd02be067c06880d90be60f7423d806901fe33f40498d3701ca032c39a88390ede021c125805104c6379a133c6630cae18d41338e190bea0be46d282cb0d460ab475946a39d6e197c32b86b70d760c345c48b850c3617145c145f584ce057c07f8d091cd6059497c42678c6a057c04680d50cbe195c35d826726a2096c019861d07d5099e04686630cae17d417c863502be034406c826707ba11ec331865705f21aec914830d0dce37aa30ec5c5230d17d631a815f0766023406a86bb037a16bc1ee861d003a013412d85f48c3b034406c80868beb48a42fa92191d3637aa2fac4f524dd16be07f8d15231e343474d8cf126a20aaa156c2ad0462497c52143ef8786021a1f5c0ff0557065466c41798d721aec5c28b7d07e22dea0afc093011a0374956875d0c3a057c73f8e0d1d1239f46aa83650b6205e46cd8101055617cc71693a1268e379c02187728557195c70680dd0eba3a2473e85b10cbe173435d878282f303743ae8e89025e0aac27a81790be64e420afc657011a03743ae865f0b9a198c35b86bb02be386475b92c707de03743ae8eb7258e195c32f85cd0d721adc0de8eaf0dd24a040bd8ca282bf023406e875d0dc6195c32f85cd0c3a4ab4049819f01aa198c35d815f05f217d41f58241268e4d4412d81d50b5e1b941658da11b12347c2d880e51b5a08c46cf45af87da3aec96883ed8d721aec2d743eb8cae197c2e686bb07d60fb470a8e031c3e0c342f98df68beb195c32f85cd0d721aec7118db11d5a0b2c76085ab0b5f2e0c0bd8ba687df0be46d282cb17062ec419d8b9287db0b2c351830d1b210fae35d83ed061a4e32133c0ff19e20c342d7415f811a03743ae80d50cc6195c35d81bd07d617d40af825b02fa0bc43be84f526a249ba0afc3ef1c71023635d808d013a096c0128745011a027435d825b004a03fc0af8ce501ea037c31a8dd51b6e370c331865f0cae1adc2e68dcb0b62099c17c8d8505962ec437484491b9d099e0af80ff19ca1aec046809d04b605f46e0415f8d76023404e825b004a1d14046824104ce4e849a38de7008638340348635262e3a2473f80930d76027412d81d51cfa0d942d8815f1b3604043b9c0150e1e20e43d792a082bf195c07f8cfd011a1aec04e825b005e00949a8866302bd099e35d808d013a096c01282670e8b03e422380de82fb03d40be42678d76023404e825b004a13c413346e5832a4e8a133c6570cc2099c261430b86161b948bd42678d76023404e825b004a13c4133415f81ea05f4178815302be266a278c0f909db112406f42678c6a1aec046809d04b60fac07a826687d7195c32f85cd01fe1ae435b8ced1a2a34148c789631a19099e01780250cc6195c0be82f102ce054a0bec025003a4b9a051d2b70159023632f86570d76023405187ad035606a48f28e7f1c1a38b47448d9b097e17cc2e68e7d02f216c40be8bec8147099c6e181af07d6028c6c24267835606a48f28d9b014712fc133408da4e603fc04686350f5a13b427880a319fa03d41fac0ff19fa01cc1ee8087059f013c026899a8147198c32b82f9059e1adc35d830d0146) (ReplayFast.packedGroup 6 0x3b40658737104e1ec41ad8071045607848f38224845736f49a48db90d921b146da828304be285411d8dd283bb02fc04693490c6a1eb20c8c033075d02fe046934924e602fc0ee8e7f2596392407681a101fe33f49a484070d6e04e40c88e7d00d60d940658737104e1ec4225862f0b4a3a1c1dc83cd23de39e20eec0bf011a4d2407f81dd1a121b9402680710455099e0f08208849b050408c41dd811a02fc0ee8071059e08ae07b821a83bb4d2407f86b90d7633c467a82ad061a08ac1ad813917822eec68283f117723444232842d176e0f3468040bf811a4d2403880ff0c9e197c32b86c5017e18d40ee8cfd1cfe38b474485f3095639f42e18e87044a169c00e81e12312379c2ce8e790b1e32d20eec635017e02349a4807101fe193c32f86570d8a1aec0ee8d091c6e3adc18684ab1d3e170c75982250b4e00740f091891be61674747858f17cd077631a80bf011a01c432f865703ba03d425585c3044a007410dc3e7010d07769a48d6100e203fc32786b90cbe1b1435d8d1519e210f42f9830d17ba077441c8811043634143118d110b4a08948c681e11a02166c674858f17d1086e21e80ff0c46169c68840bf811a4d24939807101fe1ae48f280bf19fa39fc7168e8301ea10ec27a86351d1235842f9896107ea39f494487bb10721cd406580e51a6e4c740268167010505f60658739102e1f8c2a540bf811a4d2403880ff017e34247578e37061a086c75b86e917de243473581c102fa0b7c111421b81fe342407a80710cae198409c84c302ce0b3c04140bfa3ca02349a492730c6a4cbc2d780f5056209741858343054602fc1338ebd1c7217cc186821b049a11ec16282df0ee207343938da884cf4d241a180710cae198427a877d05be07041338def088e130a1a1ce6f09ea38ac74d8e74861710ec21e8ebc85474d2499791e524e61aec1518ebd1c7217cc186890925fe0932151d349265e479493984f50efa0b1416f81c104ce3a6c9758db084cf4d24038931d259e38c2127d2ff049d04e622a8e8c811b04e46e6808d1b8648746de830b1b8636dc4e486630cae099c21c83f31b961b8c1514267812e03b40d2806904cd0c2e04681391b8636dc90e8dbd01da373404b81a500d2373c94b826781961ccc41b877b26724e2212bc053230904e609c808d1cfe4b2c7308e4901da3834147806901fe33f435b86bb04ae115c07b83e704ce0b246f381d7269e035431785a504321d8c41b877b0552097412f8cbe859301b4028808684cf03fc67e806d045a021c0288de684af068407f8cfd00da024c35d8e830876112c07b8257013a239c12d8a1f07ba00740e081650109095e07f8cfd01ee39240768069051e032c39b88270eca01b47168e87046a4aa43cb85ab00a21c6c73e41798d6e05e419d8ba484371aec18686e682bf13dc277917a8273086c046921d0356024c33186570d6e1aec0af80d5027238647298eb700d20d6c076854d1d5e06f417c8da517660b2c5bb8b99061a187c71b938124f904e60af80d101aa023410d86bb04ce06f41a1825704b6118c139825d0cc6195c17c877d09de13dc90e81ab01261ab409c835b01da2ecc1f983eb0bde17941f68cc71b1a0b2418543ed80d249f21f5ce231bfe01a411692168273198c32b82f90d6e1aec7038ccb1cba4d7c185879f07d62e2430d813907d90fae0bd877c86171df427784f70d5a1adc35d830b17650d0e331865705f248741a1877d0356024c1ad80ed17660fcc2f8806701961ce440b879907d617cc0cb8e0287d706ac7118e4105964d721a1c6bb09d64d2c9ac4267811a086c07f83eb19ea381c1a18e5d1cae01a4133447b8d721aec5dd8bc109ea17cc75e415f811a086c07f86b90d6e11ec6848e5306b61534757815f2731153675b86b90d6e1aec3748c1f02f62f1223dc08d043611ec1f585ad0a990c2e2f785e516ee0c2c5cc45ada43a03fc35c86b70b5a057c67645ad8d721adc2d6815f0356024c0768069087a032c39b88270f6203fc0cb8ce1097e4a9468245ad81fe1ae435b815f1a2915362a0921d01da4d0c0d5809300d206546a6843d032e032c68f87370b5a4b021f5c08d04361ae41f5854d06b617d471192d71c3613d448c82668beb03bc02685f50356024c0768069243a10f40658737104e1ec4133806d0e3610f403492a51d4517d6026806d0cc6195c75e84f50d45153607f86b90d6e34548c78e4d1a190fae35b83eb06b615346f58069125a1ba470d454d9bd610f4133926e88f7487407f86b90d6e33d470383431cba01a41338e5708f6057e02680ef0892057a23dc0690356024c69880e501961cdc41387b1032e364c25f92a688c7027436486c50d76493c12b4267a43a06ac04986b90cc6195c35b84f50dd2099c3be8c1f05f205944fd81cf039a153406592910fc508ae07f86bb1a2a33c42f9830d270d086e10d86bb013a096c0f181d504ae0974046921d0356024c2318e191ca637cc034822d06b603b490b92dd0455118e046821b013a1aec12b825b03c60754012801d04ba197c32b86b708c6034406e862f08f606f409c874d01fe33b407692e900d20d6c96e41398b4a0754012801d243a06ac07f865f0cae33d47038d9326be01a4080821f0b921da41ee87e5010a1d1c0aa813888f70344012801d243a06ac049865f0cae070423d85f50b92))))) (q (q (q (ReplayFast.packedGroup 6 0x1e923b7c7a70f251da63d387788eaf1e9c3ab47658fe21fba3b1c7f10fb91d7e3f887d28eb31fc43e447558fe21ee23a6c7f10ea91d2e40e88088e8720743ff473b903a1f1a39cc81d0ff11bee42586fa8e6f212c40147358f3a206a399c79d10011c9e3ce87e68e371f9440c4717902e1f8a373c8390dcd1c5641c87aa8e2320e43af46c1908e1b02387c8450d811c0641e86c08dff210c36046fd90821b02325c8250c951bee40f864a802b1c5400a46f98e220052373c70f00291b9618681ab052e0d02371c06912611ab6080806724c11aae077804d24b51a8e35b878a8c4b02748e2461f8cea470230ec05b2365094e04e82528807027c20140bd813202f205cc0990171167633b859c8beb01c48b1422380e2088a202c09f0809102604f8408844f01c4113422580e20892114c0710451096e04e825a84ab027412a4259813a09622f8c6b70e0116be35b86fe8b5b1adc37d43298d760ca22d1c6b70df1168635b86fc8a2b1ae428a45178d72145a28cc6b90a31144e35c8512879301cc1e4415380de054a042c06d0109022e036808a816f026405b40b5813202d205dc0990175166e33b859a8b3f19dc2d1454d8cee167a2a5c6770b41128e33c84a2810f01b4043451b8cea1aaa197c6bb065d0cae35d832a864f1aec19344f7813645aa0c5c09b0315062604d8188831f026c0c744eb8d72146a041c3e90105077604e81dc88f703fc970446380a2464a205c0ff1a19101e07f8d0887eb03fc68243f381fe34021f7c0ff19e90fb607f8cf087d703fc67643c181fe33a21c6c0ff19c10da607f8cdc86cf03fc66c434381fe3392185c0ff1a210b3e38386de855b184c36f41999dda066476c42ab81d64b22125c6170505086e0ca81931f2107ce14880ed06b60a9a0e6c56b090a146209cd295017f1f943cd4083811a483404686b70d760d4c04686630cae02fc90382f5027203d40e6809d03ba00740a48082839b04e404686570cc602fc17a81f301ea07320f9c0f5011a195c33182f5240e49d404681bb01ea026406f804d0cc6197c330827925f6021c0f98141006a02dc1e0838d06f9073690381cc841b1e743e141cd933605ae027840a827305e405fc08d0d6e1aec1aa80d501b2034409c86bb011a1adc1aa80d101b2035405f816b009a021c23280b682d71aec04686b706aa03440e682b0817f0b1405f808d0d761adc1aa81bf01fe33b48c7816b01fe1ae453c923f19d208c4688416b81fe0aac4e440bf811a1aec35b835501a2036406a80bf02734d440ee801d027205ac041413981fe0aac67240cb906e1d2a05fc08d0d761adc1aa80dd01a2036406580bf027217cc38b82cf0c5e0fbc3ae4139811a380c14e820c817f1aec04686b706aa0344911930501960ac405f81bf01b204e42f9820d8c6a1c5a0e6c6c90d8a0a2402891b502d705ac4cd4139812e36e471c843b027248940b592e482731b2436282891a5a01448da80e502aa4922065c0ff061502fe04686bb0d6e0d540df80d1244604e41508097066a1ae43568d8d1b0a330447b8da91ab210ec158825d0196364405f82951836092c6528bdd0ee21dd4187835d104e1f943d087650f8220fc10f83fd10421a0c1b383690c95032e0469223268102fe31a85f0811b02fc0bc808d265201b41f580d1043502fe05f808d02ea03fc0659349080e08349908cfd1cfe392403381a3039a025c0768d6d01fa055c1f581b907da491a106c08d01fe0d0c05f80cb2692101c04682ad04190fb621d939687d74884046420d812e083407f8cf501da338403381af261e337407e8157244206e4686843b248d032e05f808d041a05d407f813901964c8467e8e7f1c1a39240d181cd012e03b41478d6d01fa055c91081b91d06391492340cb811a03fc0658343855a3422065c08d017e0834331865705f2032c156c171265201b404180d124410736084816b232a47a2065c77d02ea1e341f98097243a083409c809b01fe1ae435d8ced19ea03b467082cb035e032c39b88270e8606349848cdc831b03f40ab8134817f02fc046818d1cc203fc67e932900e203d4156418d817e4d24038808d041a05d436486630cae1b140e682f3031a1e348fe822305120d0c00e80f10435073605f8071011a05d40e6878d0446007401791e901a20ab41a1c0bf269203fc684830b99e218d42f98d14839b02fc0e680f5011a4ca403882ad82e2020a151c031075d073616280bf269201c4046820d01fe1adc6848ce119e2025c0d28067052e18d468a843d0be608ac68686e9031a30d412e86251026206440d88270fca1e743a1873b0eee032c12581cd001e04d2115c09b037213c20eec6bb04b505e607f8cf8817f023405f8e7f01361ae435d87a302ea0834331865705f21e3471685f30c6a3a2205fc08d01361ae435d87a3011a0834331865705f218d40ee80bf01ea01b4994808702ea1e3410684651cd61df42f883f102f20b2c70185f31c4505e60bc8b8c83bb02fc0b880f500da026c35c86bb265504e603380691b1902fe0ba878d041a026c07f86b90d6e1aec6768d0919c201a414d8097034a0b2c31a8d15087a17cc6789315268e4d4412d825d19d2336401780e50086028c8f483f103722ea43748d0c811b02349a480bf1b9a1eb409c8dcb08720d940ee934924e6370c0d281391b9601ac6dc82971b7a) (q (ReplayFast.packedGroup 6 0x4cfc27948e3921e238a650cca10df9339667284909b4b400c0cd8fb29b3f064c0ca8f8a921f00a406a816902a5238e47c88e301aa0d4404c8d9f121e36860ca8fd09b3f026c84f890f83960cdc19e890311ee243a6cdc1e90449365e9c28a73a45604d2534ca7314d20e0c52f4d938d5e181430d91ec9b2307bc0f8866a9b1b07841124d8988720d941df93b507f9361621e83650b620efa6c0c5b1077935e620293931aeb14dc5f44d71812e10ec3bb4d6d847e43ca6b2c29b03664aca6b0c1b71abb0c8c0c44d598d061bb26aac26d03c609626a8c051010921264248828929b45dc34f45958afa165249fd3b101be026c8d34935927e24d41c2894c927f0e1c1c0893e9a9b4cb48b34a7d94fa0eda6a4c4550b452e0e5c183bc9a8b12ac1bb85a30b6a0f226a0c05b025134fe2df82269a77460c7c84d3781fa04047bf4d3180ce491a696c05f006934a60ec82630f21348e38385a29a3f161c34c866a9a2b02c41434cf5889a33d2688c1a3251604ea686c1b706460d423f6c32304b11fae293856f0fd61fb43e69325092e124c1e686410d3d342626284cd075134162bd85929a0314e436f4cfd8d1e33e6384851a825b04240c44127825a006c0934cf586e60f22678c779100d0ec630686de874f0e9c00f83b099db1c2436f4ce986da0ea2672c75f0e1d2f163008bc499c31f343fa85910c8e124266ec47f0945336619d831499a30e7c25145fb90761cdc2fd4ccd8292332e34d84c299931a6c1794cc78dfe1d2c2fe436f8cca16742cd805f06de0ea2662c39f0a95330e34d814905e5330619a8328997f160c2cd4cb58b0a00d2651c54509f932863e78492986b19f48ea4c1fa64a124c32091d4983716142c1803497df190c8ea4bed88fe144a5f4c4850a292f9e19886de975314845d44bdf86361b7a5eec6930b412f6e3a586fe97a7157c2d04bc5812e02545d74bc1a64a201a5ded32d23a92eee99291d4977311245d9c47301bd2ebe2be85fc975311e427f45f18d2617c25d3c0690f6a4ac491692b3001608625d2c097087a1dda5ccc01b04052e5629b85189727016405b4347861a0d1a5c7c05b04112e365c781a917192e3e5c79045036242a25c7c1af035606cc8244b8d835a06ac83d4b8986ca0f445c2c3b917070fec03e4b7d80ce1e6c8d1813c8e5b4994396434185220d6c1a04b7b8cee08225bbc03f01d608fc1e9807c95730a441ad9323017e0d0255ac0e7082201140514ab3807e0f3c1dc8a7d87f601ea53cc04d016d2946011818a943f157450ac4850a25284e0da810f0311272630b8434933706bc165813492d3121429985510a25259e0c4921f022e144a4b1c3e7011525862da85bb0cd5257e2c5866a86eb0ddc1ba866a849f025414b830d049d2576908821892630dc41d4492d888e0f2248cc62d0b45243623c84f89213075c39f9211042d23fe03781bb01bd23de34987070aaa168247ac1bd02a5239e0cd8fb891c30594983801b24b5229e0dd82dd06a1222628f86fc909718e431b86de908f13a40bf48458a7a1b7a421c3570572469a420c1bf09e120fe0df9196907b0d841db483980be0ea241bc1bb00de286a176c2ed05ce19aa417c4b32279209e0198208904b111c23a48238e460aaa13fc27f04fa1b7a3f7c7ef0e4520861b583a8903f1ddc39e87230f6e01f400383b6903b1dac3db83ba8c971dbc325481b804a080a187c30f22f520668cd820a902f01f4409d2110dc51dc60d48770902319d4180480f8b560d841dc48098d26168a401c10702a520060d4810125b50a1622a80de85030a1436d82808fff1bdc1ab47f9805e082a356c6e324761ab23fbd2650d591fc618483508fdf499409b40b981e610b405c47e786d60eb21b8c37106de19aa3f2c07924561ab23f1c7070d2615542d147718e46499496d476183f61d843b847dd8eb21c3a3e9c767234204f23e4c15b0d591f1e07980b48f871a6c17c4795a57a1e5217bc69b05e10bbe177865d05ed1eee95783b88f73040409e417780e205da3d8c44326cd028e04880a28f5b01a46cf47ab80d2259a377c6af0ddd1ea604b92508f4f0a3c907470d80d61c323d2c1a324e11e8e04a92de8f430a449c4479f88864db20cbc29b032d1e7603592f08f3710ec95047998d5e4b0a3cbc6af22e11e4e02d91ac831b068c0c6474580e61d1209bc1a3026d1e360d1930289e70244279478b8d6a49023c4c6af23ed1e0e35791d880fb019403e407980ca01e203fc06500fd01ee032807a8103019404045fb8d6217ea2fec6b10bf917e635885f88bef1ac42fb44fd8d6613f227cc6b309f116563388594842f01a410b40ad812202b20bfc09302fd0eee03583ba877301ac1dc43f9812e0fe21dbc06b076d0efe03583be877b01ac1de421f80d2087a10cc06904310876034821c827b019c09e413b80ce04ea09ac06702690fde04b83f6892f19cc24b44958ce61252249c67309250ff604b83fc8dd71abc37543118d6a0c4227fc6b309fd13ee35984fa88df1acc23743178d6a0c5a18ac6b506290c4e35a83128d4b19bc35244918ce61242376c6af0dd91bc635786f08b2f19c42cb45918ce216422c9c6710b2505ae037816a8eff20bc411477d905e1e223bcc82f0fed1c0641f87008ea720fc3a946f9904e1be23b0c8270ec11dde41b877e8eeb20dc40747738f4e) (ReplayFast.packedGroup 6 0x14f4668847d09461084776806d00e23b840398eeb1de2463c2d5887b12fd25662b683b500e601b44ac88551eb13af630c807300e2169c2e3897f0bc2225a752cf7b079a3dba74ad2b1077d25668c283b500da05bc4ac8f5e92e715f4300859292b30f2c03683b500e23cb44358027002e0f342d58f5709420eb48da87eb92fe1fac4ac489d8b02167243dc5d50bb625ca43bcebd1e7121d60b783068eab1d54419485582de46123cbcba50e4518862bd85908bdf0a6c94243b58bde474c1da862100e201cc2e38619079621ac037919502de21541e7889d21f23a5431a8eb70f2e448242ac86b00e201cc2e3861900de3a9487e90870c6a3adc892879781d608cc147815b03464a1443d879710f9188603983cb10d601bc1e983d1232a05bc8a6907d095a056c7518874876b17bc8e983b50c420f4c1e5886b00e601bc8ca816f20fa056c43d85d510ed1886039806f210e01c487e915d10d6018c0b780e902b621dc43d88551c7a19fc414883322da1d942b7851f10e2157c43e91dd0dd618848d643b58bde474c1e5886b00e201bc03183cf07a222748f490f91d2a454c0b780e902b63b8c43d88550b620ed48d6915522921e5c37b887ca3d317bc8e983cb10d64652771cee312fd22768ca90808bdf0f2c43580db019e01c444e83cf07a2406481f903308ea1084216840d207a3e5404b843906ca00e4071918f23d2410414e85b107f225fc2f285ef0fd61a944ac882b073e1fd42c88972a3d301bc7fc8071203218d48118233051e225c75dc0631d76068c909518f86ca10e406d80d90b4a3adc2b584e9231e0efa44ec3cb10d601cc038806f004e005c80b8ff520720f4c11b9031113a225c8da83ad0996056c43ac87b0bb621d244ec5d51139172e039903900e2405c30c85a9112e171e2e586590b8d474e03991d323cf409c8f2c3d12055474e1e5886b00e6474c27384a123b13b8e3528ee3106547668ec83d3079e44fa8ecd13307a244e28e9c4cb238b008c00b812aa383442c13091189f6f066c0c98fb6876319dc1d84cd188fa14f466851b58d2e3a8a8d9c67d0dd546b6165829b1a2146a60c98f10a32f009c00b860f0c1a0eaa8cac16f0942139a75bc6911d6d464e0e58922a31f4ed41fb5189867647728c2c023002e048a8bdc1a92491294606c8a50a2ef0b2c9415171a2c645ae76181951dbd458e0cd81931d8d2e160098005170944f63848e10a15318342cd507b87161c543924fff80de01b47ff41338a3e1bba098c1330262490a824c6150dbd2ace1b08ab2a08b4c341544fff9fda3b94037806d1df3055c77c4fed82b605747f947d38fa6087a7dcc023002e04a27d9c6b901b6033c23a91d31f5f036c067860f08e93b8e3b2852b0add3b061ae877310a53af61168f529d7701cc038806f02b605747f68ff50b563fe275bc07300e218a42e5491d8b563b82435c4d710d607140e5887290d724740e3886a9d6708d478c4eaf84da0ac2724ce4910c93ab68118ee3046e404a30fc6890c3d3aa6119822f217d3a8e03980711d3f16042e44dc38dae370a1a0c1a506813a6e915813a9d270a3c3d6470d8e1a0862747c33106513a360eb829d04313a2602680ef01093a1e8cf83c89d0711541e449198e0a246273fc6950b5939f614980e7256539e68f1822287f30fe4311871b0f8139d627a817e8f7306a43dc4e6f890e0dec3354e6b852a087a734c1e904a939760d7813c943f14dc1ff8a1e9cb703bc0434e578cd6394e228837b0809394637f874b0bed39364db811d1689392608e88c29c8b20ac3fa85909c8318a434885a29c7b19fc34f4e3988fa38de34d866a9c6b013c0444e31870a38b62be85909c57052434d84d51c4f12142898cf50985388e2c0859a99d316742cd805f19d1107e30580ab0dfe1cec20f44f98a3e151427c438f871e0e7401a42a380360a8a135c60903f20a941354e1f9e5a43ac1e790ec9c3708548794e198b020f0c2e4495d92ba01f270ac66f0a562ef2708c68d0a351a8e34886a29c1b0cd42d64e078056088a701c75f0921254630589509bff40040ca8f889bcf14cc6f348b18c0622c24a5c5310a4a252a6fdc099003202740158209051137de04c809d050e0a0430a8da49be706547c04def8cde0cfc3cb4deb910607e44694de7813e026c2a9851691e723cc0ca88f3013202740c98f84983f149c337870f0dfa1d7c60f49518c0a25426f0c6150411377623c84929b8f027c04d85351b8d2316433811d118937667f481951ef9374e1f885fc9b8f11fc28c48e3803200ac10142d3807201e20b0c16105a6238c01480d502a6135c6e34dcf8132026c7fe819b1f59371e47883371255370e5bd828892671bfc39c859091e7026404e809b1f5e066c7ff48e98e9617e2169c16111c60b4c49988f3067623a2499c337067e24ca169c2d302c20cd43678693095e16825c4c439171137062c0866a9b7b0a246d2c019005608225edcbdb0bf1368604f809b1b3f12142af84ea92371ad4380416181aa0d440148153013223ac0b08da10136427a475c0990136367c6d242d391c600a406a815302c605a46de802901aa054c0b18db111c623ac34082b5025e035404c835112360cdc1698d9f06261e3c3c34dbd82f6026404d8fb10336400238fc71f106936d62a284fa9b63027c04d8dad890a14626d4c03900f6))) (q (ReplayFast.packedGroup 6 0x8c0e981a303420694823907910aa074c0d18ebd076a3c8403780730796036c0678475210e0f4c83e842d03363e8a0e9cebd076a0f2c06d80d9019e01cc01181d308ea3ebc40d8dc90eb61e5c1fa853703163eda108d28d01fa063410886f887eb0574074803b00e601b41fa80630dbe212c319882307a608dc03c872303363f347f28fdd051e10845d28fe09047066c7f1479780e6066c69e475b81b6033c1e58faf08ea01cc2168427085e1d6c74583d31d4d1d6e0ae80e9007601cc03683f500c61b7c42586330eb60a7441183d3046e452c3cb807890470a740ae80e900e6018c8ac9125174a208a6e4c0db019e0f2c23a8ebd00e60ed4038819b1f8a10b487b83d321f9206e6e483b500e601c440d819b1f89206e6e48ebd076a3f6c0398233045e08dc40d912504ee436240dc07310363ee48614fdb82ba03a401d807300de01e4391926503363e8c774c0fd026d372606d80cf0796074c23a8ebd076a10b42138ee88eb7453c1e9916083a7033c00b81d310f61d6a218c57508611d6e75e83b502ba03a401d875b25c601e40cd8dc89037005c40d4fb9819e0ac26e4c07300e23f1411b8fe283a715b475e83b502ba03a406c80cf00e6008c0e9819b1b923edc0c48f2106620c6c7ed835b05623f32790c0d9004601cc1da8ebd1b923edc0c5853303360f2c79091971fba0f4c7f14f2180e634f403683f51dd715dc36f4dc9832603640678023002e02dc29d842d084e3ba46e4896903153726039806d07ea37242184ee9819e005c05a819302ba03a401d80d900e601c40378063004609d413e8331031242b484a909d2156426482383630e7e03f475287249d7b01b403983b503363b5c036807300de3bfc0d180fd02ae4b6c3a3927b019e005c05a825d1dd23af47a24ee980da01cc0378eff034603f40ab92db0e824af40388f3301b2008c14a81db0f220c240c491a89d7b033c00b80b504ba01c4039806d1e663af41378f211ea208b414780ed05513af6067801704e602d2752c09503b61b9a438c6e106ad215618d81888b97005c012827f04050ed6039806d076a172c4388eeb10aa01c4037806d087e3fd47748f311dfa3db40b781b1200e3d3c31a8fb91d4a132475e50078b5608d414780ed174e0efc00680131d253fd60368023002e0f349858ef09e1b14f423e84a29dd721c42e5807300da25ac7ac485590aa3baa218c5770dbe10c48034eef8d2e1722751c28f1d453aee3068935879624d2751c2951e7925fe77e83cd1e0921ee23380b690e321ec1e988710b9601cc8ec807310aa40e24b7c2cb0f19256634b84c290fb0994056487b80e6172c438913310aa40c2438c5cb00e647642e583cf07a221c40b7903290e3172c1e783d1230a40ca2e5c5cb0796009c00b80db019e21be68484748b9725fc011801712de0ed42e5886f07a221c2439c29d014521c6437840d087e01c403790191ff2108421681b1207a3e5404b83650072038c43883bf1b0a2562438c0e3012e01c480c8063004a1ebc958872f256613cc14a825d04aa407a437c06d081a10fc06c807100c6008c77084211dda0d9477885ab0f361ebc9d983f709d213d40c58ede90bf090c8b246a780e601bc33286590985172e4bf83cb0b963aec2ba807300da0fd477191970aee1b7c06c80cf00de009c01180171dd63fd40ad8467016e0ea47c784db10f621bc0c480ab0662217a2e5c3cb00e625fc1da854101b6033c03784750856108475d8ff5206a06c421d85cb0932144c265807300de3fd40368eeb0a82130c0ad869310e221cc2a2887c8b9701cc06d80cf08ea3aec2168f8f00de10ac0138017075a172c3538ea31c4e294443d45cb80da01cc775809100de3fd4038901700c6139c0aa918f204218d481c903b046e172a4bfc073238a409c1e591c5076a25fc0368027002e0ea42108f5b081a3d7c1b2806d00e23cb421f80d900c6008c2d5879b0f5e4ecc1fb84e909ea062c786497f876a10fc1e58027002e47141d4842d084201c4037806307a247948a1907521e63f5c04b81b101c625fc88e918f02aa3bba4bfc07121e601bc83a8027002e0ea4210914300c618d48a38fb9053a36140aa897ea38b01b403984a123ce3b92813d1c5204d474e33491ad8cba130a8c7c0eb04660a3c8aec7771a621c8c0018078a2a7076c3d6514d852a4aea484c22f121145261628356a08321248df503786620622811c41107ed401e0678017016d3d5e1168e929dc7009c00b86790cee0eb26eec0db00e201b40138957a72a251e0418406926b24d44a3838312ad1fae2908ddc876b0ed477187ea9ddf12847dc4ebb89423aea771c4c523893aee0b78fb892df12840b78124876b0ed4465496b9ebe0f347ab487b80e6216e80381951f1d1fae1da87eb00e640dc81c857310d625bc2ea887a8fd70ed41e580db019e01c403787eb079e0f4481990191ff240fc2b9885b08ea1034210842d207a3e5421c918f0072038c4b685b112b3410431a902304660a3c75d47eb8fd6133c43547eb80da01c47708eef076a1fac268896f1de216ac43dc5db12da46d44b547eb8ae621ea1dac06d0ada0ed443589591dde21ec03680711dc23bbc0398eeb0ada21ac1e58027002e132c2568ef1079a16ac77483ad1d461faa4bfc7b325624684959800925b521ee1e580db019e11d4206806d09ce) (q (ReplayFast.packedGroup 6 0x632279c0e309e5286604986b9012e37348d88dcb012a36e49a48db71432375432f86571f4d3f7e35c86bb031e00c490f80dd272606dc04648b18c1622c2720c7051c81396e0268e5a9fb71c0c8e74faf816e01647d74fcd86da128a7e0c01d04a93ee62d8870c9f67145433491a69f5f007c02a8cdd08113e9e2d885cd11a93de632e83269edb12ac2e14f638dfe3d5e39d841a9ea70ae41784f4f8ba607e43048d049e9b00bc00d820894fb4e74000800d14f93c860f082269dd72f048ea4ee98cce17222f7c15b0bdd3b76075870c970b19a417a40bb81e602ea0f9c25f03e51c365c2870c9dab115c0df86f70ad539ae0ed8e6a9d77157c5f44eaf8e0e1682752c05b025539168a191470be644326eec3870b2929e634c85810b8529768d3826d2375294676e819b1de1266e1c3838514b925fe0b386aa81df03bc53c496d88fe14524b5c1b9025924d6335837110f7162401a46eb8cfa47d4375486f9b22096a42cc44f0a1e15aa42bc6110561215600f81228fdf1a5c2e1471d83760d5a37cd35b02fd0ed6303859083a719fc2bd8e450d3d018e03181d3076a1c741e887ef00de1be23f7c3cf07a201bc3f790808e3b018c1da806f00da1c7403181d300da01bc3f7897e8e3b066c76246f983363e9a2e5c53d094510c623b84908423148423c849080c7018c108830700c6132472483b488571bac8b791d484eb075c7ab406383a60ed4215806304ea10c22bac71d0d4910c60cd815501fa01c403687ef1db23b2c04b843908622164767443187961be403680710fde3b2c0398edd0c6a119c2d585c7232625b213ac3cb04ea018a13dc50f031509d621086f880c710ac1da81d30796036c067806d04f6018c13a8475084e24d41e580db019e11d4213806d079a066c76e43f58ca60c6632684c284eb05541fa857304ea01b42138319087e066c76d431980da0c64203c19b1d9d0c6607e807100da066c765886f1db509d606d8027080902d62ba8eea80c7074c21583f504f605541da80fd00e201b403180b504ea10e41b283191e623d3c7b1828f034603b48bb4319809203f4038806d00c6068c18c8f4d1e56266c165829b0e824a0c3738ea501ca075c79e8ecf269a3c6218cc0fd00e201b418c8f2f05221d6a18cc0fd10b109d60368856816b074c21583f502aa0ed407e807100da018c01280b51e6a3dac0d18361009237743738ea503ae3d1c79182750fda064c789427584e6066c76c42538632094a05ac40703a610ac1fa827b02aa0ed407e80d900c60d9421886d10dae1b7442a887b009202d41a882c50b9609d43a0818c84eb01c403680630dce09d44b581db03b23c524b5c07100da3ca40eb8f1684eb009413a8254816b033c00b8331016921ee21c80fd00e201b47988f4f10b30a3c3adc1a30eb5215606c802310aa25aa2bbc2030a9510c60e9840708560fd413d8155076a0f2c06d80cf00da10c42bb84751f5e10d429b8a5122c515de20385750aee136c0d188590dbe10e4233887a926b066c76a487b80e201b475d8f311e9e401c7b6485980da1b4c33b8cff086a24d2218c43901fa01c403688590ae610c46858ceb19e621be0d8886e90b310e41e580db019e01b423a8faf085e21640d18eaf10f603b47a94eaf80e201b47a9828f1e7121ee21c8d3090b30364038806d079a21ec7988f4f0dbe16ac0d180ed046a0a3c38291490f55101e06c922f01190fd606d806d004e025c1fa9395080d0fd6757809700da0fd421388579ed60f347bc43f587ea0f2c06d80cf00da11d442b84db086221641c08cfe9d5f02440368ed5079a3b721fac0930122025406c806d00460fd47638ecd063a06221fac093012e033c036801707ea02dc2138f129bbb1d0496d427b83a610ac13d83b490e321c4313427b8796036c067806d10f618e413d86dd0aea3ecc23a8a51085e458a13dc06d10f637744258fb901b201b4011827b066206248b1487b9a1e0f3467f46f981b6033c013801708ea136c1d4442b83a60f441e783b50796036c06786f90aea11d4215842f1e411be60e983d1079e0ed407f81550796036c06780251d5e1be443d84751f5e103477487ef084e3f0431a86391d2e45448aa86df08720d942d8829d07f209ec2f9825522213f063f791209dd30f441e78f2107961be407483d101fe3b8c77491a10e52066c39f8fcf10963ee413b8fbe90f7009c00b84db10f63c8423383a89e43066c7ef487b819e005c43d4eaf83a60f441e783b5079613440388eaf1da3066c7e34ebd83363f02757c0db019e11d4038842d21f125ae036916290df0a3c3adc0ed1a61084e38286de84230ed408d8fff03a601b4109821112d5084e1da806d04221fbc0cd8ed0842303a403991d90796074c1e880db019e009c00b821122861084437421183a60f443ad83b500e243cc155911d0e7e433c037907501fa00ec03c8063012e10e41b28eaf0e8206340d1821104264aca757c07121e6033c0318ea51d5e44323adc0730eb647626e4c1a3104703f496d475b876a01bc1e58ee301b6033c8cb882308ea10b43ad819b1f41208e0368179076a01bc2bb85750dbe1d6c0cd81931f420fd4821481b83624b6a3adc75b07691fbe0678017085a02da3cbc3d31d151be607e86f88eb703f43f746f98fde0aaa1fac0d9019e008c00b90370169074e06c807300de) (ReplayFast.packedGroup 6 0x1c028c9c17509f938e65a08b45161e2bac5a18b4b16922d342a28601067a1e6249ec619248d144615c8349064d09c6288893d01ba4e4c1bc833104e246c471c81b7037646b48d34e39866203749c9837923620c9c195865d1c7124f61988271127a0cac8d3865505722f9c3828356927b1aec19882710a2246c40c5803105824e4c19390472325018e031893ca03f0cc435d92609f674e9c92481ff05051446138853706623ecc0c2901f0a22497c037807324c60c9c6658356a4c70cc429b8fb300e601bc28891aca4c3109c4258286a4bf027c13883ff0a6e0cc47d98185274e109c14352578d6215f43009251a33a164a927cb1d1fea230c58d5249a74e00d40598286a03f0cc429b83ff04e2027c888870517ce194c326901f1a29491e358857d0c02394268ad3a71a2a037a921c8cd039622e2920c581246f1a5c3354be78d762f9a918c31904e1426635b9230a05317842ea8a8686333314814831893fb072c4fe502984a2027c66280db2482120c8144fcd813e00d40918fcca0533314814853d04a219e435d83310dbe1c1492080db2362132c91b9098a483007c90850998246426291bd1b100620b048c793931d1e03741ab5099813e128c1b68035058204648c7871d1d1d40a61288cc501b6027c8148483213148c6349866aa133331484c49fd838a27f284cc53d2052108425181092063132c09150298036007c0c580dd27252eee33e8bba89bf19bc3388b66872f14f41cb84df0212128a662c47f0a7a1454814825b03c607c4662824107d2119c8184ca9985a072c6545031a06240ec493909897bb1c145ee50378e0641f2814c3ff08021ae429e8679013e0cc40c386df016211fc00b84df0e16244403181cb12792446031891089bf14f41cb84a309be048a058c18704a20cc423f853d206e00d405883a1094603e4814522f8662036c48c85a1063e0d34914c46b127d489e07b808681b7009c06d4baf8c022eba912c3071bc5485e342833d0dd9036e06d9392a41f0dec9c94319888a483a138c31904e2485a911d21904b548869c9921d86f6486e1b6859aa43307c40f1859ca42f096c019921188b64e4a907c25b00664e4a906c3991c45482e1799207836a043c0c55205867a2bca8fec58123d947de26b8126a3eb01ac05151ed8d16170a8f4c4d706f200c433a86bb0d1a130c73782b902a5479e2bf8cc68633116c18c44f988f213e28f2c6931231476601a82c1239f122433551c58d1224628ddc4791752473424851a98cca130a8cbd033164d411e48c8705208d464e1ab918f8912053c665518599c220aa8bbc665029e04628acc14f22a3122408c514b8a8a4102899c05f04110c66138914b2266108c9c9809f055e0de419886bb2362212c32a8e8f11fe0c62888c6bb069a44428a5c271272600c41bc83310d7646c40c581b52266108c18c884aa26709c49c9836d06f6094419884270516166c89951498c023082899d12127251fa63eb87e899db19d46765121803e0822888c7050b42411e32686dea07b2c540e58b58a0772c64816c1cb16b940a602d828a84e314dc1388be8909321248ea4d1187462f96100854a84e3119c1384853a04a40b437490288d4f19bc3398b4a84e305d4353827117ca0fa4120903116262d7458082410e0a1c245b08b5f067619f418a876f10a61bb430d8b5b0b0210842cd4be587fe027c465903a84e31a9c29b86b917ca284c68886770dbe09c421084651c36152a688c3e9048240c25e0c0671a211a9e213903d0d4e284c8238bc0998f1ac46635047884214dc232859b1c3719648234bc184821194382870907d2386a461c6af0e0220ac8df46a788421b441ff8401013e230c5e086a70b3522f603188bc978309440c39037006a03e4100828a923f2f0471e48c387fe027c48f88c32075247e33983ff0482027c1f4846b123e40da87bc67d22f142ae346866aa13b20ac34f49d1838e274284cc1cb1629247e0e5891e926f018c49b5095968a2d24493c6712065247e48f9033124d42060e58b0ea07b2f9421084270a6e1ae41208465207a193432c86df04e2152c1f4868d0d26386e0e58e1aa07b284c35c903d0cee1b7c13890470a9540f68408a130a221ae481e86d710dd40f635c86df0ca2421c713903d0c6a171270dcb0b162a2c6c7fa85db1c35421e0f4825aa103007412d507d8d12168283cc1090255411e2c08e26a07b0a2c0f1820897cb144429b83ff0d72027c19886df17ca40ee235903697cb193480f4be197c2186c5f2503196b22c1c8188b5ca06f061406f50318ce240c2819c6b1206318042be8cc6a04f1abc810c67d1779407e03780730985405e99686a4a00f19f4340867b05f22bda7ffcb670c022dc27facb191f4f180458a4b078d6a1ac45834e7da2ce2bda73acb1b1c36177451545fb8d6217ea71cc1b5098538c635786b116e5386e58d8b19162a2c748df857d178217f21fcc43d07f1107e298841e9a8b12c46a2424f8356093a0e9c5cf03a5370e3698dc29bbb024473e4dd58bae386a6b2c0691ac92df60d88b7c868f0a5c1a3487d8c023772021c04310f937360d68e749b9718047184db98cf238e26c0c4411b01328e28f8ca28f470a5c3d147a181da1e823cfc1b30f3d1e7614c879c8f3701ac3cd48598372216213dc1b904f5165630085949b6f06fc3ff418d80ce)))) (q (q (ReplayFast.packedGroup 6 0xfa45b48aa70c0a1bfc3a58fc116c61a649148b670a360bec95cc1c5136d48a634e92b88a2338c429786730e12144458e8ff520422c6a288c7090a5e19cc1ff83e9257240cc36882b90482144438581cb119648a295cc52f255719cc5b48b67154e19f43028bbc9ca31a242d14add8c323942283c35d0a0e1c1484a8add24c239041f48aa116622d245a28b4715d6181429886b10ce24adc9558b4aa56f1a1c33885cf0d412b76283835d1c820fa456e87c58a5e2cec5558acd16ca2dac1c380ab0af610743e28779076a173c2e88b7109a62caa56ec70524c2390418483e90ec231bc29786731c821c149568add255f1ac45b18b670afe1bfc344874b0b4618642fb52ad967a2cdc955c689127a168a3b0cc6f0d6214bc339870110564a9c3b0916715dd4a9e59c9197166d074e5538a9f03a62aa2283c507180f14bc60345078a0e2d241ae90950a0e0d7495352a980ae02f2953c3e9254d4a1694285c2a54f31bc3588aa116622d1405586711ec54a963378bbca53f0e1c30186730e1e1bf481987590ef21074131887c8a0f0d7428383e91c6242545d952898dfe1d2c7e0521983ea227256ec67315b931be3008c6e8a0f0d7484a8506a33f4a6458d5095a49215de019801f0aed3f062bf861b0bed364e0e58aa4991318143018a9e95bb0e1c3588e568a0f141c1ae92a10d620fa456e92a10d6219cc38792470eb2186464483870831322659e87090bf718ec284c0f90561141e2fd926306ba0c241f485070dba142419591a7066a197433392a119123de43b0c6730ec240ca644c6b10ce62da4553867d0e02364c4268b6319121bb2283c35d0a0d3de63398b3f2512491c644c6190b85141e1f492630a0e4a84358830915ba32243b0c3870afa1ac4339870f0dfa491c3ac87790532107443e83b5015602a40ec8d290bba1d82644c6b125422b741f492630ce6027c59f8b0d2512491c30c8c890b8e18ec22280f9080a4e2c1bc81850a2932263858c0b83962cd256ec67307d22cdc55380ab1ec517ee2fd8add180f14c45984add8a5e17ee1f4835d0482301c2fd8c0b21292b3656e86090c0e2b3256ecadd0c163222637c6050c062b22605c35d180e17ec1f492630482141a5d9c6731765301e01782548a0f38c4339850717672aac5b28b3b0c160e1c055870f0eb210722fdcfc10bf600cc2bbc37b06da15da2fdc4052432467a283c6730bf50d76283852b17660d742338b42976714bc283435d8a0e147419886bb06ba44445d985958a5e14ac2988c6e86bb1aec19885070a3a33b4605852f1ef2301c35d83310a3a33b4295853118de31dc93886550cee0c9c19a8595106a1dcc1ae82a105060a1c23991af80ae02da605c50707d2090435d83310a3a33b42978c7118163de62988c74980f14c46034c718a6231ca605c6bb06621474676852b0a6231bc63b92710cee31c45d78807264a16568d791be8a0f0cc435d809f04e2141c2ca8ced0a120cac8d38667057e0ae46058357238a101401393a701be03cc1434c0b81a20374202801f06da02dc144859b041116562ca833104e2141c35d8c0b0e0a3de41a68bb325232c3c0e58b42981716545a482710b2a498c1f48c0aa4374c9c8c04c0b961e1a9c5a681cb168649c432686510cee2d1492386190c36170c5a34595866209c428386bb0b2a1c147bc834d1766302c81d518585420a0a605c6bb066209c428385950e0a3de41a68bb3181538f641588050bee18644044bb3813e14cc8238405004e2eca605c5950a0e0cc43828e4104e24a44605867717ce14248d3865d0cce246490d84049817302c58d8b15161a2c5c1c385cf230a38f2948ce4125224a660e58b5ea5231ac433981cb16b62cd433f9298a4d32bbc57891978b9e38f22cac271252216545ae92710cee19cc5b28b7116e62cec30392691185302e30186011815165619882710a0e4a7c93886770d6219cc1f48595232e4084950c6030c022cda8cbc6b10ce60fa459f8b69070e465a94fd29104e21ac43398b5f16c22cd433e92998c062ef2948d29925214a7614182872537015c07980b6a53309c40e58b1b163a2c34301867d0d6219cc5de52978c362c5a948c1cb16313ffe301860119151656358867316ce3ffc59e870f0dfe0e1c3ac8739083a1654945c1f501420a22944cb3716724a1e30d9246a50b0dec92445078a0e09c493b5281981e072c642527d8b0216742cd820106da467c2025277888a48742025275966a49ce0e58b0ca4e31c2c2998be6a4bf12340c38514a493111420251978c0e395e38787590831141e120827106620fa48cb85071cad074e1c381d29caf390484a92490ce6497c4938b3b16d60e1c30381d28a0f1c1435d86750d1241f467685a3063e141c72b526186961a542d0525f966e2d948f38b62981b30340e58c82a3cf180c8f35197848209c419886bb07d238c484a867324c233b429984d3232e135c92f526f823a26aa92fd095207619cc92f90330e1e2cdc726875f0702125a930c3e904e2090492490950ce638c493185fb16ca2dcc59d867d0c0e2ef22fdc5fb24c240cc30c85790afe1fbc5b1526d8d760ae468f5205a40a2dca934cb650bba28ea2fdd25f0bf5498e1b9844d08094986663925f8c06249c59b5197a32e2caa924cb67124e2dc2138c42304e1210e0c588429ef33de42d051ad8c02) (q (ReplayFast.packedGroup 6 0x36c35d809f0662395c5f39047222219349178d1495e3074c1ae8ff50f8a479438292611c822bc28f2c60f04e13fd61ae81d323ca4eba7bcd19d1c591d8638d87b486bb074c3b086db0c22183c1ae4f57844617321aed3af01ba1024018803304aa0d7264dc5210a4e326a7a7c3850921395e28e82709767017c1d64b5d88f23392598c1f922f128be15983268f8b14842938b4e8ec3074c3e286cd0ec124de2228467275d1d863b081d30f8a14bc33983e916a638c45b98b65155628bc304883b0fae13e42338b5c8f8b074c297827108611de608e89be8ec314bc0e98937086209c4358852f0ce646c41f487610dfa20ec3bc87cf0fae210c3e292470c321114233846527260dec93391ed253249ba49bc6b10a5e19cc0e989370c0210c437e8779257e2cc42328b0a9663072c232846716492ba632e86670b852a9e0e58b4e86bb062c1ae49378d6214bc33981d307d210c413887610dfa20ec3e787d70f8a210e2bb92108f8b14bc5a88b6908f213e45ac84d11c9a124a3b0cb6d0d9b15dc2229392886311149d7435d90860caa0e9c35d0bfe1b3436986d90c1a183c0e9843124c21d845a48e410d622cc45a28b4715d62d2c29892b688630d74308860f03a62a847188b310a6202ac3068b450ce2183c59885ff126d074e1ae860f0c1a18441f484311c82074c3e247618d761a2483e91c50b46101472983790a2a0c8433541d386ba10c41f4852f0d621b3472086730c1e183430885ff03a61c044158761253e4a9c95647618a5e498433983090ec24aba0e9c52f1c8219cc30686110d9a17fc0e98aad0d12168c51dc6191fe9074e308860d0c1e39042ff81d288630d741f484310c1e18343088a2f8a5e38c45d9493787d23d8a218c6b106ba183c30685ff07d228ec2188a2f126e14bc30786b10ce617fc58686fd264a072c59a9167099e2cf2517cb3701562cdc2968aa6886328ec358835d0c1e18341f48a2f08622ba449b8aee886328ec358835d07d2395c49b86990c1e498c30683e90a5e3de472984309caf183c3068b370156183c3068b370a5a17fc1f48aa79eae4a12517ca2f14770d74308860f0c1a17fc1f48aa7153e0e1c29686b10ce6395a517c6b106ba183c30683e924d20fa41ae8a3b0d62183c30685ff0afe17dc403874b0ef24a147a78937145d4a163398b370a5a1bfa51dc60f0c1a1ac451d861b24d32ce449b8b6294771ac459f8b69126f14b494f4507880a0de433544318d32183c931928486bb141c218835d0a6e1c1451d83ff013e1194235893701bd28ee0c2834d0a2a196c2d0435d8862141c29b87050d760d7433b831b8dbe1a4c75d831b0b410d76218850706ba28ea914c57b0cfe4c425efc34d14492aa638286bb0be2168c32d864d17be145251dc5370e0a498472086bb15522d945798b6b147641f4676831b1d7528ee2bd8687155618245b885cf22f207e451d4aa98a5e19cc3828e4107d22aa434e86890b4618645b68ff5a48e4aba5b6c6010c0a2a9a554c52f0e0a49847208aa90c0a1ac433987010dfa20ac3bc8ff516ce2db47a78a3c9feb459c9344af18d6214bc3398af116362c547fa8b17196b1c04415919695e314bc55486730d6214bc3028701105632d42328af124372cb45b385d116d92bc6339870110562ef48b3867f15e132d6352929895531ac45568aa715522a5c30092b69827167c2ce83a3196910c6283846708612b4e0e58ad2940314ac6094431a522141c23384308a2307145004431886214445898b1b240b071c26b89aa8a2338c435d835d0a0e14dc218809f24be144429786770ce610041f48d4d1b26072c5af8b5d1196181438786ff0ebe1d2c7e08b5b113a1a2c711837f0746124401a8477233535360e58b6088630d74283851108ca14bc33992050862364c0e58b5d164a181446185e1146910c671886770ce61aec5578b73165e181438786fd1a9a1d7c99282b923be2dbc2c086990b3619ac1bf8430a40b14bc33983e91c622c7454d8b190c0a1bfc461874b1f822c5c9068b0b0bc228aa6e0c69b1b8133963398ce49a9b19cc57b8b610d02149c5de45118a0e0d7429786731c6214445558b7316ca1824380884d1a9a2bcc9148b710e122c64902921b242d48a629786731c621bf4992916715e535365b286091a9a48a45b8868f1632146c17d81c5137548a6297922908ca2caa914c6730bb6230a6a6c6730a5e1c248108b708a2338c41f485111a9a48a495586010a5e19cc96486fd0f9e1194937c52f16162c6c1c2849709ae49ba964c52f0c0219cc37e877908ca4afc58552ab87d22c54914d2290a5e19cc923846725554b06334832ea55719cc29786010c3218ec15092c1230148a6233903c9a9b38c429786730e161c249148ae71fea353458d52298a5e19cc95586010dfa4c949149298a583072c576833d16c148a60e5916715d91446718852f0a2248a49608b14a52f4a5c58e52c18c0219cc37e877908ca4b0458585df14554afe2ed8dcaa4530fa491492bf0c0214bc33992470dfa1de4933869908ce4a6428d82fb258f072c962c1c513694b06232867324ae372c96081f914594b062328a9ca4cf499c960861b08ca2ca46e592c38bbe28e2960cb6f1e9e28fa933d267155d4afe29781cb08ce2d8495f85db08ca2c9295fc6010ce6230a95dcb610c362d6a914c52f0ce6) (ReplayFast.packedGroup 6 0x1672639c60d24312b568e191d4958b2b14305860315a92b16639860515892aae6448e5715553ece23c846e9f5f05243e14dc188f245ca6dac01d00660ea2641c6771b8132063588c8095b311e46da4ac795b2180c3028ac695b3320c3058ad89eaf3d5c2ea85d714bd3d5e62685e114e92dbe33f8b6e9dd714848dd4ec1857e0c9a5d8c67d0d0219fc5d84b538d661ac45a947e98a3e15bc3f484fc9ceb19bc80b4e578c162cea728c3290656027415f4e3d813602741954e3988fa426215fc2bf058200d268ad2110869331641d87d722e5084e33b860d042533061cf8ca586da1012571c6770d760afc2c2866a95a32b8c301860515a12b8e571860b1925328e3068cec993b3b043764c9b8c264832642d19b0405320635786b3194931fe15c834b06512d763598b5c926f1c0c7284027804e24dc63f402781b614d463f847f24be119c0134c7f80c640ea5efc61117cd1c3e306859e86331aec18c406381b6132403144318862148c28f8c84886332742948c7e80c7018c38784309553072c58d494d8d321624335470f81b6018c387848124211c3e210853d094611143879392916f32cc0e58c368f0f14ac2928c9c8ec7177451c474d84aa469a387c031003e40c2350c52b0a4a2d3a2c9c5db149d0ffe34c8356863719bc3504319857236e2031c0db08fe14d492f80630636164c031c06301b60c641ff8535073e2bc423286bf0c1a0fa4233852b16b61d8c2bf882b100a3f042fb8b610c322aa21ffc0db08fe14d492f80270c1a425430685350cf20fa45f3870f0e0a1e1c33e86bf0a6214ac4a68c808633018c06d86b106321d3445b809f07fe11fc29a851508ca0614235891101bd2bce3379020916f036c1cf8af108ca19bc23386fd264a072c3b1cb5b23be2c923a6c063063218143a683ff0802183406d847f0a6a14540c2925f013e22dc54d923106623eca3a6c31900c61d343b14af18c1a388a3b1c6050396119c552474d81b611fc29a851508ca0ffc200860d030a497c04f8331198a22f47d943978cfe32b218cc0db08fe14d492f8515004e19bc03181750ec60e5c18c470f8c1a2bc218cc60d0d6219e41f4870f10761d343ac873706322f9c3828b1d1f822bc458b43978d620fa4387883b0e9a1d6439b8af303960e5a579c60d0cf20fa45f3870503962d847e08b5b15e322740ff927c947716140ff859c8ec7180c93a406381b6018c23f853524be0c6c2c9c467233d0c6e58d80272531018e031876301b611fc29a925f15e21afc2958a3b08ca183c23385350cf21aec5528b250bb6164c18d8b608b2715f48df882b0fea164c0fc8a3495e3009c49e431b8e0a0c6a3b1c06316da036c23f85350a2a497c1f487630c1e2bc42328b0b162a176c33792470c322aa49274af18c1e19bc29a86b107d21bf499281cb1476491c30c8aa908ce30d45b04a3b898a2d623b1cb6d0cde05d435883e9004e1c3c3a68759072e072c18ccb0d06322a6a013c445080a00cc013801f09b63f321cbcaa5166a0c66055841d033a0dfc08d84a2816314ac5af40638ec6036c29a847f0a2a0c6429583ff0802184429a867924e211fc04f80630162407a031c017072e018a18cc7630c22036c18c86110a6a19e480f4a2f8a6214ac64247db8a5614c460447878a5614c464347638c22036c33c9271233e036c33c861124e224f429a8be70e0a0d7426f847f0a2a06143b18787162a498c19883e9248e249c30c929704820d5c193865d0cce0afc7ab47878cfa19e43089271127a4a84931853517ce1c1419881850d620fa40e58b5915da0cf495b8701248e249c5ad861904821e1c1ab8a2e8ec7036c33c861124e224f426f87db0ec524f6295853116691d8e15c80db0cf21844938853517ce1c141ae92a10662497c23f86bb013e0fa445b8b150ec62c5c34c926d0cd610142c480d3006a3ebc3668289048239d23edc2b90c22036c29a867917ce1c14938833124be11fc35d809f07d2072c4658b59248e249c95d82410d3249b433584050b12034c01a8faf05121b3629a847f0aef017c02d84a286bb353458e42718a8a1f6c4278ca323ba05d466040db86ba036c5a441d38c1a15da06dc1d315e2183c13886cd01b509c6578860f04e21c2433a8e5717cd036e1ae827103a62d042928b450ce246c41f4844527260dec06d893d23d9036e1ae827115e21c240e98b410a4a11145a286010ce21a741f48b4715e628ec06d4af38ce20fa49438b4c95e3074c9d7827101ba10248d891e88f0f1e1c168820f0b8d25367758fc0923f0ae419748438c022534716427183a624dc13847638c023f042e7891e84e30d745a581d307d209c43828e41168e1d8c8238b448ec715fc3008e3d232d09c60e9835d16822d0c28f87630c1a10c413888428ec70d745a181d316822d342a28b4b0cfa147c35386b107d22d1430086ef206638e4387833504820ae43b19193065d0d760e9835d208e0d7438281d323622f7c0e9893703a60d74720870524c22bc47fa8d1519362bca5b2c6090e012bce5a98b6515562dc45b58af30d66182495b5047a08e34542184af183a624dc5785111870a380c716507d870a372c701ce030ff5411e30686cc95e32bc4306835d03a63fd468a86cc95e30d7438281d323622bc45efd07d238a0d348f4939281b7036c04f8bdf0be13456307870503a6))) (q (ReplayFast.packedGroup 6 0xf49df53c7847e02029e2c03d00f54de61199378a78708a411282e123c54f066c88258a61b4c34153501185360a5c80853bf847201e29dec36508720ee29ddc03900f54ee62228ca4a62f0ad41894fe98372062276fcfe902b63b7a96ac03300624b524b1c0f712c546ae30a859a8ed707a41114129809e04a2399c0f907ba021a2f1c5a91d1a1dac39985e298532e9c1dc8a05801a004c3d647618ec230a40e389d88ec3072c0e28a048c47169c1df87610c452b3e29985530a292b2629a8eba942f2b2450b4acb80be082a564d1ab159e175c2ee85e115962b2455f839d87861a5c2c08af1073a395a8d5ca170992134c98b439d873a46ac2e45317957e17642ef8acb262e2b229dbc52f276b047424b50678b0e0f142e44fa9a0ce098c7d453ad8a4a1c029d4c66f0a62405a9d1c05f260523a633888e89ca301bc728810f00694e862d885a9227d3b761478edc992332e43038c90802b0d8c02580148e9f01943a7539f813a0264140887ea73b06c4411539981ee01b40df84eca72f10e41b283b6a72b043c13d5391836204f2201c0f3088a109c05b801f080525b629a896ca71f1a34494538da0e6056c7ae42d1856a0b423c5c1750f154e26242855f09854e1e333865905e94e0e15a833705a10e6e306839b1c454e062df8224868f06ac1a34dc982ae3722953c601254d4866300921884271adc1094d118c2e3442716c6011c59010e07380429df314cc77c4a3b8c2a28ea9bec6af17e14dee8d8808c8263019c098415f8d66057a3d8c29f0f614a0e03392829573069455c53798ece1ca403c8005043145ee049917aa6eb119c2024b658ce22d929b9c5230df94dc6306936fa4d21a8a9b6c05d075118b631680de8ab3156448c47838a8a1e0a9b5c05301114da604c809f08694d9e04d809f0a314d960a782f4a6c74bc497c535f8cd233229aec3c70c561fba9adc65b0cba04629acc583072a166a9aac59f0b3a160c1d44b5d8a422d72600cbff0c3630029a8c6670cb20bca9a7c5bd0cd5270619d89c0986f1a642e44bb5976a30da9a5c58519114d1e15c91e0a2e71a6c8b95343968608445a7534184b60a22171c2e30cd509a612182689fdb175c5ff4ef98aa22fa2772cfed1df23b924c5c5e1202d0d9e1f7898b06cd4cf6268830697e31ad43588bf0a39f0e5424084a2a2531a5c8e748a9813602748d34861a25244dc374913a80ef218443f807711514c0e04f9302a67706fc19453398da218ea993c6b9264d4cd619d8312a6670844588532f819a0ac2996c4050b0633a2995c2f11f5e0c1a994c5e10baa2a3a993d2f11c6f121471b5321839a145a98ec1d308094c661218310a62f18345789033113946ee06891baa627319c988cf4b0c754c2e7a58c66a613017c2cd52359e960ac24c5d235131609841f651e98cce07948f45305836a043c0a94b99805e2e62981c36d0069230e33788c2a5ff00243bb52f3a5fe2ab2973d39501193aa6178816905f12fce11291e088a7114c1e44bb597e60cdc5da4c67a5e618ea5c3c69925e219aa5bccb8725cd299e19d8b78949717cc1fc4a4398ce175c5334a4194962904521422d845a3c6c75490b0a5ff2c241218b70a5f712b48cd52f98d36473a5dec66f17622ef2978c2bb25e14b2603892c88173016405c42d985b219aa97ac4b5095219aa7a5c0d30c5d08b61168f4aa5e7112c23a52f1857a00d2977c44908e9292e19e833f1495479633e91e4885719f421552eb8c821242974c30702f12a4e2eb8a92a5cf2f0c19f8b96993f321c1f88c9ea52f4a5c58c4be38c3632ba5f0cbe117c508b611c822d1e594b967af911d046643ca970c69b09120af433552df94724b762ea8a2c8f873b542b581bd0f85478634d91e0a5b3333427352d786760c424e5c33713953d2e8718ea91e954b56161837094fb01ac53e4b87867a0cec5c352d182a2332a086c10b021a19aa823d0470a354afe95f90e3046e3d2a1bec48706f94b3e49492cd911a175c49152cb9506085465552c980de03641aa82ee8aaf155c0a884c296df1a7c8df8b6ea57f08d411f8f2ca577122c2024425884a1b7a95bc3851ef14abe34b85c4a55b176c955c5dd1459433618382f4a17342e486885f3219924fe2308473127d4a9e2be85f6a5430d2c35148f7869623da94fc6990b8949f61c3927ca50f1554720528585fa146a84ad095107549f61c28c4488d30e1c1c28c3a88b311a422c80de998b1ac42918cc490f71a5c335858710f549d61c884a2a4e3192427d4b318afa180459848498cfa2122598c5dd166149be0aa8304a4db1c142d052698e0a18a472088410c75499e38285ac9cff1c1473f52578b9e177454051d18e0a47425d7c80507d22eba917c6b1245d493e17e861e8ff3016c3fc523185f6146a917c3f1253d48662be85f89ef31ac47bc521183f22632906c385042123a637f857d11d147c610a85b298df00740178128850b01cc142441987e21062566cc6f15994676338925690fb1ac4339919d10f947b602a8128a3d3166c02f8202a3cb47548b786eca377037423a50278cde409a8c9c44f275d45ce243866aa12b1f5c27d4c7d8d661ac463e504789ca0bf281dc38f0b3540ce02f91f1075140c61ab8328a0431c0442686f0a03f12143354ff5889e10122a6c5810a993f361e187ee9caf183444e4c898c1a) (q (ReplayFast.packedGroup 6 0xfde4a085df11310836016801909a613244a083ad079a3cc20ccc02901aa00ac113820d1dea054c0cc824589ca2372106c02b044e1b840b08f370dee0274794809b1e0e3cbc14b81a9013e3cd421c80991d9601ac04781990796240c9cb4199805a006445f85d1079a25dc3cd8f3082c3026c78381a9013e3cd41b28439005a006427a854f0fc21f7c95893b3076e0fdc1e583cd081a0eac79840a98d261974015822701aa027404d8357065e02a4477897d130e242c2d5833f1e5d02a60b0802b044e035c04e862f015206640e685ab11da260c19f8906839b3ca42f98f3a83333d042f98f68815300ac113809f1eca3c0479a90fb059623b2052c0d51e2e02941ff81cd033202a409791a90b92029478b8f1119f23c5c0e6819912ee26244b2889f0bbe251423689710a8a3d720e6c09f01363dd478b80a5041a1ae406b80d50042033404f809b039a193c36e85010d2e0354122866711520d52122c02b0b924f94335420d813e026c29985190cb619942e48f1108da1c2c28d8977113e177c4a240a98b4a3b5c05484af0332371c274809f1e020d9421c80991d8a00b400c809b090a0efc5ca87af075e4ecc8118efc83333c5c06b80d5199d02a60528f17013e027404d80a91e123d1c77b8f4909ea0832054c0a91e2e029406a819906ae027c16e8f5a83333c5c0528ed70332083606a8357013e026c34c82dd05d630dc33284eb19f225920ccc3650872169406a809b077e1ed49168357058a0bac7358f0709ea3cda054ced701523c0a098c4a1075902a604f8f0106ca026c779843f09ea026476285a502620ff41fb840d082202a44a98efc826310fc74a87bc8153027c78080991d8a00b400c840d08223bf41d584dd075d029678b8ed700d6027c04c808f005a006404e809b11ba138447c890f048a04c45c680a91de63b1477b8f031e0213d421f8365014a0fdc20684111dfa0f841d540a5852e0c343e087bf041a4d5c3a8873d1b9a029400787a28153138447c890f048a06bc2d2806b013e0264047809d01523ddc76d8f4908720a5c0cc8903a56203949594199813e3ddc1b28439077d02a62d2809f005a006404e809b087e02a47898f47061a0a5c0cc83bf077a0d841e58f6b0f3713241d641998136027c7898101013a3d1c04c8ed90f5e1ecc95e91a11a52206c791819902aa1e4a054c5a50132026c3cd87af24b2240c0548ec7061a04046e649038f361ecc38b91a1087e06bc04e809b1e12040427a87b91e7a0cfc2a740a98b4a1e6c958843f035e01ac047809b052e02a495980e71e16381c123c6350b8d09162d2809f0132023c04e809b1da63d947878f4102623bec0548f66826315cc04f80d7005a4b9c06a80cd013607342b5853709a611d2054c1a902020d9421c84f516fa1e6c6c487af0f6649649d991a11b9a0fdc96d8245048e029c054813091f31a2c67c44e18d1633e404d809d123e0bec77388df24d62414445886911f2177c47d84e1039e240a935c33b11753b9e04c8ed3005200640cd81231dcd3c5e78b86a29e7f027404d833106553c5e78b861f130a027c04e8f3f1eb618a42f98f609e7b027404d8f091e9204163cd81051b993c5e314802b24d6171a766cecd1e2e099479e4f1181aa0b6c1ab4ed781363c4404c81951dad47f64bb85d3113d254e016801912a60ebc1f88dc712c93dd624284ea9ee33dd42d48f329e8b02747a2809f1ee23dd42f9898523fa25f2609c6131825507e019803105855076309859aa8371ac430194198a621c025ebc52b0a5e2f5a7f4c03109162e547f48512859f1adc1674c198a56149460c4be58c2a0e945f240f1851203c405b54178abe202291ec26f24794cfe99f84f2a827504c5a5464f8daa193c0e6809b01bd50560f09380a8270e1c59e541185fe39c2a07c4291725503651a8b5903f22a92413c05f104e0eb2a05c19b1a7150260cd8d32a80f066c68e54058cee014410481e3040a1b5c3698e5b08c60a1aa01c19b1a8d50061fd9396a7ff075c1478218a7fb1c8c03c53fb88520eba9fcc42d17254fde33a8b2ca7eb009c2894f798c023de29f9c56712314fc633b86790fcd4fbe32a86d7115205829f6c3dd1cb54fae26184c71d054fa634286af067e47aa8f8c68723e14f9e8799075059644ba285c6b523010de61bc850b272542765ca896b92d6144a6c8cd9104a9383630c8e0c99c3338484e53e585ca088a9f1c61f27c34f8425585c6a7c30b6c73c53df8c521a449b1c3c30b854cee30a91f2a1cf18542ce50b3a6c600d238fc6930ad21682168c33f0d02175c168871f237d3c960dc933a85a308541684877a16621dc79250b3a16608cc11790c6a16742cc11c90e69dff019477f46a98d520c1a77fc06700d63bfa9eec4a91cf12e3e0f08b8ea61b4efc11c930c9fb724dc4208fdaa7b715148d953d98db21b7414353d7a5ce0db404653d5867e0ad418853d38c26167a9e8c42700aa02f27d8c19b1f613eb60cd81931f5944ae89585ab21d13ee62208fb8a0f700fc1b1841120f64f3e071807ca7071a1c10a9382a79b4f3411d823121c54f3685f823521614406339852f0e0143ee9e690fb0b4e44029e6c5ab0b52456a690c193033634827dac19303363ed27fecffd1f0540160ca90049ffb06547fe4fb183263ec2805cf95032a402a9e5c1f916cd4f2670380dea77f) (ReplayFast.packedGroup 6 0x2a410182ff27990da61cd887f04ba086e00c802b06d104961cd825d10fe223c00c802b024a0da44924125819a0e6c12e82b1004221fc447821b0cde13bc2f082a510ba1a2c4a1897d08ca1a4409289870676142a345c6b3013e027430282430d82441c3b483f104d231cc39044ef8612035404f809d0136226c44c860504861a4445283550676443c84d84ef09ea1e621cdc88310fe223c1cd868b116a03543f08f3f06ae1a4446b468b803200ac101868a873700842f0839b11b2180c4608465117d1c864a08465129d0e6e46c887f07361a4444788d687370c2406a835511be086c01085e110ba1acc337883b25a61f5c380884d111e21fc33e817b0e42224c49289130736245a449c09f01360cec66c86ed0be6429a390cdc117521c8419d8cd90be61bb2448c6031989223e01085d7111e226c10d85d51122119444983f10c0615fc42e86b30cde20ec39b85f71f82186445287e303962252348c5810c5239043488f6c90d311f491b485d89d22172390c915124a326c489421b8052006410d812b1b8e231a10dc8c70042371c43488d911e6086c2f685f30e42368446f47218d6222ec3378721115921fe43f8020915b19f43768335067622b445a487f90fe234a456c09f013a026c195832f0dba19a428c449388f20474249488b87e2249a443c8c7118223641f8821a90ff177444148698a5e14c4295894908ce255242ec52b0a4a252c233895a8437027c04c809b0436239c04f80990136086c8044857920223f41f8890a8d17008443f85dd0bae22b472b88ae86d3080c72b412592a222c450b40a5860e0bca010c02111b901de35c80d701aa027c04d9320804300840168029003200ac03b84d31d0d01de26b84c90d1633e442b80190052049446288f310ba033404280d50042027c04c808f01360bf4162807705621f8425984ab1c820d545c6888701d202947be8f911f263e2c69b815b08760a5c94140a581aa0d5404d8761032a400c45d80a5067621a203bc2fd003200a409288c511e62174066808506d2008404c802b013601dc10484a719060b5c441916b09c308dc11f901280ef0064066808501320274140888700ee216c27048878132026c8b5485d8786008242dc26304c2403a42bc4cf11b91c66338924689bb088c2e2424582b641ba0e6c1592049029603a815d1dbd008605280cd013200a400c809d0056026c46e80210d1e073411b885d0e3237dc42b87090512146c10482fb0246091426e88c51ff913760e6823700421a3c066885d0e3237dc384851b05f60064014812310ae00ac04e8099051208241228dcf07fa3a7c42d809b1b8e13743df817b07a224ea122c02b048a089238cc1cd00420334158823d047e019404f8099011e006404e802b0136080c44590bf218a424c8618fbb216e089416f82db08720d941e880e30b4a413486083b903520a5c38c485d80421a3c368851b05f6217445d486d9be63fea42ec0190052048c04c809b0f7e0f440e284d310d90736010868f19f20bec42e81c5111d008606a913d0042223c44381cd11c60d5c452833d11d5238e89e8021039a026404d86890e06411c44883d10f7d07360b782fc804308dc89e802101aa035c06693c90132026c17e816f0399222e066801900560ac41018879846e08fc11e90ae8c47026400c809d00560a04311820889334ac49cb43fd857222a2054c0d7013a026c15c81610c5e4ce48d340a5814a02a446e868f07fa1c2428d82fb093224940e288788933006401481230056089424c485b920e222c2ec84d311f51f8604e809b05720cb23efc63521e9126604c809b22c624743df41cd9b9e064c7fe40a5814a02a42c08c37039a091631a8a78839b073434c80990052027404d860d15e2395c47182870da21b2446e851b26360bec16b8c83093223148b541cda3de2bc2054c0a50152035c06a8021019a4f2474f868b11b902a6052824501ae237438487df0d1202a431781cd1e891f7e04c809b0a360bf40b79170848b033400c8087048a496a3e0d1c11fa51efe7db885a8c47026404e86150c451ef606a83508f6b03541ab47af9d9a1ebc764825f1d9d1ebe13082631e311e6e306863a839b035c317802b044e3dc42d581cc8f2b135c927464f8c22188e19882868a03197477444e1813202747c28f8104be3e1a1ffcf810b1e3e321fec0cd0032021c272925a814b0294066801903330f9c0434161813a026c1a5891e814b0ff40cc80a51dae235c8fe85a70b561b84162809900320274015809b0c3e08941048f151e523c1c7658f3b03b2098c0b08f2f068e1e543d141618dc20b7437b8ef502c23cda1fec0a501aa0ff41ff8983120e0d54492833b003200ac112889904123cbc1188f1c87ff0ff40528ed70b560ffc2e980d500560d5411288a5111649ac79743ff81aa00ac4bd890506aa248419d82251e5d0ff60cc80a51dae006404e802b01360ae4196820b11ae16ac1fe88ad1bd6089478a43fd8ba6220a106ceb31e2906660528ed7033207342d58981041a0fde06b862e839b035c317802b044e027c79a809d039906660158227013e02740cc83f71e6a07360e68f3b0b4e25f21fbc5ab130208362d5809f005a006404e84d3099225041d683cd1e863dac7b7829508720d942f98622833306642d589751302134c1fb41998056089c0cc820d1301)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a5c46c8ebf1c3a38ec75382c506c211043ce85b10f751dd633b867511ae1dc66328a650bba317a398c635008a05040c8826d247e234c032825d08ca117c2028147033e1cc474b8ebf1a8e3ac470e803f082210f443947318cea1cc474c8e211a963ad411b907b082228e42e78a708e631cc451c82371c1e349c7008e1705320d8c2088a4a8e630f6c46b41918cee19e46fc8dfd1bae37a42d48237150e299453a8465070e29b20a0c0450c6a19dc328864d0cf205041d383d70b86064411291331bf237f46f68dd7053a08dc7dc41918cee19e400e819089bb0a7411b93aa828f19dc36b82af0c224e9c9d880991b790506022861104ba1034232842d09ba09b46fc8d25007213cc39892e3028d04fe33a813f10ea04fc33c814102aa049a0a0c141027e041c33b8f4d1bc604246df80e91b2a03ec3b888f2827f050433a813f060e23b433b8f4d1bc6105633a8307008a39c411e815d0cee26544c8858f07c2398a09fc14100ea19dc7a680fb0cea0554477819f027e05cc17f82c50eea355c6c3803b026a03a48d08729008a10523bac02f11de1954329813f023206dc3268675028201d40b982ff05f208942d282c50372055407d8635008a1dd439180e927891dd60cf92650eea04d46d78d990f62369a479c045278923be01180290c9a194c3a284f10286130a476c675060e359a0a0c2af003619b40a0801b11d7135404348d791ae16a42d58eaa91af38842d38e1282830abc00d866d02aa19dc7a680fb005e339c45882c50282337c31a8d0f1a26068c09a8747245a235c475822519d616a41188e8c91d71944326936291af006c0228d0f0cee3d3467380310cf20eb467f858f164d231e4638cd6916319d417f8cf68cdb496c473441582ba01ea0a3c67500f601f40aa823d2449028e32686550cea0bc4183814505f1011602280a3028e0f2c328864d0caa1b5c30886350b86105474b8e8b07a233fc1cd89631cb6059c20b82f4882b1944051864d0c6a170c0228147079619dc36b86750cf20abc3088ee3074e47bc22d842d08ce1054183841709ba02749d881450796193432a86750cf2194c17c884125b1137633b86d70cf20a244698bb2882f366c6c68288882b399c73883d119ed051e33a82ff11b2399c73183d123de33da051c0450796194432686750c6a028c17f8e6327e2463400e84dc814701141e588d7014600843a28635028e01cc02283cb0ca2193436b82af0c22097420a8cff11ce4fc48c6814900be4dbc20b85c4882b028c01087450146067c1628147008a0f2c0a888b5116219b409d40a3828e01141e586770dae19e4308825d1d2e343c46c83a727e222bc31a8065081a108400e8019006e017c6a38ebf1d621d1414480e3087a096c0cf80a306920a7c74240458cea011403a8065079e0f4c75388d9058a23ac183816902de10546bd80fd031a066c8d08d4704de09e471d8df911be02540ec80151d6123ae02288e387a639c2022c3cb0ca2193432a86d7055e18440228d0f11b218d4a028e5b0116051c2e182891b360e6c0b382f4808b19d41e6804505fe399c0a38cf6808b0f341e586510c9a195436b8611008a340c4b1863510f2501472d81670b860bd46cd8288808b0b1401081470c6a1d1447188e7028a0112473c675060e33da471cd130cee19d4137827919de339c2c788df1a0e17cc54485e11971237e213926291b319d4a0848d7915e396c13c826f1c5e37a467f8e97012a08f431a8e99053212cc25588b11d22110c3d248d38066007c6e148b18cee194432686cb0cea19e46ce84ab0c6a46341d393f1115e168c2e28467003a017c02e84e7044622c46a748b58cea05540ad83071b2919b68d08729028e0f2c45a866d04f222bc6f4803d047a03a403c48b5a3421ca433b867501c600e403c85df0bc22d9a336c0d500e619dc328864d0dae19d433c82af0c22097469c918d074e4fc431a936f0b8a119c02f84e7082f22d4144404582aa067c0a38415027601146a383d319ad105666f83d31b55011602283cb0cee19d433c866d04ba1d0439788c71182105c20a83810706325c53485e119a6405a463c7410e5e097420688c181ca02b245ac76b058a067c0aa88b109a2209420688c127e2017466d8d19116a353a460cd3919fe367445ac4f30e5a04ea458c4ab023605cc16d819b1a4a335c6a58d1d1a8634d411e8443053e1ba445187a4828f0f2c15786110dae396ca028289010e007c00c808b0ca2193431a8745125a051c2e2876b009f021c00d804f1cb6193432a839b05e635846908d66915f01649f848ad915a433c879822f1ebd22b6456823704623c6a456d0b1047a3cb2452c32d036e0c9a345d2bf25c913864e089c2880f13842038a511da208cc3454407880e08dc11f8ebc880f101c11a819b1d95226e8f48204912b03cc21792ee911f08c411b8f269107223c441489386760cf45bf488f838e071452948839326072c4c7487f8ad601dc06f487982e2258a43bc4d705f9138675684e11de208cc80c485d822a0622345c19b1f9d138627082351dc1083643b868b10f208323ccc22505f11c8619e8a668d1721dc11d823d04623caa277c68f24610e6e07a817101150da60cd9038824b03d4029808681530eb40198aca804300ac00c80cd00421a7443f860d111e0e6c12e82b1024a0da444c8225120e) (q (ReplayFast.packedGroup 6 0x1f439580f924f63e1c146825f05512406915937691fb05540ad81531ef91e46146825f0fe21e4247dc3d11f2923ce7c493451f0123be2d48f948ecf01b43b391a102764b6c1658d371f16026c0db80de91db003c10c48eb80da03d406f41a5834a0a443bb48e79efe0c240c448df812a0a5c95948d9851e0a547c393a51f09235e1b88d2c91a73e2416f8f7c87370e6c7c448c78e66022245ac5ab1f2922c668c8d1b03da07ac0a346ab887e1aac7c948a585be3e22440d1ff1f0121d6227837890e71dac40ac2db1f111fb604a91528f3b3e143bacd0d1efd1d3e11a8f948e6705c47c446e388424ee2356c0211f291aae21c8f91013e4e62336c50f2361178e22084431f1e09d62558f9284a70a3c03487ad04ea48540ea81db1f0209747c282530fda096418f874c89bb16a426e800100162572270c1691f1112f60d08f7f082f05a498243f98e2e20520b2c1651f110d962d8836108820efa1b1c47d27d509be7d88dfe84cf305419d8bd884632eb4617833717d508ae1158b91067e2efa115c33d06762e020a3c4b1028d07f625b84bd23c507460c689cb13b1063627089c482d72de45da4147894e19aa09fc4d30253135418340c586622292051c0a304c6097c7cf40a39f320984826404fa5e23322026c999023a2a82023c7050e3d0116051813f0cf2011416288b1025219d402282c505fe359ca048045058a028c45882af009a23ac3364045818a028c328864d0dae184431a80450966170c20b822912fe0b7c67b4045808a0314051804707b6013c0b58733028d05ae32683db0caa19d400e822305e60c1c0b881478f3a343a027c071088e051c1ed82af009e0b249a281d102d5013e0388447028e0f6c05186d7055e18440c6801d04460b6c0e8804d009e0a220e8c3db006e067c05182af11ce337c0b9815509a204ec02a88c71049063639988b105b633da023c635018a01c405186510c9a195436b8653055e18442e18d8d082e366c1128229013200740ea866d008e0bcc42084c2808f05c40b78cdf1a063bfc6738cef19b6011c04a80fd031a1d04373836106ca33fc1b18d0682d719dc13340c58146031467581411c110316062816b0146239c0c8c149116105ae06282af02d6059c0a086ab07f1050633a8190818b0314051867502820c1c0e88cd7033605bc66d41d18cea03140a0819182e20c1a0a0c0a3027e193432a867905ea22c4699819b1ace04a60b68128818b028c3268655018a050417a93ed1161050632a827904de0264051864d0cea0c1c17f815505f205043a281b727da337c6778d0f19c608c43564141a7da339a062c635008a09e413780a3018a0f9c72d40c5818a193432885c90cea339c66f8cef1a26340c68781d70462068c04a84410b621dd42f18a57151a1eb423681d124ad031614a829d1c7d028e074822b0cea0bfc0fe82dd05b60b141838155014609bc0a0813f008a4f14391926524ba064448480c5045e1b8c09d8d8e832319e46c5818d0322356a0fec873045619d4183816910ea366414b81a501d205040ec80950caa193417f82f900e20554051803d04ba01146d593c5047a1c8c392874f0eda1c4421b87a303fa051c6c1858f037236746d383630876368a43ac0e9028219d411582ff060e0b140aa81a3008a3a6c9e248738cea08ac17f830702d205bc1628155014609bc0a0803d1b1e357c0c680e923421ca4022807a882b4994411422b8146050409f8679082a47b411544158282105411e8e70882b05540748141014609bc71481d9007a0abc12e80790e4a1c440fe8873082a10b473148739726398c20ac58f1ce1028e0a0867901460554093822b882a23b2051c0450c221b5c0a081f5051204fc33c82af04ba028c095801700ba21d40718da927761c8c1158d61032a37144398dd08457038c04880650c6a08ac20888731d623afc7428445032a0a7c0d293b11ba21ddc0dc84431d7121ce33b88728457024473b8e99034a0a7c0ca87771b8a110c1158e9090eb19dc69c8d4710e708f42c78a368147011430886d7028207d41448065027e028c68c863501c64eec6bf8723012206546a98d611ad6069414f8777174a110c6b9827b1aed028e022867528120bfc051879d2805028e36b88730c6a1944326861107b6170c20b80a3036e3482439c635008a184436b814103ea0a2404e86510c9a0abc3a285c3082e21cc22f93b1110208f41178e1c90e7194432685c30eea2ca475f8ea70b6238723ddc4510809102633a83071cc5036e2028ff50812037406d81890a291e7633b93f725562c9a1b1c0590cee19e41b1414181d205023b8c05d02550d8e1b693fa8323015409541418282011431a86510c9a18440c885a50b8a170c0388447028e0f6c1b143f9a81223b21b1c19f06c648fc0f091ff16f60b140a8803700b622d403d872324ca1cc409d83f91b391cc66a3819b1af50fe69c2872324ca04eca038d4e86c7067c6fc8de906c61dac16281511b0e056c09d922b27090d8e6fe86770dae19e41448ddb0532237c6f883630be63184627838707f10646022863500ca19dc33a819100e236341128d9b1bf237f401981d51bb61cc44968ded0b4e1dc2398c6351bfa0a6404a825d08ca117c92481471be2067c2f9843d260106460a080450c6a064491f826d11a61e743988025002e2dea3cec92d0eea) (ReplayFast.packedGroup 6 0x35e20b2c1b3097a0b747c541398dc2068c16280cd1f0e00140ad8f8905b63e2c48e81391f29036615e811305c5032e036800501ea1ab43168356819308dc7ca400787960f947ca880f1f1900160038f87000a3b0c1f3839a800f3e540028ec3000e3e0c0cf8235051e03b406583cb07ba0f8c7c78f8d0b560d84614881d0191032e0038f83051e3e5411a80051d86067c06e80d123de022c04382c91f1a0ffc0aa801f1f02075c3878a63079a3e3c0b391871efa16943b382188103468409b40059f2a03a406580071f0608dc0cf80051f1e16ac1e88c2905363e2c06c816524560202002c0071f0608dc0cc8f930196067c10e8f91012e001406c8f8b1aca4bb41dd84b31ef90eee14d82cb042e003c93f40d98376056c7be4005843a3e4404b80071f0608dc0cc8f930196067c06c80d51a3634644a08f9707764e1439f80791f1a3e0401b800506d6463434b84a70b4a16d433587ad1d260afc14a8f871aaa3e121ddc0071f0601a40cf8723077635c210ec3db04390eee14781c0843b0dcc0038f83046e066406e8d1b1a3233d48d285a5043a3e3401f83d300fa1c8c92e914d1f0a46c46bc8485030a21ba10ec42124c5032e0038f83046e037406181991f2610fc21d8f8f1f220dcc06583cb07a63e3421093752375032e06181991f2610fc7c780cb0e4610ec7c8837300fa00dc01f83db1f1a108468491ba8333001c7c1819f037a06fc7be85ef1f15032606480071f0616ac21f821d1f2606f40df8f7d05963e2a065d25d0196499406480071f0606642d2914d04323e140ea800f077604dc7be43bb833e03740da81bd1efe3e4c21d8f9106e60de612d93930612211a0ccd2650186001c7c1819f06f23e2c0cc8f93037a17bc7be4379837606dc7be8d37026d066621d8f9102ef0f6c67a4165833e06ec0db81991ef901fe07593be800f001c03f8ec3114a059203fc0071a36346403f84dd1f2e3e2416f82290b7a4f7203fc177000e03a403281bd1f2606ec7c5807f033e01e439592e324f60de4111876b03c23e147c081f311be3e1c22186351f2d0de6452800682ef001c06c80d51a36346401e803f1f023e340f0822504461a64174814b11ad001e4898006828b20547c540079efa3b0c03f80e902b605dc7cb800703c23e0401e80790e4649941bc819f0289066669b92da82ef3b0c0ad80e9033e178c3d281770002000c01e92831f020a4c14c83791f0e250c7c2417782b601fc3d280e9033e05dc03c800914e505de26e806500fe067c07487a50fca484c7bf829f036e3e2a0b2c22301a200740cc407f81a205dc7be83bb00fe1ccc111801d02ca496a399c17711a50eee0bb8f7d01a205541dd8ec324b600744528222877705dc7be8f8911620b7c8ff417792263b0c0ad807e828b4b6c0db8d3680ff3e54761823d1f023e248ff82df05b60512003c2251f2a4e047c78223058a16940cf80d1000e01fc76183d102ee3e4c21f88a51efa24541de4177837a06fc0a2c1771ef901fe7ca925b04ae01442a683ff1329001e11181451efa3e5416282250b4a067c09d874923421edc39487331d860f4403f8007077522c67c0823d1f29228e38b87b289bb3e547c485e30c3213747c1815b1efa0b7c111822903da12cc3f744dd846e0a740cf815b1efa03a426e83d10f6312cc7c747a5858a088c0f682290c3222c43f743b9801a3e141df85a51b350de67ca81779d8603a47c5819f01b2035468d8d1902ee3e5c1bc823d1f023e240f091ff1b1a505417082d7058a16942db8f8f0cd60f444a48f9303723dfc69b87c91b2e1d248d08f8d0f6e1ca446b807b091a001c1dc84391a750de60bb8f971d8603a47c5819f01ba019468d8d190f4a0b148ff8f81007a08a4111876b00f216942de85bf1f0a4b8c8f18f8f11be2e2421f8f9106f23e4a3d2cec301d2067c3d28f81007a240403c47a582ee3e5c76180e91f1650547c783d1129202047c98723037249943e48f7e868b3b0c7c5835b052203a48ff8f81261a097412f8e691f0905de76180e902ee3dfc0dc8f930886252c7c5819f01b203540328d1b1a320d1411e8f811f1207848ff89491b1a0b1417082d71f1e16e4335811711ae3e349c28d9725fe1c8a1a2cf9308860d1416291ff1f021e942f8c76b012a3e121a2cf8b1f261ba4221861901d2067c94a871b0f6216942f88d8d11461e947c0413981d20d6c11f813906892526074819f07a210fc53e829f05223e5c0e0c6351f0d05de4a5819f1d86024c0e08f8f0b4e11041e8871302ee08f40f08f80838304bc0ba81c11a3634640fe810112963b0c0bb843d1f2225241b9819f01b200847618d1b1a3247fc1628d971f1a017c8c6930325e216e497c41778202024c0cf817692973b0c0608299053e0a4c7c28f8b1f0e07a40dd81b71efa3dfc0ad894312933e0401e823d0fca25161628222928747fc1a48d549283019414e85a90f5a1ddc00293fc927701cc01080de924b0a34490c0f91f0d21ce010891d1f1624844398f84923b0a4414f891c92430a3414c891d9f0e3e5c07c844b2715245e3b58f84922b1ecc8d0813a922721e47c443f987f2189a487c3750791242e1e583d307920dac7c64909861a05fa3e9c00900161f4a10fc21f24761ee2483c5e31f2d24167be82eb1f15240e48180f71d85240e2df8f8f1f2a038401e83d1047a))) (q (ReplayFast.packedGroup 6 0x1a47be81a900621b842a784e909ea0b1a13ac0691efa08647c1819705963e2c16281051f2e04f47c78005087e1ffc7c941979f0e08647c1813d1f1e01a47be81971f1609d4355878d1d8509d67c380ed04e9065e07682191f0601a47be819700d23df40118029000a10dc06f80f712de3b0a082c13d1f1e08647c185b100d23df407d8023005200141a3829701c2094c06f82cb089211147c58f931f221fc4082429780d23df410c8f83052e0b2c7c5813d1f1e11040d481450126019c991871b068e16c40028870852f04f414b8f8e868f04f47c7844104323e0c2d880691efa06a4049814501f60b1493f8253827a3e3c0348f7d01f6008c014800501c2037c22484451f262df47c8421982ea094c034802f0432089a129c02f04a62054111425384a63e5214bc44104eb01a47be8093035203ec0a2927e84a705d409e8f8f00d23df40118029000a094c1f18275086e037c14b80f901ee1c8c7c38ec324ca1f240ad82c5068909d6034813d02ea094c1f18f7d0352024c0338145049246841a387b884a74d6c57485c30cca046209ec0691efa09d41ff8f830052001409e87451f0d04f60a280ed07760d942d283df1d8608cc3f68f8500d23df409e82cb1f160b1412980930ee90ffe1a3813c87bf0d941e1801b118d0eee1b2813d058a01a47be80310036008c014802f000a346c68c85e31f2e34fc2dd85b51f060b2c7c591d906a10de62df890686cb00c40d6c44707b60f2209ec447003606b409e92271d8504f61b28f87006206b424483c900d23df407d84ab1f2606c409e91a102b603b42d280691efa051468d8d1926f23e0c17185bf022a3e5c7bf844322f506b61bc91a10e520f7c76183651f0e0f640d68f8c86f301a47be837904eb06c413a437980d23df407d813c86cb00a40028744868f00bc4a2432d8e8e02fc1a04219857a45420d6cb771f29057e0748ec2819308fc7ca406986ca3e5c1dd810f1efe06840d6815f1f220cb40148023000a032406f80e104323e0c0348093028a03ec018802f04921d443f683791f0906b61b28f97043223bc7c1415f86ca3e5c19680290046001406480df01c208647c18069021e3dfc049814501f600bc21e815f1f1e16c40d08249095e1fb43a88f9305923e120afc15f0dc20d947cb843d0052008c00280c901be038410c8f8300d2043c7bf8093022205148db8f93035a0d1a0afc3651f2e10f40148023000a032406f80e102be3e2c10c8f8300d2043c7bf80930222051407d83ff1f1e053c8db83591f260c240d692451b990ffe1b28f9704323e0c2d883fe86cb00140af8f8b06ca053c1ab43ff865a00a401180050192037c070815f1f1608647c1810f1efe051407d8439059a01a404981ad0f560924162875106b20c246e643658052008c00280c901be03840af8f8b04323e0c034810f1efe024c089814500621b8437b8f93035a13047c8843b068f13d412487170a9d0cb601480c904323e0c127c24f1f2903260af8f8b04323e0c087811101a603241a383650e9e3e1c7c488a7065a0ac21b2c0c9068e3e1421b80d302be3e2c10c8f83021e3dfc0a28029088e20dc2248f8f1f2e3e4c2d881ad0fd90326069815f1f1608647c1810f02260f8c224844509d603247bf84451f2211247c984f5088e3e5c2e38f83088e3e3c2d88a768193032476188e11f110d1e0af8f8b068e3e2416e84bc868f0d1c227802f004e096a1a3c10f1efe024c0a2843704323e0c03482490ea203ec0178f9104b60c246e682cd895e3e4a0afc10f1efe044407d802f066a0d9426e875102be115c22885bd1f25057e26e875106ca0f8c0878f7f066a08647c18113022200a40178d1b1a32057c2d289611f1e3e5412783ff0356051407d8031061a1fb40bf843909d20b1e9c98f90849f001411a82371f0e23ac761415f89ba1d440878f7f03560cd408880fb006200bc2e0815f1f220e6c8cc8f8509d224220afc03106ca17041f1810f1efe024c0a281ab04323e0c0348111022600a4011800501be12fc991935709ba4d843a8833501f600bc68d8d171a320e6c3178f850dc21bcc0ed830d068e1e8c335824f02fe0b3416385790c0a057a2e0c10f1efe00c4088811309ba1d4419a80fb005e3e4c26085bd9f22373418683fe89834e4c20285370a2912fe25f8f930876059c7c844bf9a36346425f8f8f098210e47c844c188d6394c260866a89bb00c4088811306ca043c7bf81ab0126051410c8f8300d20f8c12480290046001421b80df09ba3e4c3c084f101ee3e1c9bf8ec289bb346c68c843f1f1e25841ed8e8287c7008c014800501c2286a1b2c10f1efe08647c18023005200147cb836501c2037c2238449088a3e3c7c98f9109ea0f8a1ffc39b1f090f8e6c288a30f3d0d967cb810f1efe06ac10c8f8300d2024c0a283bb25664ac40a184b31f1e0d946c08f8d07964dac47d8ec287770444087844308823e4c8db8f8e8737096c74782548433229410c42e38b72170433542c99b9a0c2412d429781f203dc7c38ec302b60f449e34219805e088a0a2c219005e088c10c82971f2e0a7c0a24297889608640118029005e001406f82c904b63e1414b8f8b044a240c47942c98052008c10c8031003600bc68d8d19057e1224112829b8b6e4d3a10ece8f1cd20cba10ccf830046066614e8f97000a112c46c416788a2) (q (ReplayFast.packedGroup 6 0x3df403480e112263b0c0d19239058a04d404a80930f3904d60828f7d00d2068c07089131d8601948ae40bf80d2034c066824e800300047c3800981f201a2000c00912263b0c00082390466057c7c081e11f05000603480e112263b0c03281051efa3e2c0d7800125664bb494680bf1f060b2c0b2800f1cb902fe00489131d8602fc01e8880817f00240828f7d1f1606bc4898ec300ca01a40708001000e001447e92128017244c761803f026900060048f8b020a3df404a800100163e1405f8f8103c6057c09a872324ba05948ff8f8282cb0b2c10b415f92263b0c11982231f0504d603480e112263b0c003800511fa01e205fc009020a3df47c589131d8608e405f8f830596221205fc5f100133e2c034892102be024c7bf8009058a04147be81af12263b0c003800502b604d43a380bf02fd057e16281051efa06bc03480e112263b0c03292b3251a04147be806901c2244c7618065000e001407c8f870f92239c55c414583c2235a082c06901f21ec47c381051f060b3414789131d8608cc21f81a700d2038413a4105800e001427088a502a501a60348f8f088e001449d8f9480d301a4063814480d3244c761806901da04147c1828f046622d41638f94828b051403781650872057c7c8416580d204147c1828f12263b0c11980ed04e9057e002928e828b01a40828f83051e244c761823301da3df40a285a502be3e5c7ca82c7087e00320afc069020a3e0c14780ed02bd051603481051f060a3c07681451f2e057e2208196828b3df403481051f06244c76182331f2a16ac1e888d51dba1e9c006c00d1f2504e6032881e820b01c4002928f1f2204e40828f8e827301c40028447027104160388005020a3e4c22481398d5a037a082c0711f2a01a44898ec3000a008406f844b1f2e169c14987a9020a3e22034cf8700d23e52082c16503623df2034c9131d86008403485a504a604e47c181c11b1a0a5c7c0803d03fa3e3c2d383d11f2e01f42288723020a3e4209cc069004200142d485ab1f2e0a147c7406992263b0c03480711f0608dc44b806900e601c412340698042244c7618007000a346c68c8069046e08f47c18f811f124e2c8ff81e105c210dc16b813911ae3e342238f8f028a2aca034c0691f2e0084002815f1f060b6406f415f82be00844898ec3000a4e2c21b83c71f1e111422488731f223e4c10c91ff1f0204e414e421992263b0c04b83d1043203a4389415f8042057c7c181c11b1a3e0414b829d03fa3e3a184d1e304490a764898ec307a200f421b8b8282bf01a47cb89131d86001414e82d927623e140af914d24ba1c8c1848f8f08820b1a184c9131d86242c4898ec300fa00fc8c58f8c85b30a7401089131d86001421b8297058e1d147c742c787a21c3214bc91302bd01a6010800500d1094e4898ec3046e08f47c18d8d1f0105fe0bf8188843306c40d9890483fb346c68c84a727863e220e0c005273505fe1848340828b056c469413d82d2054c25484b505b104e603a815e820b492c9cb40cb834e35c2034c0f914350036761800d00d20702006c6ad000a13c4006406980e201a47c1400d9d863e1c21b800501be01a47c1800d1f16041409c8bb9058a0d6c76180c7086e001468d8d190ad6032c34d84e9090a34dc7bf937723c61d043a39259017e05fc372830904b63e12082cec302b60d12065cd1b1a320412006cec300d23e0c68d8d190dee032c006810590b23e4421c8f8f0b7e07f4112400d800a1bdc69b8f7f001a0c2440a8358819700145dc40698f1a25bc1628db71f1500360638ed509d21be409b4007806204f47c781051efe001c21b843f08723e4c7c8850f2725001e0038f93001a01a47be80230052001422480df034603dc761815b000e3e4c0828f7f027a3e3c0348f7d028a03ec6988a7d012e0f3c7c88f8d0a1e460a006c0230052001407084ec800f00bc0038f83128a001c7c1800d00d23df40d881051efe051407d80cb24fe02547c28323210d032e0178218801b001c7c1802f0196003410cc2530b4a0892006cf8b043204f47c780fb00d23df406593910e921edc0038f83036204147bf8115028a00bc93f800d077e16946648226843304f47c780fb00d23df406593910e921edc94680071f0606c40338145043249fc46f83b8843304147bf81171a3634649e185a504a5032e0038f83058a01a409e8541020a3dfc08b802f12b2089a003c0691efa001c16580cb1f15001e09e8f8f000e3e5c2d880691efa06c40a280fb04a61f4c93f40cb800e15040828f7f00d23df40a280fb0036008c0148005058a3e2468683571f0a24dc04a80cb01c203a406f8ec308be021a065c1b124de34c2003c007020a3dfc018802f012a025c7c282191f21001e0038f8707c601a47be81b1028a03ec698927f02b60b141658ec301963e2a003c0691efa06c409e8f8f00ce051407d801b01da0a5c76182c71a621cf40aa87b7000e0222163c02f012a3e14163825a832f16c43a78196858f04147bf80691efa03ec18483231f160b2c1969390852f03b40348f7d036204f47c78145046609d645a81968433114412d81872725065e5d38a05077d04160cb80230052001466a810508963e5a0cbc1051f2e112c7c380ed00d23df40d481450126019c13a873d0e4e08647c1819705963e2c16281051f2e00143ff8f9306ae) (ReplayFast.packedGroup 6 0x3b923cec6dd066208c42638e1b0dba2fa4399833104621f4c1cf8395074a131c24286d70d921b6c3f284c30cd604543ce47e58dba1ccc26287d309420cc411884c7073e0e9426487a50d360c0466080d3010a3b944e781cb13d51f4e36e84c70662132424284a3098a132c11887d28fbb0c1c1f147d3890a1b5c36486db0b3e166c13b861d0cb216041838e3507c63c843e4c68b110514462f1851118491f0e72985128f630cec42447ad89860f642cd47ab890a157c75d86930b4242640db885c8f5308c471347a796022c4c8c48b608f4b180c2764231895e284c5f4422b845608c23d1c4850abe2b2434987331426498c261478d8cba19543c6479d8cce01cc1d5930303ca16722b3c5671a911e4632e878d8cc619a443742e185c2146208fc11f024200d2249c5210925130634184c082cf0dec0b3478183464dda293c5271e9d1dd633c8868880310047f442698c0a09a2355c6ab0d451db61198d6c831b1a5c0c645718ae222523b3c53d24e90d9e92a83668e9f038c9dd474580724f3a39ac69720cd1cce29a8bec849f0f9c127471b8d264fca38bc0f327f1195e32f865726c51c4e30893408e1b115c3e146f98a4248ba379c52722211b96303887c8d5b18ac9ba46ab9d6e49a2339c6b91c6d155e34d85568cb7148456c464585762532313c5db205117de02d91da86db01641b68429075517d628791988be3196c5c245ef83661ba490445e3838e072c4ea45298a520e1c67044ed963213b481645c1844a36342c2859c8ac7158c48c45bda38630d22d9cd9b064d0b3e29d82ce8b4f1a5463f82b90696482a2c8c52502f64252082c6730209153e30b8be68a8719dc82444ed89da153c2338b3b0a5a1334595838109a226ec2b985431c822dac33f91d510561f349da45438a86153e2678b7083e719e40f9454389da150c2a784671675153e1c0846d1655150e2978b730cfa475441587cd092e047426889ba8a0f0e7c57844ed898a2d22270c6cd103102a602f80a8848b09147aa44dda0ee056c7b042f785ee054a260c57f0c3616ca25fc6710ce6312a25ec6750d1a141a223c1110585106e14582810662096a1a0c095260104c602e813081470d040518f9c87ff128409343e386120bd21efd05902b63cb21dfc68106350eee35a82b525450ee629b8e2a874321dc17f437987ca0e9a1b2c667057a0aec1c790a886b3180495b43478cee34449934345a3ba21343c787d924e20c4a0a2c44f02890b860c4818f0372144a16cc2d905c229aa1a0c0a10146412c132905e865b00bc0198db518260eb2170ca6905b20e0453142d9933629a2166d2eb23a90b2e1a885a0858f0cdc19f8c04853b05d42a084f509d626ca14bc6fd0c8a1642142c96b1b59070e02a80b6814f029c29c84c9099632cc0e38a10814f14e40538cb10996071c50740a78a6a14f429c80a7193e070c1f8853516ad029e05384c7165d029e29e8539014e321c0e1c4cb038e27ca053c5351902070c05381c7099627ea0e1c6030a7219bc28e898b1509029e29a8c81093a147436c82850bc2029c2ed85790b362a2a053c2850bc21754301866f1ec6180c04880a70dfe331c0e181950e961fa42fb85430532189c39a88a10e790a16301866f050a106c14b864106350a5e301819519890a16301866f0fb909d6349926684a7134c2648ce8849f05b471a424780a2022210cc1bf0d4507f6307870b22e907ce3858d0083a3180447441c18382440c86e822f1ef507064478f3b047a42d20ccc3a10b95065e3229178831b161c1e285c282ff0b5c110934527ae4be446b4165a25e443418690a482bf12cc17a414586da4e4a09ac63d1ce90416297811d1941033e0188854819304745a04005800a3f3c7df825f1f95031e0388144817f11fc33e84a306fe210a049c6150a95020612193d480d30cd48f2400d8cce1964178400b82aa049c77240098212062a003c18d03a20cf419f89c6800b00148848263218d001613282612179000e21380bd003e4922000c003058a00147c1800100d2249448b4003820a3df44898ec302b6000403480e1000e00247c3828d0522000c7c28f8b1f1e3e541e893c71ac21c8c3fb8f7e800b01a400080cf0331000e00082911f160a347c282931f2e0a3c7c188150be900060498001122601a40058f91017e3e3c0828f7d1d8600147c180030e46499492e847119ea16944768136801704147be8913087a10ec0064003800a3e0c0828f7d12263b0c0ad800900d23e1c0638001017e3e3c07080790016000c7c6918d0b4a02049bc4005818e22040828f7d12263b0c0ad80091f0e031c03480e1000a4efc391872b0eda49ec0648f8503e604d47c540c98e5649ec0048f8700d20384154825d1cd1031e00082c5018e3e0c0828f7d00d2244c76180f90f1a3e1a063c2c5018e04147be806901c2244c76180c91f0203e47c3815b1d364efa064c0bf1f1e07841bc8224817f04147be8913088210fc006c00d1f2d024e4898ec3001203247c34001800202fc7c18093102a244c76191ff1161024e05f8f830002024c0aa8f8905b60bf2049c1051efa068c049413583b21e42049c001017e3e0c04981051efa01a407089131d8601949098003007a4a0c7c082c523fd024e0038095012604d205fc1051efa244c761815b017d04d67bf8d611f0902fe05f8001020a)))) (q (q (ReplayFast.packedGroup 6 0x554140817102de0b5c0308277080d0a0616282ef0b7e41dc7ec813b01ca1cb4056423d81661fb424284cb03321b3471a8307050218d48688f61047a451a3ffc33105961fb400387fe901b132c44147ff946a14ac380882b0396296461a8a5a88531b5c3648428889b121436e85130662284c261844d24c5163e83a904f0b1e41c2226c331090a284c26183db08991fc68e591668fcb132c501444d8db6121436e93670a260cc450984c300e60dcc22681831c4e1f94165937d09da1b741988a131c4e121428983e902ea0b2c3f6903d0fe218649538807101a4c943b787ff1cfa2dd23ffcc3515ea2c245bc93168fe30cc41658353142605d43f68007090a1b5c36482ff1cf24abc33387f10ffe30d43fb882b15da2c04589878f101f0cdc98b47ff95ea2cb451e85df27cd1fde29590268fe32dd45b090071c291f96609858114764e8c2cd444d890a1b7428983311426130c226807326ce1b5c364885d07b6389c4b0878b8da21b6c3f242cb8dba1b442af8ebb0d2616843c582ca8fdb135c26787c38f561eb69628b128f57071c3d1c1cb13551e76129833b17ad13ce8b68d5887f3135c94242e18cce0f8a13fc85d23920622129c52f1401001e00384d304a61e742a88541066213cc3c587a525020fe4586425388ca001a06dc82d0f45001e13f82530f3a154400384d703d632a2003c6dd0662036c3ce85610aba1544279878b000e139c435846b10fd036e13f82530f3a1b7419885610aba1544279878b000e1e9424293670dae1b2494087ab0c8a21ac36e936706621b6c9d380df01e6106c1048f4d003e036c17047ab90d64e9c3e1427f84fe1e742a883310a8213cc3c583310f590fe657e87b1167d09fe12986dd066208c43ce85610aba1504279878b0d361e9424293670dae1b4436d83f904fe199c3d5884908560cd430c82f900e21f969d3863a8f5707ac5b443f9961a1eac3d883f90c02324a3d5cb030c022f5213fc79d095615842ae84f30d36121436e93670b9201c451242538f3a12ac19885510a8213cc3c5869b090a1b24129827f0f561eb4641858105ae17223d6c7ad163a4a5c21547ad9a9a2124215833b03962f823d5c79d0aa2467a13fc79d0dba0cc4118856109e61e2c34d84850dae1b2436d92c904fe199c42e82bb057a36b43d593a30b391eae33386db0b3509fe64183e284a71b7419884850db609fc01885830802094c170427f800e135c093879d0aa221ac36e8331046215842ae84f30f1612149b386d70d921b4436d87ab25e24c9c60d8c830b0a046428787ad04fe09dc2cc84350f871b4436d93128f5b1b6c2cf9355274e10b420d47ab8dba0cc43ce8485003608041708ff507464f4a3cec4f30d36121436e936706621b2436d8be90a26284c665807306e61eac3ce84d30f86389a3cec7ab0f3a13cc24286dd0a260cc45f48a1319960dcc03993670d921b6c3d687c39906227410092f08f5b121436e851306622fa45098ccb089a0dcc34d86db079238ac3d6830726a11eae279848506621b745f48a130a26332c931846703d640f23d1c6d70d920b8c17c426784ce32623cec4f306621b745f4882d0f17121436e86d70da2157ca0b8ebb0f56144c2288a131ca6332c2328d4489e70cc436e86d109e6157c3f68eba89e71f0c198800709e60d4c3c58af706761e740e58aec8f3b2bac26784d1024e0c043ce89a68f171f0c19884f30f461e2c0e281cb137e13445b047a38f861e8c26b84d125311e8e3e18331000e13cc19b8353024e1f9426789bd0f462d2a3f2c7c3258a072c3e1c7c31636135c26787d39356071c58947c395ce2c7419884f30f171a1419f86dd109247542a0882b17d21e3c3c547a386021e7608e90248e7f452461244f395f213cc2e5c1cb160113ce26884dd838a26a21fcc485191a157ca0b87c30f55001e26487a3143e1b7419884c7090a1b5c368800707f2157c56487ab1426351466543f9800e0cc427992c90d921b5c36e87a308021f4c242936707f20664118803525e2013c416811887f3172c27986dd0662131c00384cb0f3a1214142879307f21cfa214c2e305e90fe671a85a509d208c4255842917d24e3409681b705de09142df84dd0dd21e7c221829f07f11cfe3d18007066213cc96486dd143e12149b38231199615849d3873f084e0a0239fc355210e0bba2e5c007066213cc96486c90dae1b743d184c70802287c3e9869b090a4d9c36d82311c4e0f8c2b092f101661b349d3841a89e7132c183442983d626da003c2ff06621b443f883530f3a131c36e8007085209160aa8231048a38d43f44429845607ae30084ec800f1e8c3d2879d09961b7419886d10fe21fdc1a98485000e10a43c990c903d641bc509810711ea14520f5c4c71c6a3d54364825d01d207ac391872524ca1cbc09b84f301f63f44059812283d71cfc8748229044607ac0f68774885312142e584290fc91fde242909d0a32172c2658a1304ae3b9421687e48fe3157c56487ed8d261684165c1b705951fa6812815720dd1f961a98007204a066c7e847d38d36121415d91e304620bd23d1c7a5098a132c5868b35039e26ba3cec4cb0f4a1f4c1cf86dd0662132426387a3072a121436b86c9046212843ce8561095a1f94335885d1fea36b23f2c541073e0e942c080890fca27bc4f989f113da186c21547e5860e) (q (ReplayFast.packedGroup 6 0x6760e58a34820b1a4c1b585670791010e0219293256902863908bd0800f008c1988007160200de0e58af8800f008c003803707762d3c2078b4301421f2c3f540a18dba0cc40038023006e0b441dd8b13081e04145a78b4308f205ec350866f0fae2ea427d83e90a820724415875312360674050841313922cd20e4c4d5164a477c61a8b5b1c822d82082cb4f168611e40bd88cd0d420dfc24a87cb0faa1d7c3eb875710662ea427d819d087602842268491031e05ec80081c902aa05a48b3810506723762248c8cf1196006c01884d523aa30d41d6867f16c24dc45ad444d839205ec0aa8771020e04240b79167020a410c19cc33917810eee00383bb03962c421ddc2d1006e1b440bd81cb0776103c58787eb239a3eca207c4cb05a10eee0e585410a8a2c7434985a1066a04142658b0e85a3008c16883458f4626d2168c023038e07145894037804600dc08dc8cf039622ea01bc0230236001c04580372521022e5538b10806f008c22680070d420d1435a86dd0db605ec01b8b25146a178473a86a510561f343ec821117520dfc207838507d22cd45ac843504fa167a01bc34502f6008c22680070d42022c01b82d10a8a16f2168cb2f0bc228fa01bc6a510561f6432d80368117113445e802305a21a6c00386a1068a1ad436883bb1cea1a94415878f0fb22ea47d985410b420cd404543bb8db60eec9b88315862a2ca42f08a38889b1244011811b09aa113458781cf13611246011811b09aa113408e87a2889b2d0c08e89b4885308947d743bb8d560c042e785d7146d0c063b18b6285a3008c180842882371b2436e8331000e008c08d8301068a0b44263847d09460dfc350866f0db611342768b0b164a2c8c59388bf1ef20eec2e78b2f0d562ca2226c47d0dba128c1bf86a109da113481e445983962c92226c66f0bb63de2168c4c7117a11f425191cf19a20e94214888705a110a6576841b83962b9a168c47d25e236e46418c1b05a2487c06e81b907924b42203c67f0bae1a7a1ddc5450f610d1e3558c4c868b0cc41a2430186620c041a2caf90046172a1a0c57f23e10c060118007068a0c0460c8b1102f611e415a86b50d0219bc95291d510561e3c1dd83170bd613b2180c023000e0d1460c86b50d0219bc19886dd0da24a948ea882b0fb20d041dd8301182205ec27f85e9182d0c0636e8023068a1b44198800708fa0c021a0c47706030c0460b84cb0bc63092180c11b18321a7416286b50d024a948ea882b0fb21e3c15a834103260cd419f8c19062e17b41808b1d18221a4c2d0854109f90c0625184cb06021d8434985a10e3e051490f90a2868b0cdc1a0d16710561e3c0c99316862b175c96e42d38e2e106a15bc2b70b350b46333917685970b2c2ee85e117f90b2e2c98a54856f306c100859e853f28ec81d402389a2008a140d1bd0ee108f607182d2819303244d9413b887a49fa011c23d0046133c2628007066209740e289b3136226a44de8521067605ec1a285490a8e19f419d88630dc204ec8ea91e5039220ac3c79335062a0adc14c85e7068109de3e687ea847b008c26284cd099e001c19886d1047a09160e289b0847b14bc11e8e49033e1de408e88c50d2615542d089b3135226b419a817b04ee09141a789a70fe24c5a13bc4790d6633942488eeb0f964b4c18a85ed137509161c08459135d08f626e82450d2615542d08335047a07144de4245838a26fa11ec105038a26ca082c7eb02f61f2c3af92d310662fbc1894023898a133c003833100461b442628b11163a2c3c57c89ab0d66148423c86930aaa16840bd8493020a0cd43e587d725a613fc045c3150bda13b2011cb11161e2c6c4d5811d263d001e19880070fda008c04584c505962c7411e852f161d08f68138b1a8117022c01184d106620b2c00384c5038a04ee4df89b10a5e409a045c7ed0dba0cc401184c509a2133477c8a130aa20b2c2428b7502761a6c6658e27060e022a0cfc9bd023a2d2a045c127142610a442e80d101163b944de413b824e0d4c1808b79137a284c3f440238046067c00387ed02761fdc11e4023833e0cc43f680230d3604ec11e869716b62c0457682d1146908f65548c27038a1f9209dc0230d361a5c3f68331000e08f4165813b03961fdc58d423d8662001c3f682cb004619ec34b869b02761abc353825d16be2c4c5a18b5b160223244668aed112614bc16886ef27d246042218293034e072490a413b96c22dd45f8852b1779008e198802305960d7201bc1cb1639008e09d80230cfa001c3578e1480471b7424280230a2a150446585610aba4d9c122842a80470cc400384850dba4d9c01b85410aba15840c48023027619bc0cf86af047a1c0442691b3048b18643c5423d8a560cc416587a71776213a0cfc33105962c7419882cb1a9904ee3f6919e81b74b4c3219334806f00dc26a87c280c344045a140378dba0cc45098e27089a121426182cb01b60cc4509844d10ba067c0db87ed090a130c03986dd0a260dcc93193670cce0d1c26f92f1016600dc36b8e2706621e4420682cb26fa169416286d10db6097421080610c32171431d82d704ee13a411e8245027641cc8378fa10b1e110c14f86e9012203944bc85ee848b1d043a4872f0e4e23047ea879f1fa108f60aa89630ec20914374938c80c302cc01b840d0fda09743ff823d09ce) (ReplayFast.packedGroup 6 0x2ff242cc6af23d5207635786b119751e0e243881c867f051c3f742bf857e1dd219cc33f0f0615140bd833910991fae297852b18911c8632d81930fd50b1e5fe81c513c504ce2a28132814302845c580a1058e2eda050c0a1066e1c845d04855857206f40dc821d05f1213e90382f884ff14ac18d406d84fe132c036427f84fe26b2423c5d718bd21160e28c0284ff09fc420c1c5038e2fea41fc69317a51fce12192188e6f1fcc39b92188c9714c42958c3c88d3157c234457b9f42413c1319060897f06ec261427f898a01b613f8bf70c96133c13f8bf70c9601b413f8c4b18a220fc41584bf08ce1e8c61c857b283120fe8b39197173a4a84626427f961609fc22c481f8a6e126e24293f4802f005c24d45e9802e17a2245c01709151c9e00b87268bdb005c2f64757802e1d5a2fbc0170bed047e00b811e856f005c15b429f802e0a7a1b2c01706c90cb600b832c82ff005c0bf481d802e21ea40ac01711ad013e00b804e901f005c5c347ff802e306a3fec01710fd1fde00b91d88fe3005c9b847ed802e3f6a3f4c0171d8118b600b862c8fcb005c98147d7802e24fa3eac01725e10afe00b82be8fa3005c60947bd802e24d21c7c017071d1ea600b93b08f4f005c9d34621802e20fa278c017108112f600b84f081bf005c06f445d802e117201ac0170069120e00b84828777005c8b442cd8c221aaa13fc4cf04fe2ff46018467059a13444e642cd97ea0e1c2bd852f023a125c3e88739250e2ffc2e7862084ff13440e289ac82a70e1c4ed406d859a01b434485630cea1c1435b83bb0a6e12142af9417206e390413f84eb02ce498c20284bd098600c426b82e702a50eee1dd82cc8efb07d48ce427f836e0624246827e8b23154c56792bb0a2d01b6166806d0a6e0eee2af859080db2bec16684bf00da312c61c860718a22fdc298891b10560eec325c1cb18910eee2a983ba80db0b34297864b164e157c720806c8d0f498c275406d8f4612fc2bd86fd264a01b425f879f18d2486c7bc406da32e310462e8a650bba01b2325c2cd0aa614cc2c8ce4108d115ee3038601188511a634987a8876b259c28b4347839e278a036c52d070e01b431f86411c060ed2166cb21068e11a416687050af62fec0e384ef139915ee38281cb038a13bc4f042cd859a183c2348afb0c9615ec5fc81cb18a915ee5858479097e1e8c593817b0d0e2ca42bd85908d0f072c5cf464b802e4dbc3de86a28b230ad4343864b101d11a623382cc868f0d1c59043bba32e3904626434795f62c9c59184bf03d611e43d18b2d220216444158541232e3904594426984d225ca166c2cd163d09a613487fc859b0b343448675097e1adc1a38c471896313c1dd847708d231343148e4127c61a8a234cbf707e2181c29187050efa13bc4ee84690aaa073c624477d97922fdc3d18b9d0dfa1df49c18a5e87770eec1f8852308d31fa449b4347859a12fc1a387d516450d1e62b8479068e39042a0917f18c10d1e62b84790a5a317c630857f068e0eec49b434787e2180c3d18adc859b12fc1668c39187611e461f8bc70f460d1c7208541188618042c84347988a148461f8c410b9e19fc62186010f4d0c3e2ee85cf14c90b3625f87a3061e315c6238c5908d2181c29686fd264a1f3c166430f8fae12fc291830f0c0e1f54627893918a20fc42be8cc704862b043f28611068d1fa630c87188ddf0fc437747e58f4632d2187c5230fae12fc3d18c4b18c611e4630860307e222448bf85411c82317c33f857f061e479a3ebcbcf17962f243eac3870c0e2d723d3c7a30635050e16081430a911e8e35884ec8f3f314493e8c628f23154c691478b8d262fa49828e268be31acc8be452984424a7a24ac361071104fe29983b080e714d466e402589920c1a00bc025038a005a038c6b326e501be30b828a80db181c294402590ca135445e401780de248c0368017004a46d4104406d827e01c403688ad111901be2d2878b0d3a4b3c09f806f00e601c424a406f80de04fc03885f1066a0bbc47287910f1517c630c813f00e601c4037879f11ca0bbc2f887a30f4e1bdc66547a78f161e2449747a38b4a4b343c5479f8f1604fc03887919baa22323c5c9290e1204fc9c7851a827f04fc48843258cd60c949e047638cce197433186691cf217223abc6770d762b8c8ec449b8cf2043424d85f68ea716140f0859c8e5b0d3c02347278d261c1413a863b0b460d3427846ef9c5a33c495346e190da066c0c98faa8db7066c7eb42698ed209a2368c3ad0752184c44e467b80a20f9c91345ef86620c9a2f6d173216517ae2f59083087642122f5c43f0872422a186c30d178517a635c866b0917123424580348bc73f5c0cd902a8b973a943b8854a8b7b015c104459382de0ffa0e6c1cd1ea9163e0c5832e8a93061c24681188a8f03ac11f904516ed13fe33c884489fb459c8b7921689f7009c39944dd947e07e45574495a28e4e84879449190b60002237cfc521ca098487041538376054a226c03b01d2057403c4095812a0a3495942b78c2a0adc51d838e8827197433385c4881f1a542a98eae877715048bf424d857a09320e4c6b30d6a2bfa08bc18f243e481c08b803101ba0f242614023800e072458d802325310ce63c787d90626192423742d1964a072c58541c9804607249028b128393008c0e584d72589))) (q (ReplayFast.packedGroup 6 0xe540a844838b0215342cd933b090521b633b8613059e001c199486b8042031c3f880689073157c50a47b18916144a3bcc6af0d6232f214fc615053d120e33b80210b361b1436c886c82a316041d28482818f031c26680c7098a05422abc6b10e02506c3028a1685a728ec169859e872f11cc23088fe865b176c0464151818e0cb40a884730042118406f432d80d2031c196860d08ce11841b7857319960f248c68cbe865b160434d886b0c1a0084233847306de079c06f83c50aad0ba60df856a82ff32b42eb8a84818f05fc263817f08be031c3d8869d00d205fc232802106ca183434d8307065a053c15b847107c2166c2c282e90b2a0e5c562902716990e5e9be8779158e409c1cb92a48ef34df441c8ad10ef120e655590268cf71614112800c85d3089417440c78f6201a40bf860d1c46395c33d802106ca1a741838179018d1ec626a817e86cf07140e589fe83cf183485488390b3905fe0bf81e705031ec414081c511250a062f0888283cf132c34e8367060e0d9c0bf81e7112a0a02451cff5004d17562f085d514712256034860d06de1a740b4869b112a228c2c1892d25b2150442483350f3922968d7828691471a74034860d06de42a46da805f0752080c1b5800725b2150442483350b66493444b88a18e2e0a1a44bc2af25dd225634e80690c1a0dbc33b859d0cbe199c2c1892d25b21504424833527863eba1b3c69d06ce139a449cfed149d0d9e034817f0c1a05241b3861d057a16742e588918cf605ca442c7d51b711e76333879c8c3b199c30e433f8cce0cfa25dc02109751f76123936b0b3d1ec63d885d70bc227923d8c9910baa265a3cecd8d05f1187632c832c897700d43ff8459872642a219fd1e90b39079e0f3817f0d3a01a430686770042139c1cf847d19a21a6c9e9859b00b6187432f87ff029e1f72196c5c105e9079e265802100d2079c1c983a30faa05fc0a4869b0c1a19dc140832d0b320d9c0b784bb0ea63aa419a91e5067e116460044bb8faa00d42f684891fbe04621b3cbf30ea64782196c17f004201a40f3839307461f540a4860d0b3a1f44196866506cd0cfe2f085d5110a0cfa215c46b08b6037a1b3cbf302de04640bf82810cfa1a7422d892d25b215040dc88490ad615241b341e780d218342cd85830cce19949e981e702fe052434d8281044a3aa419a88490a8224b4665436788561e7456a833f18021ec45e6433f8bc217545404281a652290a0bfc69d00d22bc472b805f0b021a643068677004221ac19f817f09ce4d6423e8319101e4f5c8fc847482ff132c0a4869d00d20cfc34c858110d62bc472b805f0cee00841d487350cf605fc1408172867f2bc41cf833f09cd031e2c086990cee008464192e1018e12ec866433f804219dc5788e570b021a64435805f07261f54448842123de10b44498367067e251a449c5810d3219dc01092e1028e031c74f489182921a64661817f05f1223e8e3810c8ab71a541a7855b0b41220630183f1251116ce15c85b290fb14cc36f45b38b663eba034c06910fa1334187487d80d221f4313c88f1102189c0e7888c911f173c2ee9257132e073c52b488d9856175c52a42078066007c10348858396295a43ec06909aa0c3a423c84710f9189e3138a7e910326542eb8a0690ff11f4261444f92da113c142487d9516175c65b48478b9e177454746278bae329a187c627061e189c4238a6290f712bc17c428588fe14d4142486b8c564cc2430c4850ac24b423f7ca131ee91de63bc8c1e8df30344069856a814b19e435c847f0cd501a605284c700d1176e4a383668a0305ec44844838cf2120c40744b788be21aa172c2a1068d029603484d50149088699c8346814b01a422f84b70442176c03483c3014a0b9457486a30c3215042158760814b01a411086990d3a008423880df02a206fc05244b784421a64034869d0786140425790cc85e30d2406f42e985720bc447f82f4844301a422f806907861a6443082210cd20ba4261422190c2088403485db10f61fbc12d83c31c8212da318c023051112de30c869d060e008423284710c6218d406f815125a23324242833523ca12dc0118346896f2d8437c81cf096d1be64fa8a09141e27ec4d286f913e51fbe3f7806890c301a41e1850110c121ee22f8e410d3a0c1c3f7861910f60cd48f2876090f70ae40108cc902a221aa3f7c3c300421fbc33292d110d711c406f48618d3a0c1c34c802105e20bd423888fe8bb7133403445c794b6177461744b79456177458a4347850616f4143406980d2132c03484c5068d104e224856a8813199425b85c2868f0b2c44185dd0bc20d1c62d433f915605e2034c0690596072c2ed42ef96da13b2034c57309a21a74183833f0c321a6417785bf0812130c9af80690825102619f84d10d3a0c1c17784a905d2119c34e8307074e21ec16c84091cca0a6a177c6190d32104c8f2833505de0bc4259850088274a1c435433f88ce0e9c26892870d3a0c1c43d82d9081215cc1d3887b05b2399420986990b8e0bac172833f0b7319942dc84c28b8f0e9c43d82d910c228fa209c6990b8e104c0af487b8bba21de2f08b2690e7053c09148718db21b3c31d44bb8cca12ec61b486d8bee128a2edcb250bb62d62435cb2f0bb62da2270c47f09c121a60df80de90cb088461b44e18cf21ae4270485b8396) (q (ReplayFast.packedGroup 6 0x17560f9866102f2128c26c8e348b8f471c84c45b987d220e22b3c70517bd15964fe89d11841156e2a48d448aaf0d2442a45558cb216e2204c69708110c3e187921a832f18f40cb454d88b21f42294c5890a5115263498566880314dc200452d8e0e156a22cc58308b11206240876683bb1b2436281dd051113fe3588bda852f19c414b448d80ca484a22fc6bb0fed0a761f4829c83a31ac40e841978d7a065a0d2c0ed0349005604b8014889f38f472844298c021bca20fc52d0dc90f6671e87e88777144430089fd13a21cfa19bc70b17bd0c062928b32859f18440f942b1803e02cc02e8d14845745548b083cf1ef5060e142840501ba04b42274181870a0e0c4f44145811a46c40a284c2829b14c416740c78a4a31b200bc52f18e1001e00384c7002d001e00b8471002e117c00340c5830a028428b86691e4902860c2851881031e9c13680c48017009c28b40078102184400b8021000e002c35584cd01420cdc3138021056e084c2328031080a060c29f40a18e0a184401087a70c5a18ea005c081002e01a434e802101420adc51d801b0456089c2368337024e0c0c92d800b018e1e9c3e440c7858212240a681810231002e034869d0606008415b801b0456496c09380c70016284c23280b704dd031e21480c6845728ec0bfc223057d0286040801700d20cdc0508069000e0f0c15884cd02fe08ac128c6550ec508ae34b8f25018a09441dd84c303764c14194417f80d21a74181812704560d4c81288830bba3932050cbb1108e05fc03491d5105245b418085d70b9e028452242b18042037a0a8c3d90985020600b8151010201a4238860d0e0a00843498275056218ec41b83e107b636dc1ced1a921510cde26a8016830712342b2818309d50b1e7d68ffc84eb1c1438f862d04e9011e1a680468103005c2368017098e02020bfc88d0b9e177452b40a1a42e186c2764081858e005c050817f0a56119404040a180d20b1c5d880a108ca005a040cad100d22ec45de808115261de218ac2c10a9102862ca90270142175c0408a6f0c162882050c0a10102323a165c52f0a6231da115c06904560c542ee85c705960cdc52443398c0a32ea18ac0691482177411542cb949a17745f542c7802e0e740a842bf8d2e38620a8c151002e0afc2ee852f0a562d1426c8b58857f005c297852b1462136451a415185de054434087a3254905460348a270bba2bba050c60b0c062b8200bc0170629020633791d50aae20aa00bc081058e0544010861526b202843f88016814316045f282be802f0204163869d00d20bfc19c80a106a639840a8858117ca28ec010861526b200d4873859b0d2e1dd400b8111099641bc12381cd13590afe35d82be81030ce40a882c70a0e2bc41d2837f0c1a4d6401087f1083e1314165864b0101107e03487a30cde2ac420f8b9a85970b2c55f860315850b2e302860b188502062c087a30cde20ec96984ed153a2cbc040869708fa1d5c57d42c786720b2c0a892ad09b60b1a165c339059613fc2ee81cb14c113fe42d8c5a89fb185c27f433982a213140a885e11019029623e85350a261464052856110b90b3e2928c7a83cf19f4376419d8cee184c167415180d205440f38339033a178416843399476395c578805f08ce088c2a6419d833a28aa0f3c02102a21fc472b81e715e2017c2c08069040607849578619146217845fb8c5309fa2e720f3c1e70d760ce20f3c1e70d860ce60a88e5715e2017c30685810cee47a410181e1028e3bba0f3c15100d200843f885d501421a74199835326fa395c578805f06fe160433b866f23e6080c17f81e703c239840fe92af07621fac30c853709da0ce42aa45d5804205443f880690bc2395c578805f0b02080c0f08a3f255e186452091e48a9b1cd41d443398a9a18145578aa515460ce454c454d8cde17542a68b5d154517565ae8afe8aab2a5c3028ae5152e15361218ce50c8e2f6a25cc3310c220a06452828282a34ab443b8a36822f0d2c2c740c7931e175c4e94069822e131c03480c70d6e045c34a8151098a132c140415188fa19dc01085810c8a4b840a844838a5e14ac5a144299106175c1b34117818e22c406386b700d219dc214854d0972045c2cc82ed89520bb208bc4b9029e05242a6802100d2031c6a08429069621ac16e871b0e5a183434a869d0b3619942c187ff0792120c02b8201265a17542aa8969022e09ba2eac70525b21bdc2fd44b98a9a031c214834b10d6008438280691eae1a5435b86770d3a12e41bf81050b32017c2768b070cf619ac33989310bda11dc4368a3b0f8a339430285d5153919ee06386b700d2166433b92e10cd20aec40a8cca89731c6c306859b0cca199c2c18585079212e22a6c429018e21ac034869d0e1e32242c282250a9a052416e936b115a4b7a2a6c60d0e0a32242c286670cca1c3c08284b9999615542a64429818e21ac38286950d6e01a433b85a1085219ec2cc92e1102a0aec0f0919b09720be233dc0c70e0a1a542d080690c1a166c257879c885321ac034869d1912199c2c2867b08520c1a458c0210e5a12da453c8391ca6505a44ac30704dd2056063871b0e5a1c1434a86b700d219dc010805f0406205400385430f4e0ae43c6857127b1224e396842a8a9b139c38282250e361cb40108faf0dee17ec3d3863a8907008421541518906) (ReplayFast.packedGroup 6 0x47433b877902861cb43f185a704b61c4c0788099015d050e2a8934b026a089434e8307023a050c049c0230cee1c4c04c80ef02f2084404988d511ad0846112869b05c200340dd8354828719dc01186150ef2047434d82b90fc2213c1cb82f48193125c10880c8826b1544011811d0c2a4d2c26888d9026a0d3c1a587050426096c389853f01e20264a0b80af815e18b209ac4d10b2a001c09a84d5000e154426888d32696050c1c048d9804608947d785b30cce191c3898b9301250e06352882b0f9a072c1c048d78cee024c02c85ec8287008c30a8225023a052434d800702861c4c46b866705f20cd412d91850ae9235e0118677012619cc46ac6471725050e08e80230c2a001c33b82b90fc24d1c2d98673066a0d242c18575114605bc150814305160a0c3ff80af06461ea42ae8f7491a71e9458645518aa2001c46945518c1a19dc2a880071556005e33786a5002e232a2a8c7790aa225a4013833291a72aac2ca88cd8f4639d2465cb531ce904d609a8e3106350b86332865f05c10c061d283950601172e08685ca8307060c03948c9889618ba1c0cb43166a2c941c0934281eb03d414548c78c2a0a2a0c1c0cf03052306a0d882a8eeb31f43ba8700917f4cfc11e48bd8dba0a2a20ec531083906e60dc80de916b1a5c22f48b184ca3f4a427c84f1d1d1de6385877882971a540a54885813a008404c8884914b072c563488d8a6e21aa442c005041a4e7a0a5c34f02960be243ec9f907e227c243bc169098521b653880ab144521ae35b91d08e6f1cdc4b9485f981e30cc1f88c1c90b7466c4af48559ffe3242423c6b710dd20562178286901b03e423a47f7890a42623f5c0cd01091e7e343879e8b8f12242e347e991ea4c1c2d040c79a2a01543e34017802e14bc063882a8fb7124480647d3805a4da423283ac8ecf18fc3b347d18a6a131c23447cb8c0e1b023d7c2550f5d1f16982903103760ca23dfc32706ae1ebe19381b7234d1bb605181590f5d055e37681571de11e762398d5082a727740a989e28f23121c85544f389e61f2a078c0f105051a1e3438c9707020e14645468787060e1463a459189561a1a28ac5150b2213aa3c2c1c7038a309a3c1ca030396275a3bcc6b910f91dd6292852b18f11d9e33892508ec70d9c4e941cd839a41ba39fc3c504a11bce4ef89e70a8a2782117c22f22e1103e2078a908ddb05740ad8ff88dcb1efc8b883cf1f6a401400046bda2521e0c01a454b80620eb20abc1571e090b1e30685850a9508be370822f058d1a0629e84348cc301741d64627879e43f22c8c4232491114613691b8883700ec01c8000881f29c41f88a7a86b319c41ac43bfa28243d42d59146876b089417a43018ffe2212063d41b018d0a5e2988300831314b434a8533052e154c3c883b508a210142c8803103110d06297852516810a5e1a5840e84a701b459742458d2a49b20cec23909190476330811d15da047420d418d8d3e20ac99287f5052d04762768681031a001c34f882922da20ac3c786b1023a0d042658245033a13441df8ad30c4e072c56d8ab704a64402313c6810d3e20a43c2869103962adc56b938314390efe340869f10561e3c358860510be2f5c1df419d823a189c0c68681000e1a7c4158341048a1af40ce882922da1e3c35881cb2202119c580825316c10676011819d0d221a0434f88290f0a072c5808b5b270628d235ec4cb039613445a14245831a047435e84d1000e09143028d928d7b189c1a086bb0cee1a040c680070d3e20a48b6802303fa1af437288cf16c2485c30d8b5b0d2e2bc472b858107260e8c0ff845e8dcb19dc35d802303fa011c467842a8d7b072c0c6464b813a026414444f99cb63cb2129c25322c90d0608e84d1000e047412286012079091626584830489094e2f39216831b0474003818d0996134412986b11536181473a418d823a1344325811d09961ac4340800704a6063435e8b1d0d3e0c6c41587cd0fb22c3c27c834115e20dfc99944f98bca2c4c27c8b108d7b132c34080070d221af434f834190621d0c58b834114551af6382869304a618642d18541161e1ac4340869f063620ac2f287d9121a2c420c6c64b0046189c29b8213000e047434084cb04a61ac434f831b105620a43c7916d163a063435e8def15f11af62f393d515f1063629b8db1090a063435e91b2831b186430d8b170d2e2bc42c0818d07461d5a35ec54100c6144a325c11d09a2192c00382530d621a047d3831a8c4f047426886268cf718446fd466189a20472313c6810c4e1ac4003864b0b2a0c6c3018c0a8c97132c08e46278fb61ac434080070636180c58644938d6219bc8d642458d021ac418d411d89da04744d381c5023a2b9a09fc1c71579047612280070d021a7c415866f0f8604fc08e41f3a332009a08ec11d0f861a0434f882b0d622a6c30284c522022c3a08ec7c30d021a7c415869d060a19bc08e813f838a506c23389ae823b1c2c340869f10561f344d581f3024e2c3c08e8493004635a409f8b1083e7183401181f28bab0f8438741f38a7207cc31385d48c8f1844157878d050517863d38282848b178412292b88c4f095c0bc42458bc2001c340869f10561ac4300862722020912313c4c5258d182e2958e748bc3001c34e83050bc2049c4d58b0f023a40aa2f0c4c50fa5177651581f91535))))) (q (q (q (ReplayFast.packedGroup 6 0x32c148828d21d2437c0ca909702123572073d0ed0e46499403e80ad21ea039c21c88a521de12bc82c880125b6425c07d827a81cf1c8c92583b7107a4e5c1af90eb21de10843dd407d81ee3cb403280f31f8600e404880f921c603440668e091c1605541ef815d0d92405408384b3095e43b445290f1034e08b403e872325c6492c0d280e7107a0edc87490df21d60d7c17681f100ba00d2116c0f71e5a0f7c0aa815d202a12cc08391fb1c3d01f6070876d00f902b607b8f2d01e63f0c01c80e107ae08b487884111c3e02b403d81a1895e0f7a056c41121da110411690f101f2438c14980f71e5a01940798fc30122038439180ad0eee068484b4411845a0ef625590f0845b03cc7e1865b034e03cc7e1809101ee3cb422180e101f2438c14983d721d601946ee92e30c324ac41de8e1f082208b40668e091c16016c2599059094e12c43ad919b01f600d41b990ef156a09748f9441181ee12cc1ef43bd9e5a1d3c1ef84b3077a43b20d1c195212d02b6392872f0e460f5c87580f921c60a4c07b8f2d00ca03cc7e180390122038424681a50eee43a40d19059021e02b4208939521dd02b605682611ac2437a246c441087a43b433690ee854f04342fb422d81223cb403287770ef600e4871822d21620a9c24643d787ae1d8e0d381a321e212bc82c43d787ae43b422080f921c60a4c07b8f2d00ca03cc7e18039012203840688ddd25c61d8c246844d02aa0f7c3649015029e47ea3b1c0f71e5a03e43b690e28cb7066c80a43d781f2438c14980f71e5a03cc7e180390122038406980cd1c12382c1eb836b234a12ac25984a721e241641ef8443034e12343ad822d01f6466c32d46c99e5a0f7c0ae88032029184e6be8d7b0dbd10ce2af8e40884b184c34786750d72388c2c08393203d0a260118615113a28ec11293d30732230409390e70cb2199c3ee86770dbe10943258537086615341449341110622b417e884f06461d9a1b3c3670ec505660ac88be8733197c30a90e70b360e6421686c911ca049492948e58842176e04685db268a05e2434cc31038a282c0e584d119551f6e3208132808300e40208ef08ddb112443444918dda12443ed43bd907a0ef489d85b121d523860ca8fd691b328f49e58aac86730ce456f473f805a1cfc35e45ef857217ba46bc00721ed1fae00c87ea888f08040ff803487031964333838126a10cbe199889b065d07960f2844691ab235446b8f73046a3cca46bc23f046643f246ad1251ea208dc87248d398ca31ac30d8c68919b42a42c192488eaf4f0c14d82d704a11d46035809708724aca153c0ed04ca071415345dd8bba2c521b3c15506ce071c611462b80be01649a044b98c5617321d2c52309710e5623e8395074a1d5a212c67711990b26068835081cf039c04a4015802a1d441644423884610923d7ce6f2491152e00d854a8e9b1ebc0c5874c919b184c8ba48cb80ca01ac7ac47ed8c6a1fb2460c39f27a52296876843f21e1220603487888fa339144c247b1861e00123bac775071d1e9629b84211b5909f636e827d139117b63ea80350bda3f7c3b34791947600d4100854c81271a6c3ea809300691dd611285ff8d3617fa3b3c2bd22b11b365cc93368d0311fc35c86790d9a321232dc05f006918fe2cd859d00be17b21c9c39307461f52248c0010922099480d463da422266230ec17b16a917fe15e9364819f033c24045e180ae1f1a2d3c7c70d010d3e1a7842a8b2b006401683ad26d114c606e862e89fb466c01a42e780664482165c17b0cb509ae7e385b11fc507ae01184fc831b24f418d4017801a005c59b8189802e00340c084ed0d62001c9d4406d80460cca00bc06d002e04740a1c069127a2332036c01700da18046064017898a01b408e8069002e13b459a86b10c02182a00bc11d00d2050c0c686bf0596062400b418d823a01b40a18069167e13b40c486011195050e08e8069180e07ac46140ab815609aa036c53105ce0034303811d00d206341c1806d098e301c2ca811d05ce0d2c3038069031a13b4358831b0cfe1a8c0a142e78a620474034800d05ce181c4618b1d031a0e0c12984d91a990b9e08e806905cd1656583859502390b9e3038c0711860b9c0c6459580d214c43038e74831b19bc0c6863f0c7a24ca0c0c7a5166d054e0c081528aa318243038a9e8a2319d43c8414b857a052a25cc6b11101125e06884b885a7185416943978b021872192d315064902fe29a80be87034f0c17c42e7870e2d32170c31f0fad08460cb87670635050e59c8387168d04d604d809f0a2d02be3398485015d003672b800c81e31f943d84093829e0f8a006c0f1012600342628007099604d40a1866f0d4a1dd441541438cde1a944608510826b1f442af84fa81e3024c26584c502860844006811d012613142ff869d114a1c3c1d28677004604d40788e3906321e32108cc09038e273a0a1c6030a21003604984c509961d8408e8093099632242c28007044a131434e8307001a0cd43c492970a22186c1b341358046197c34d860d0cee0e94078809d0602132c0a7830705c102be17384c281271544011811d0d36185433b80af01261c14396871b042614fc2af84851b42498442385e0812704d4057934b0aa2089434e8307023a1a6c04982b90fc20bd40a782b709cd02be34e81350aa2008c183934b0c2a) (q (ReplayFast.packedGroup 6 0x119c1a2406384521a2a00ac11d000e13b434e89ab10ce0c1c0608e57219e26dc31e86010afa184435589bf237e20ac4148835100a45b43b980fd0c3214a400a89a925ee0a8412d8220802b04744d584ed0182395c4db80070d3a0c1c867863d0c0215f443386110d5626fc8df882b100a20a48b680fd0c3214a433e8843131a07dc358866f10c6041c19a90410a82018c8a18e45001e429414e801508ee040c37d41078572219c30886ab137e1a6489782f30dd212bc8a240fd83ce023c2fc8335135209042f740c189da219c0fa80c1136e0814300857d0c22235c35589be81831a7400383071ce239cc08e86991356219c2c08af10fe2017c4df91bf105245b4060861903ce023c19a89a91ea60ae40f086bc81832bc402f85810d3214a42e185c504060dac0608489088d03ee33285990945039e1d0800881c30d3c73f408f8676220201cc1cb1505004e269801300d228f400980e10012134c15f806910d216ac047803b0d3608dc7ac836502bd004e01c80e100120b1401d83cb1ebe039c0098fd701de443201cc03b02f203842ea808f0bfe1a6c33b80570ffe0a7c8f987d525ea0bd2009c0e700763d7c07082bf0baa023c00482c50b1a0f2c0f1934d0eea3f5c89c80390e8a114483d87230e4a44748a1925d0e2a0a3c10b80130716103446640e781ce0524070803b0d1617542ff84c71a8248fc2f140e781c2023c34d836505e9023e0708009058a00ec1e5809b013a023c04c809f00423f5c7af910d22864294071829501de1a2c073863520ea451c0d48101027503be409874481cf00ec07082bf01ce00243458635096601ca073c09f0042027444c897d0d1618d472240e18baa00ec1e581e101c216941e1817f058a232c073809b013a026404f80211fae3d7c8869143227e429407193bd08721ecc95891a10f7241d4175912f0356237a073c67701c216042ea81e102fe00ec0bc92e1071e2bc2070cd8d0ba903064078e78812f0c24106407d8046231a01dc03b07ca1c3a03dc86902d60122039d3a1077d0126895912e8077135402889a08023115c37b862e801f0c8c12d400980e6069c01d90ef00224054004815321d60124007807d07960f9c1ed8f2d21da03a403d92e30ea101f60089015026e003c0a98073034e00ec8778011202a025c87680e10ea203bc946807d1c3d025e007803b21de01cc21d81a7012e12cc07390592342019c060824881df003c03981a7007643bc07084990ea101f64bf807c818303a427c400f8182004480a815321d6012401d90ef001203ec82c800f1e5a12cc8768e1f01dd003e07d9059001e438c07e90df05321f7a07ec0fb20b2003c8718011202a066c91e8fc2801f003c148828d052643a486f90f5013a20da07dc15321d6004480a80731b9204b479680fb1f86396c008901501fa00ec877843b00120f2c1ee810721d904b68d087290182054c87580090259054e00890150e2e04da065c7a1034a1dea039c07321e2032c2558011202a054c70f819b1cb63f0a0a9d0f10892032c2b9800f08ea004480a842d026f066c7e1407380e643c2070c0e501d213e47e14073895643b401d90ef002201cc80a40cb895643b401d90ef002240541e58073895e4e5c03990588077032c213803a80e7468c6e4403b81c243ac00890150012003c01d83db232233d4412807315e213440a98e4c825b4e14879410790361d243db883c81c3038406540efa80201ea073c011202a002425980ee81c3003ca0740cb81f63f0a03ecdc920b100ee01d8f2d01f601f201dc0e721da004480a807500761c8c925819b1f86100c38b850f21d6387c070403b81d2004480a803b21da0024065807a81cf0044073901481f7004432d40efa73a4162073c193212d004600884d1012101f60778fc2802301f426a8011024d01f603e801123ed01f603e90eb00220024273816d02c63cb482c80e9007e039c03d872324ca1e04162811d1659039e00884e702da3cb403e81fa81c3229441e407d80fa00443b8407d8212425c00891bd085a01f2008c009001e004425080e1098e209423a92ef21e21ccc1278e1f09961c6c37940e18022003c22284c708e902b613288be8023103424784a121d6093c79680fb01d200fc004807b0e461c949328715092a0e248768011096604dc82c4091898a049a004c1550012258c796400980ea0f7c259807502ba40541ef810702aa002484b812300aa01f2004c0750342229405690f1034e057480a83df020e03a40328155001e026c0da930505ee00247e18091038e481c6b084e921be05f414c883721e9002604d812d00120bc450f81c2815b01d41ef80ad1f86038415c81951426425a070c0ad1f8601d41ef8155260a068a056c07502ba405402a83df020e0554091407d832a3f0a007c0f901e603dc8718fc31e5a01f4007876d0479003e05690f501ee3cb40798fc3019a3824705800f0796066c80a80e101ce07ee87580fb87a643ca073c4a1231a0dac02e85bb0b6a1b4425382a681c33cb487680cb87a243ca007c76301ce003c87780cb0779003e07c90e301e63f0c07b8f2d015a43d403e87630336405407383db0966416439287110e46499401c80d3019a3824705837319ea469425389610d164b6c085800f0bee42c413281fa8197038407c90e301e63f0c07b8f2d03364054391806501a2) (ReplayFast.packedGroup 6 0x4fa0c2c1851685090e276800712e508f622c82e6845b1c6c39680de819f01a435240c7818a14f40678cd1073e031a110c6b911564dea10bc51f0a8a4082109c60115e5083e028888282af055c45141eb8a4607aa0fbc10b1d4906762c48864826b21dc273403d807a0672057c69b015d03c609a80f083d7180c20c41c3894e16420c6c6bb0b0219dc30a8a3b010e22d435e82b90e7d06260288b2682ff1b3c9858870823f18542a18571050d039e13680bf919218ea050d2cb175501862768061166a180c0c68b5f0d62039c5ad88cf01422d643f8821716c10286030818d16be001c0c484ec80c306345af811d000e018427686b1014218440738b5b1626233c0bf86790a0e2d643008e750d421aac35c80c5080211fc5b08645017e047c963417f8d322d7c59280a1119e120c5a183590d4a2d6441586770b022bc472b87cd1a220dfc1c981ff0bd24d0a030c4ed02fe2d6430088cf0142039c5ad82cd16c21ac42698b5f000e46fc41584c700c105fe0738b5b014228ec0bf817b89a604a400940e781ce070c5af8a350bb205ea0e1c5d71469039e0738b5f023a169407381c316be2dbc418874316c22c4c05081eb09da186c2608603011e1e241078b3516020cd4062869b03ed07ae05085a501ce070c5af8b6f105620145b08b1309da15fc30d85f9011e1e241208b01066a17ba073c0e70e1207aa073c5a515da28d4114821501cd070e10987950385084e0e1870503d72c4c27792c682970adc0a584b683872d7c337867f0386120c34f882b03d62cd427686b10c061c020fdc6031ba507ae4678b5f112604720e1cb5f0cde28d4203882b03862cd4a0d84ec8387028438286b703d502860508b5f031b135c3d6417b89a62c92050caa503f62d6c110818d16b21824276817b0d621c142e7867f24520c6c0fa893d01421a820c6c22103f62d6c33f8aa509da001c3588605031a0c6c28e86a10386084a0c6caa509da1814358800703f62d6c33f818c84432d843578aa509da08b4302823d15e507ee08e806903f62d645528a35281a08843518b1306960a94580826909d908860fd8a35154a2d645b0867d166213b20fdc8cf0fe20884578417b845a001c3378aa509da2c0412186050d622d6408e869504ae249c36086ff06360fa43b7874b0c8607ec18b86cf02f620e45a7425789061a841168b5909da15f45528b010486181429a8257100e16e42fe4257800e092699286a4845b001c55284ed1602090c5b0822d0cfa120c350824916b202fc34f8285175e20aa124caa5045a120c350893d16c2001c27686050442334414283e9237e20ac4028fc115e22d6a11ec93d018a1a82110caa516c213b4003860504420e7c24188c2845b13b4302902716c1088655284ed0c0a2d843578217927a2bca0c4cb35127a1df40c4405d80ba1c3a0fdc7f31c1a4c620f9c4590f21079e02c87128357154c72084d1035614b46f3845d0aa61c1c930853308d106ae2a98533099a1e2a0d1c26b1fcd067e75383cf1d2d057618383b482af03140f9401582ae0d1400a84cf1379055e4db80510689005634e8014818314ec2a74015937a030400a89b8818326f4276857d0c02001c33f917903ea030400b41098be613b205ac47f06dd014623386770c1a01443bc89690046118498e4091812210ec221915a8123455c21e915e80a3133c26880b508ce014408481c510bd0146306846724ee02d4268805101221314093819f1dd9024623384cd09a202d4048860d24ee26f40ae815b108a0f442628127206a12cc7fb4091a67a0144306846724ee02d42688f5f228604240ae80912055042643e8a0c816b1344233800d000e02d4100830725361b6c8158123021206aa05ac467001a13443668467001a133405a81e715e102d608e870b08ce00348dc8051000e0c2c05a83b108c211cc19981fb02ae481c44381a283f71334028800706161c2c2688467001a15cc08e80b507620ccc23984612372131415c860d0cee0dbc34d866b0b0624b48c792d10316219c0d140b58dba183433b80b4810f4c242ce4051899a119c306867703f601442ce870f0cbe199c32c805309b624c2028c4cd00a211cc04341fb899a1e7412b870e83ef0ae442741e7898a40ca0f1c4ed0c362dd20e3c6831939070e0628332820f2cf45ba810716a906ae47090a483431a6c995412d948e296419e8a94818b207c2b080c50e1614dc38280770855031629b849b0142031429b860f025a068402f8203040a19dc24286b925f504b629b86b9014203143078205076247cc04f85f510ea081444d91b9065e06a4008812c835319dc92041a385e2247a0d0c5e10869028605081a10345069608e803980722962039c0730011068e05087a50e1d06860c3809b0a9906160e58aba82a71a341fc413789ba2da2050c0a1026e10aa096c4f10c7502860508561004d028609681370a6e10ac235818501421bb428b41378c1e14dc09b413ba81a072c2ee41378032371c3e940a1830a4b04050412d825a009c04e813a825b183c29b86b9025a1b7c18e8dac825b194c29b80a108b604da062c1530a6e0cc435c812d07620314198817d8cf610aa096c1530a6e1c1438580770259057e2b087a682a7207c04f813b8ac210aa09bc46b0f5104b629b8331018a10aa083c3a509d9040e1a582b90b1d03f610a80088183))) (q (ReplayFast.packedGroup 6 0x12cc8b04165836a043c09e415d83e207bc97a41578d2e3a7a0a7c5370559051622481b8826310ec21f908f19ea422207cc319060903d607a80f9000e13b45e28249100d048e08e811780a20032080c503004d03f60e9815681f303e492140fb8ce21f2a07cc4cf11b503d645c81cb11a2014403040bda25a0d6c88d40b7884e02f2059c1bf0ff9029e08e8609014e07e403481f5014a005c73a86b30d6a28cc0628a28814f04740348609042202962958060812719e4273408580460b3a033c4c900b7009408e84cb098a041202ac61d1611014e04e80210fa1013e9a9828a809704740824035913e03f44784025898e132c33c847d0d3600d4012804b009e1324029830f048e0c2a029c2e710b5013e265804b03ea0094264803500a636e402784c50af20c1c9c384af1c8204142b283bb11ae1d82027c47d0d36009402584cb00a600d433c8db900aa1e4c36c829b009e466c104801900ae1aac29c84cb09920c1c29a80350d36029c02d887f05d6481c7d8885280b712bc37c86ed1991015602986790d36012c23e919b004a15dc10440538996012c012869b08fa197c363805300b612e402a8b8f0945016e02584cb08fa1b1c012824702f2016c5c782db27ae128a02dc0530cbe1a6c3ae85cc80ab1ae432f869b01a635440bc84b905b60b7c0a2405381fe1b1c35c86b70996012c162847d07660f141e391b125ce014c26284a305d2480c2598a19048e49e41c6847b02f2102c1a182db0876040419683eb128e09cc75183ef01da49fa029c47d00961b1c2bb802507564b9c35c91b10996091c0bc82db085a0cb2025c4cb098e1844264804b098a014c786813080a71274011864b00a600d401284c90d3611f433c805505163a2402c805b0d8603e43de405ba5d21b7a02ac023004a19e402a8e8906da016c36f8179128e0b6c046405b80a6009402c803508fa19e43618d1f085a0eaa02ac0530cf20154011884a80ab18c432f93490c6a4aba029c04b098a00942648035004611f402a86170332120404280531b72162c0f68307115a220a029c04b004a13240294055898a13240984053861e008c23e86c50d8e0c2c25180530109012e308804a809f0dd48f182e30b15012e01284c9006a008c23e867900b6012c00e801f00aa4d040ee83190b16013c17180a4809f012c00e802300aa4d04145805b0c961a6c43f85570979012e02d80230c96012c03380b30d3611f401a86791b7200948f1858b0aaa150426284c90d560c1c049804e816700d40258db900b61324052c307270d019e01a804b1b72016c0118679093e1b7c03386a9270d019e02580351b72161c01982248097016c01180850942131416283c107e60e340258067014a0d7c9878a1906861ee408087410dce075c0ec83eb26920fb2052c6b90d6e11f405280b32332023422482e8816705e435c869b08fa130c1b191b1011a4bf416d894707dd02961c681790d721a6c16285a5014a130c8d8808d05b6480c1f589470686075c1f7828f043d029635c865f0d3612ac8cc808d05b63b542e6408982f24c1c046405b898a132402d8873026214f4158405b8a6a12bc27d8230804b132c0128013006a02246dc85830b0a11f40d484c90d3619e41f18bf3029e016c29c853d00ba111c098405d819a035c23a405b8cf21a6c01a847d011206a41f1814f1b721854011805b094603ec325830080b7022433c869b006a11f40d483e3029e36e42c28bf30246016c02e40898996131c32f8be50992022497440358cce00d48d584c9016600d415e82bb05720292059c4cb006a0af415c8183031e02cc15d820900ae1e4c44a40b38996131409840a58166132c0918f0c806b03d415d82bd014a026401a866306020b9c1c882b90046191c05b40a5857603d415c802309421c4c0528cd1090236943ea40a58cf2198c011849d01ea132c26482bb057a1f9415c86670d36029438981170dbe1c1410482bd0572198c18080d5060e0d540b241178576378207ac2bb0572008c02f81e68167008c23e86170166066402d9340810b3a2407a808481f3131c264801b099602242628f4d029e0af433c811b060e03e4664918f022e04c600b8104822f06fc014842a81270cd408b402f812600c400d8029005e19dc2cc85ec8237053c15e802f0d36057208bc761109204163c287828127024c1ff40f989120af42ff817905c5024e2c982bd005e00a4018848900361354098816d0cee05e40d4809280fb157c3f79388801b0a1438d87050d2a04141498ca5001a157c9c492610fdd0036142817b02360a4c382860d045a03e4079807d03fe003407b87f10e5a1a5435b8677191219943338625012e045c26483010996288c0a78015094212420ffc6b700be47cc5cc8301075101f635b8677004601f42a181ff27b2166431f82b904b5045e38286b7237a14fc1d8811706650a4e08d87f1052a0a4a14cc58306f90a561128d8d058d0a4e34a8293052a21ec1224295823608b407c80f7052a05240a793070f910a5608d81050d2a1fc414a801107390a5608d822d01f21834382863a8527199c854410582361fc438d870502f604141e4858321510a1608d889284f7072c03041658042027c04e809b02ca215c8a1426b9ace35a436f426983c216f2037c3a7075a016403742578a92243a09fc13f133a072c4d1413f838a) (q (ReplayFast.packedGroup 6 0x24b48c740498c2a167c2c08583051624b402c918f0ffd00c651d8223023a014c1988a3b0c2a00c472b85d521ce167c33286670cb2160c0318125125a130c38e87c509ae05a443488ad025a0122031c331051624b402c84c30e3a113a018c053023a0594311818d004e185403180e704e61b3c38482ff10d200c431981ad00e500c617f80510c2a00c49ac8487056e144c75280bd04dd018e311818d0402014c1988a3b00a2185433b87bf020219a432e866705824d6411e91ab056e20840bf84c300c61c74903832a82cb080419886bb1476014433b826d0f7e19a432e86672356076c080836b09861c741958165260a135c0eb41018f7e199c32e810108bd076e1988735031a04063da83d881e30abc45040bd806208f48dd818a80c7497c07840538662014433b87050ace040402986670cb222a405e85a1069a018a05ec331115219dc2b380511e4a018e21581da80a7040408b811d0c2a0cc402891ab0742011c38d861f2442079c02986291daa38f43d391ef0856018c05e40538c3e014c39341e78e0a045c1d0861f0e361a4c02386151476088c04391ab06621aec33b85a11c8221a401a81b90f4e117c1b880f3063e0a1a080c6770ace1c1408081dd0cee159c38286670cb2079c74785050b41079e30a86590662199c45481e70ac616042c18665069a00443d38515030e111c16941e78e0a18ec2d684f10b45077641f87f70642367a0edc0670a7d076679082ff03af0284004408f890605e41ae80cf10561e3c276808f252e186c2f392d7160902860508038801f0cd4198824d001e092c15081d70aea2c7494b888083af21a445b8683163632740e58be2814321a4050821503962e5a05eca59081e02f2047c0690dd601842a28b11011e2bfa0eac6b31111054e3848152836b15a425f871e8333045c382811d0d260e8428d8a3d022e047434987050742146c0da819910d2002410a8af483a7001c2ec886883734fcc06f41b58c1a1d4c112819984361fc2068c0d12402319a0cac051001a047426584c90209049623181250b3d060e87c86271e710246062809082f3033c41580690cde1c0446186b316ad05de33b85ca81eb46f46da82c2819703d4065403d81ea00f209cc0f5027105b607a8d6482cf03d439e415d81ea4aca098cee502e60052089c02509cd043e4208014821b04fc0538564810716941d982c50d7611ec11092e701060fac16e83ef071a0a3c4fb8343043e07540ed825b07d903fe24281a881f31c0c34486b70cea095a077c61f0d121adc33a8e410d4618a420493e081b3086472040c388ea4bbc8e240b78d12411a051c60d244502461028016807f05a421f843b0c1e1194273867519da108c21785371fc2481c0ca90ac806700cc13182651c4900ce6ed82611bbd000e05180910c6a12d421f8437087603e4259825d016e00cc001810d01fe00fc2548756807f150421b80ff087e10ec07c84b3016e09740198003021a05a401f85c90c66030c97a8111027a1fa429840c385ba03641228531027900fe21f8541086e10ec07c84b304ba02dc019800308de01d446a86e30186059c20b82c5007e043c882912501de447a01fcfe31f923f7401f83d3102d043e2a08437087e10ec07c8167021e0dec33284b301fe09740198003021a027c1328261217617dc0cd901c821b34f471982611c9d00ce919825500664e4c06287ba816f097488c80b72372000c45890ca816f446412e910b0f82097c05b90ca81f320bc259912301f2006c0888113096a3a7407f825d0cd6189488982610f8e3f8207cc4b32246043407c80ff0966448c74e825d095212d4098911304c2097c7f090d70132015c27e4131896a12a40b484b31d3a189419290ad024e064c81a40f981fe12cc74e816904ba12a425a84c90262444c31280f9278104c674e825d04c2097c7f090d7013202e495485f71e19043601980ff0966097425484b5021a0954889410d803e3a7412e826104be3f8486b80b905322062048c0a30966028c086825d0a82110c21f809100063f9488a826104c6449c221843f21b61b8c8a7863722c20f4c098921d040d04c621b840508ca05b4516410d8a82110c21f80ff0122043421b825d02624e4c20280c502ba0962098c03304a904362598eaa814703fc21d843f088610dc12e80a3211e42241ed83730262469425380030dc646c49318daf04ba2bc406293c11f52081482a40a3814609742a085eb087618d4835908d047e060a051c43f0146043431a9068821b09740bc40a382ee129c12e80ff014616fc2dd85a50332416c08682330c6a41b20ccc25d021a08dc11f863520ad043607f844d03361c8c92e80031a3a3e6c8a68d911f39028e2da85bb06e6027c12e80a31b2a3fcc08693d1094e17dc6c8857a81470dcc1ed80a30d5a18d47f88199000203cc21388248333097413082651fde46e47f540a3894e16d42dd8373013e09749e881990cf204342fb86351b22028a0ccc25d27a205bc1ed83730332498ca0e81b9036a31bc12a41b98ff235020dac63501450666210936c812312cc048418383063e9405c907f07b642341e98a2c83070974132826120a646e4832417982f2418c8dc800320a209947d1417984ba098412f8fa320a202de02b80b681df0f4c077416d887e110c21b932f240205b411b939b20ba12cc87f416da122) (ReplayFast.packedGroup 6 0x203498840298e1201440a984ef1106054c38484d309de014408781530e121834009868f09a600a40cc803b03be13bc67e833f0fba4cbc01f8041125a463c02487ff00a220342a68057099235041d19235009617641158183034616c41b4404b80a20d9a024c03b0026077c306870902a613bc34784d30fba00a49978cfd067e00fc4ab8199008201442648483054219dc2cd867306fe4bd417c83350bf618641b38761038e2c3c27980c8808319dc2c085c90106051a01fc67705be17043a982db0aaa4b9c31f403b89a6183400984d70e12258c0cc863b02a600bc46480318026183419f86771c46395c2c080b908420e8c10185db028e0672017c0130c1a00bc7118e57099240ca017c0130332183438480be8053007c8f9935908b24d52009c4c9005e197c32c87090a36003c43c80a31476160411285830cca014412e8031081a134c4968011005218d426b85a3024e0bf414480230986004c968820104f20d5425d87ff118a000481f902f207240440728041007e069c8fa4029805e00a400787090062116c90780a30cbe1854169859904fa20541d8403180a200bc32f84c9005214fc30a802319d900a630a8709004600bc32f8677029e003c051929d0c6a196428d85810cca004401485a3142620b41c083a0805f008c3848677099200bc35c814f007633f417d803080771c2401786b90cee053c264800f0c2a46ac26986b9010e0ea407a8510805f054c67e82fb099218542ce81272356003c0438a3b005e00c425d818f03e60264462900a806318548d5870923de021c33b84d30d1a0dbc67491bd1042384417e801109864b44044813c802716042c184d300b10036028811d0d3a003401a8051001e004c3378025006100d6028919e8063120c9be80cf10561c0403084ed0c0649ca014c515243a13aa009c11d0022003c51d861505fe004c4348227006a00c41a982c90e0a1a4c0dc8029036a19942448487088e1672014ca3b001e0044009803105fe04741138869006a0d4c34982c9037206dc38d88ff00ce1adc014867706ea0f2415b848902321354093403185fe089c004811d10d200d45ee816b00f644bc02485a9226211543d39117046a28f2014ca3b0cd21974333941f058646ac0888151125a474a009c2ff023a00440078a3b0c2a19dc2c08af11cae390434b935d010e0d4c0b593d7225e4b5401084470d7a0454085909f03264092008c00f1476185433b80110052004c06a80dd037a06fc2b09221011a00c401d811d02d60bfc1118009225e01242c080870d79012629888690b5244c201dc6770c7e018c0d040318e121a3470884a5074206a43cc40138052004402880130b024d742b586b901fd004e0148011001e28ec016801321ce160c014800f147600c408e83530baa089417f845300f500c60128615001e008c51d80130b3e18ac9a085d5085a4d52009c029001e004451d8013005b1c24346851b044a12bc1d0835505f1004e51d8225002600a4008800f06aa0682009c051002500a6011800f1476014430a80a3001a15a438d811d0742088c1a8861f0d4621a401a87a700260a0a008c0230021004e08e81d8802300b400780110f1a004c018866723560144014800d00ce15a421580f48063185432e93f30e0a199c2ce866303ca06f41b287a7023d00b633391ef235500a651d87f1044a1c140a580b7056e0bfc0858130802700440078a3b00a200a400682c2802318543338087235619a40078a3b00a2004404d8029005a027c06a80d7058615ac0128b9502f60ea2008c6150cce167404391ab0566003c028801109ae004c17f8365004a0e4c16b86a7104249340ab80f1050200ec3d38861006100ee353855d0063023c08388688027004426b86150cce021c8d5859d0cc6003c51d801305860c0409581491121004e15e811d06a612ac128822700f500460078011060e00c415b80130076042c088811d06a605ac0e6801480630144089804a8023185433380872356197433180510e12328c269851b05fa1f541c982d70e6a225c0bf400f9476014433b833100a6004400780310cba199c15c82c123560bf415b839519f2139a018c03106623c94007867700a228ec02980110d7618540c68225089215ac3d3862f018a121443892770a3233b40c38307056e1f743e4400f80a6003c33b8a3b0662004402440638b020892024ca3b031a0892008c09d003200b41fe8100801f00c4029800f09ae12ac0b88157268e0474434807307ee14c47a5845701bd003e26b803100a628ec0288615009212b425584af094a1354265815700c605bc17f87e10572155c7d78011017a167c10681c1055e1e9c2ae80e7001e07cc0c58b93045d003e15c8faf001e46f2073c00703a6234a05ec6771476185415c86bb0fc218fc2c1803100a6014422383150df21bb2031c331115a1a2c0b9820103ee41e452e404989ae00c435d80510c2a12b425784cb009205dc0b783970349012601884af02e600c4255815700a6135c01885410662014417f85b3066a00e44248a850396296a018c6bb1476185433b80310fc20ae431f85830b020124223918f00c6135449640638236134c496404994760cc433b861500620ae435d87e10c7e160411285830cca014402985d5009204940318ccd25a21e9c10780610896070400a81cf252d018e2ea892c80b3)))) (q (q (ReplayFast.packedGroup 6 0x194c0da93df044e00ac25b40598066000c2368471000211242a080450daa1b2c36984d50c76010c3fe881100d9013e33a80588067011436986cb0c76000c23684710002112436a8655008600cc04e81e9028a0e6a019c6d500021124001846d08e2010c30c8541008a19dc32a86d70cea1b4c02f8327050600cc0108069028a23646d98ddf1bb637941ad830c806737e433b86750cf2236401d803280871bdc059403d85fe397a019c6eb026d000e001802d009601bc33b8679000600f40198827008a33cc673823b1a1d00f633b8679085a0e9a019c6790cee0e9c2068003104e335c0228cf30dae1b4c673828b00860a3c1468ceb1cd233ba016c4ab0001000e00084ab0006012c33b8679074e01ca001c04b00e6103400080450cee19d433c80031c9e15cc21684e71a7a055401688bf04ba09940548dec805b01147278239009e37b2001c4670cea19e433b86d30daa165402583d109ce055400084af008a1b2c2358421085a01ec31d8e591b563ac431084391d0a0a440d7803d009e37e2000c00300ea011436a86770c9a195436b86750cf2194c03283a70a9610842338513026a46541b587e7005a00743a6818f0002358c0c98dba8003000c33c867700ca01d4329864d0cea0e9c233813506d62ecc21684210fce007402286d7005a152c36a85130caa46543a68259006601ac20d84e702aa12cc03d840d00c6069c03b8079117e1c8c68e8415000101de11f82391bf1019603a800300d601dc03286790cee012c23383d3079e011436586d300fa18ec75382d9046608e470e94151bf101f60228e5880cb000c025806b00ea01dc32686750cf2194c09a84e702de019441280f307a61cc2032c075000619d433c84e702de012c035807707a61b5436b86cb0da6184c03181a7000619d433c84e702aa01d4329864d026a12cc025806b00ee0f4c032844d0e4649944118daa80cb01d400186530c9a19d433c81350966012c035807707a636ac0018075009601ac03b83d31b924a340cd8d47008a109c72c8063034e01ac0748065046608e46fc8677269a09a47008e170876025203bc0450cee193433a86790ca6392c03b8467026a139c259815502de36746b78dc923421ca40cd807f055634e46f482691c1d01de32686750cf2194c03b813509ce20940b780f3281635ba03bc6752679018e001804b00ea01ac33b864d0cea19e432980631b4e12cc09a80771d41018e75c80451caa012c33b867907a20f4c11f8ea11d2222bc1b583a71a862ecc206815b0105000e03a806b008a1b2c369847107b60f8431d80031caa3a4475c8b77047e1cac93d83f5008a395404387a11d01000e02286d30d9618ec1f083db08e20f2c1fa812f010e000c7258e4f1c8e0d8421f83b7256203a40d98065008a237c03e8e2505be1daa001c06501d6000c21f80891d2e3a1441e81b30522018a044c43f047e022473b883d07f62dda044c43f01d606cc1488138800703ac0328e8b1d4e39ec5bb81b305224b8c2a3800302b9021e16e93ef106d01d603580871cda01d423880451c86019436586d307b618ec7388e67004208fc21f88370196397a03ac08700d619dc33c804b00ea119c1d38e63079e12cc733407580961b5433b86d70d9619d433c86d30126058c259826b1cce0f3c73183a7033601d2043c3f507b6012c03588e307ea0f6c03580450daa19dc36b86cb0cf21b4c6ca8e431cc622bc1b583a7176634cc330840d1bc609ac11c826502b1020e0568df480ef0f3c23383a71d2101ae0358d0b0cee19d433c83f507660f6c025807708ce13441d38cff19ee1e7c1818069019e1d541ea407787b6337c33a867909ce33dc0aa83db03620114679816f19b603b4411874724f648b40228cf30d961b4c31d8d0f010616942df8ceb00ee0a3c9ff914d0552339c677825d2371020e68786770cea0c3a035cd0b008a33cc36586750cf21b4c0c884b31a0601ac21f808309ce0f2c23883e10c76343c67f8021107a20dc3db8cfb052206cc0768166810719dc33c846d08ce012c1d3806f80de343a03ec045036605b40ae82911c09017e02286770dae1b4c0f0805e806701140198d2f1a4a097c695407b808a03ac0718d2e80ef011411b823519e5017e1a38204809f017c02286770dae19e4369820505ce2dec1d7842d009d01d6731842d1a6501ce03a819f00df01bc3cb8d0280df0f341e88cfe80db195436b86751cbe39b4792805880c71edc0b34059823a05aa022c0450a11012e02584cf05a1015e19d85450d8217c409982170ede190c084831080972cb4168804b0f4613b40c4858d0426094a025cb2d05a21e8c35f811d019e20ac2629101164101262658112807713b401d8049023a033c415848309250126091903d0077119c01d403f868200fa01dc11d03560d0401d80cf105623dc55580418cde00fe0e4870080770474028803b0cf60584036403b823a1a4c2ac852d08e6037a018c01703ea033c41587f504860602017c6b3275900b65d9806e80531a4c6cf807d10ba156c3fb401380261c24306819902a613bc26987dd005e00a42fd80310a6100a6017802902a6004c306833f0332014433b803f018a14dc03b84250ce61614016402f82a61c2426980130c1a0cfc0cc805101a200bc01f81df0d7202d4641803a807f00a4028841280771c24028860d08ea) (q (ReplayFast.packedGroup 6 0xb4170929c803b023c308833100f6010c02880030d760b3c039870b005a0d341a48497048200bc236807710e2186490c880b0e961d6442881eb0082012490b801c811f1844198807b00861aec167870b005a014404980dd069206ec0db81bf05fe0294054808f05461dc41bc81308153133403b40a58c220cc403d870b005a4eba049c09306620d5c15c87d681270144198834d012619ec3d340938d261562026ce2d0ff61d643af81eb241a013201cc4cb014900c62ef8038805f00c401781c509a20052017c02f039600c2001c0030125028600180a0806b000c01a40a780064a0202ac00300a9029600181048147000c0f14039800600e204fc00310d1026e00188d8812f000c436409580064bca048c0030161021600194128103000c42a407780061e7a038c0030d0d01b6001843080d3000c3c34065800628ba031c00311b9017e001897080b3000c495404d800631d2024c003174501160018b3c8083000c607403f80062c6a01dc003161100de0018af48067000c5a54031800630ca017c003195d009e00188b2803b000c64a401b80062dd200bc003155900460018a22801b000c51e400789aa012a001c017000600bc030835d006e1a740038017023a009c00680cf00c200c400e83991476004441587d903962c3c45d82cb03e6010c00d82bd0916320c1dc811a806313b43028094801b0034555402f804e005c0038003001e00bc555800f018a010c03084ed007e0162017c007002e00bc0199290805f001c0078aab004f047400b814300060474067882b0cde009c0bc8701018a4df2013c017014900762638048802f0144003c007003a005c00180270239001e00e8017000e0bbc461401d8a5600742628060804f033c992802f103a19bc19c86fc803b001c0018027006214bc461801c806300bc5a2402785de005e0018017003b00bc5b4401789da008c308801700f600742338007237e20ac017814d0076010200ec0170e16184400391bf264a00bc198802d00f60114021401780c2047400391bf105245b4013833523ba15040018017003a010c1aa882d10c235d40e140278006005c00e8043000e14ac01788c30062287c20080270aca01b4011867b090a1a6c35c861102923ebc84380650b160d1c0af8554804f184435c8023000e230c018853700be121434d82bb00e218e41a3401d800e452c01f802f004a099a00bc007237e20a48b693250cfa000c017881d0662047415c801700864f6c13885e504fd005e08e852b000e1eac00b833505720cc48df88330eca16cc7d7806d029215542a0856e802f047402687ab018a005c15c87e10d76001c8df882922da47742a0869b090a01b40318ccd004e00741e38513010221c2026c11d05720cc400391bf105245b430c878927b60cd4021806d0f560ae42d985b71f5d00ee01781808007048c01d86b70006119c00b80850409000e030803b00ce047406793250d2a00ec337804d008607540ca803b159a14f4001404d807614d43408017032a024403b403f986a20ac3ec87cd0e4100be08e80cf105600bc0fa80690fea25cc276402f802e00bc030811d09da180403486b10c1500be026811d09da180401786170a7601ec039803e809b008c017403f819e20ac3378025007d00be017856d014e0252017c58d00c20bbc04b804d06660474067882b013619bc017409b8d7201ba017c02f0085025e08e80cf10561fd4034801703ea065c04b86070b2e0e1c04f8c0716ca2a8204bc11d00d2005c0fa8197019e20ac3fa858d0aa2341454f8b3916ca1a6414b84e1180d0136026858d012e0432026c4c50136010c29286b3023a033c415809716ca0474067882b009a09dc58781c5133d027e1c184d90095025e26880970996029c0c2409b8b1a024204bc48f0cde047403480cf1056025c00b81f5032e15446038700812f025c08e80cf10561f340628043241a13340254097814e018404ac1cb1535000e0018077866601da049c093002a0714616409389a232a2031c0630411023e89b913509ea4282014c6d9117900060008028811b00040ee408b80022232044c001111d021e0008096810700043d7407f80020c2203ec001015d01ee000877880f300044234077800221aa03ac0010acd01ce000833680e30004437406f800207f2036c0010ce501ae000864480cb00048f140638002466a02fc0010dbd007e000866a803b007400f858a80b3181455740458cde2cdc0c080708087022c021804509c62d52027c38500950116045804f008a0d0401d808b023a05e430384671665010e0218014809f01445a84045898a022a021c1c5162100f6269804a8067003c07e860d018e0e7c66881210b4d00b600080c08007000401d8705023a0d2c12282b90d2a1a8c2ab8003002e00b42e3831900ce1894081402d800214d45ef84e080071a541a582450aae0584215400180060504000400380020f9c00086d50dae1b2c369824f04d6066c72d8d32800300b40018001008a1b5436586d30c7611242368471008500b6019802d0caa19d40d0803c8067195401986d70652193401680010daa016475d84af05f2013a02cc6d3008a000c23686cb0c76195401986d7065200b400080590e1a013a02cc003008a11c4016867704ea369444240338136000c0008471028900b602c8033000600b4328864d0d96) (ReplayFast.packedGroup 5 0x3cc07b8205010e004428d800105aa020a008c7b10021006600287050d6e00640138695022e0d2c15c9261043a155c00f850d00fd009e00c8005045100660238005005a1c1400c84b70856012c013861100a601d40158c670c7603cc07b86190c9e00a412081f5009a012404f802f0006174439b4049800a1c1435b86890a3640dc25580490a0a007a026c0750c221c140168c6701e600a4327863b01ee014c00286b70dea0d2c0058d0d063e146c07c8049809601241d386e501124c6a024c49f093a1b92015c705097a18d43f6800b0b5d009e0158019085600b405d84b700921fb406180d300261a24382851b005a0014026804300b20814106813b0992012c16c83a7004e3c7a02cc3c919ea0ddc046404d8d121adc2748205041a04ec00f804d0dc1007e0c584f7022a007a026c16f110501260168019096e012c2158005013e00bc0cc80650006174404d919c805700b400c842b096e1c1407b862d25de202200cc02d0e0a00ac00c804900be072c02c40498d12146c1f381710fd500ae02983310cf50066284801900562214105801300c5009e01383d1079e4352013d0d307a64362004c7950011007e8e3801e804301dc2e8804c8013001411482ff000a00b40508008800b1c14314805b0f360014308863a800b017401580190416008406b80cd0132027402d8049005a11d4002802709ca04fa02ec0d9096e017402588f90136000c02482051c8200b497780f31f7a433c2ef809680bb012401680ef013613b418384cb0061016e02d84d300c6016c01780490fe20b343148e4108663f348c9858904aa081404d81292171016e02d86a309e2390202dc049005a0172024c0d90092008c348817c80931c1430786290bf50106290907c805b133c0288003099a00bc025858d03561f8c94384c50086186404f85d108ce01c43778044803b05d47ba400b80b60cc4308800b00820a0c150802d003a0cd4017800f01020122020c02d003a07d4017800f0063000c053841f252100b6232804b003a00b2005c01d005e002c06280430082003c001929108f201b4025803108520182036c4650015010626380408017003c040800b054200bc00e833500931ac426f8065230200fa018c0310005002e017832304820074005800f00060124021806503a2249c30c83e910e236b2024c00b001e000c00e802f048213a4036888b014d002e00e800b0083012c016c0c5008601a401786b1001e00e400184df0c021bf43e7806100064834840400b88ca00bc00780030afa180426f8323013a090400e8065005e13fc663861910e211c4376800b00860fc4053401d811e007430883310e16))) (q (q (ReplayFast.packedGroup 4 0x137c001801b0d5e003c005803b06760014380883b0e32216442692d307d21bc43218541003a0c4a007c02f0c0200d4001400b805e1ac419886bb001e00fc00184df0c0215f400286ff0e96002c1208011008607ec022806f04f5004601f861106620062005c00109be1ac40018601000a1bf42be803f003618440058331064e0acc15c80370d0a0cf43bf80110086006603d827a8023000400d83310d7604cc23c8061059e00ca002c005098a0242004c02300f50016297803280031c1400486950002146c17d802d0f8500060008043005a018428f801f00320254004801100c600bc001860109be001404f857f09fe249c30c83f101c2011200fc01f0012009c39680090022000c0178005013e0004021842b096e012c0128020804f008c6fb401f8012045c013801f0e0a002434a802d0a360bec0008043000a01842768015005600a401e402b839e2c52014c02908f201042e892c28053073c587401f803e002415780230cf608b2013c0670992007e0018001000a00b4017809b00d24674001809f0ba60032008c117001100062af80090002183c36c8705048a20e4453926300f9000600481170002006400486950e0a505c01184850c6a022c03c929c800300640048695000a1c1435b9233282e1cb46d0883f090a18d421584b70372) (ReplayFast.packedGroup 3 0xd426f801b0d5e003c41d92d30dfe1cec380884d000615f401f833b0c2201840118485003a001c321868525ae00dc120806b05ca142a003c03f0036003c357803509be1bf43e780030efe0ad401b80250066073c29380070029007601f801b0676008c0088611006a000c00786410c92475c18992d70a8205d412085f31aea25b4022808500624a2c20e4019801e006c357803509be1bfc39c803f0676006403087db00ad006601180110c3200d426f8003098a00cc23c801900de140402240198cae012c6e585df0019004601f803509be006c008800b00760cec357800f000a20ec42c805501b50046017803f006a)) (q (ReplayFast.packedGroup 2 0x2c3c0278e2d0ff61d7c0018b0f276e005426b80008017004c0004007899e0002002c4d30003000401f40038992131401c4001800e002c022827b002e001400080510036000c35780fb0ed202ac006400b88ce09ea004c5df0095001e000800b00760044308802f0146027c00280190086002400c80430d72) (ReplayFast.packedGroup 0 0xe09ec0058003162a13b451580050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41648 : (runProg 6 (evenMask 217) (s41648,get4 s41648 0) p41648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h87 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s41648 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R Z7058 u28 28),(R u1 Z4 1)⟩,⟨Z909,(R Z4885 u117 117),Z909,Z909⟩,⟨Z1902,(R (R Z5594 u96 96) u117 117),Z1902,Z1902⟩,⟨(R u62 Z2777 62),Z6402,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z166,(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7270 u116 116),Z166⟩,⟨Z1123,(R Z5173 u84 84),Z1123,Z1123⟩,⟨(R u121 Z2117 121),Z5733,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6590,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4392,Z7622,(R u1 Z398 1)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5333 u26 26) u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2322,Z6000,Z2322,Z2322⟩,⟨Z3263,Z6758,Z3263,Z3263⟩⟩,⟨⟨Z637,Z4704,Z637,Z637⟩,⟨Z1723,Z5425,Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z6168,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,Z6887,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3835,Z7121,(R u65 Z24 65)⟩,⟨Z958,(R (R Z5069 u84 84) u117 117),Z958,Z958⟩,⟨(R u104 Z1951 104),(R Z5632 u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2842,Z6446,Z2842,Z2842⟩⟩,⟨⟨Z247,(R Z4185 u84 84),(R Z7354 u28 28),Z247⟩,⟨Z1182,(R (R Z5198 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u108 Z2177 108),(R Z5828 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6642,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z481,(R Z4448 u96 96),(R Z7710 u116 116),Z481⟩,⟨Z1485,(R (R Z5353 u26 26) u90 90),Z1485,Z1485⟩,⟨(R u62 Z2354 62),Z6038,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,Z6799,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4776,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1756,Z5453,Z1756,Z1756⟩,⟨Z2611,Z6208,Z2611,Z2611⟩,⟨Z3615,(R Z6907 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R Z7172 u116 116),(R u1 Z40 1)⟩,⟨Z1023,(R Z5088 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5658,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6492,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4272 u26 26) u90 90),Z7513,(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),Z5248,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2234 107),Z5886,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6712 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z522,Z4496,(R Z7753 u28 28),Z522⟩,⟨Z1574,(R (R Z5374 u26 26) u90 90),Z1574,Z1574⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨Z3424,Z6820,Z3424,Z3424⟩⟩,⟨⟨(R Z754 u80 80),Z4799,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1792,(R (R Z5517 u96 96) u117 117),Z1792,Z1792⟩,⟨Z2659,(R Z6256 u28 28),Z2659,Z2659⟩,⟨Z3668,Z6960,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z87,Z3984,(R Z7228 u28 28),Z87⟩,⟨Z1079,(R Z5131 u84 84),Z1079,Z1079⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5694 u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2959 121),(R Z6536 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,Z4313,Z7571,Z334⟩,⟨Z1376,(R Z5303 u117 117),Z1376,Z1376⟩,⟨(R u108 Z2285 108),Z5964,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3211,Z6735,Z3211,Z3211⟩⟩,⟨⟨Z575,(R Z4633 u117 117),(R Z7832 u116 116),Z575⟩,⟨(R u1 Z1663 1),(R (R Z5402 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2440 107),Z6124,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3491,(R Z6847 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),Z4842,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5567,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2686,Z6360,Z2686,Z2686⟩,⟨Z3753,Z7016,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,Z7062,(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4893,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R Z5601 u96 96),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2790 62),(R Z6410 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4134 u84 84),Z7277,(R Z191 u84 84)⟩,⟨Z1127,(R (R Z5179 u84 84) u117 117),Z1127,Z1127⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5739 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3045 121),Z6600,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4405 u117 117),(R Z7641 u116 116),(R u65 Z418 65)⟩,⟨Z1447,(R (R Z5338 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2330,Z6008,Z2330,Z2330⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6767,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z646 u78 78),Z4732,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1734,Z5430,Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z6180,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z6891 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R Z7134 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1957,(R Z5637 u96 96),Z1957,Z1957⟩,⟨(R u120 Z2856 120),(R Z6454 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u14 Z265 14),Z4208,Z7367,(R u14 Z265 14)⟩,⟨(R Z1205 u56 56),(R (R Z5203 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5841,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u108 Z3116 108),(R Z6648 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4462 u96 96),(R Z7733 u28 28),(R Z490 u90 90)⟩,⟨Z1496,(R (R Z5358 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u62 Z2362 62),Z6052,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3355,Z6806,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4785 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,Z5487,Z1760,Z1760⟩,⟨Z2620,Z6224,Z2620,Z2620⟩,⟨Z3632,Z6916,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7185,(R u1 Z44 1)⟩,⟨Z1044,(R Z5101 u84 84),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5665,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2947 57),Z6500,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4285 u26 26) u90 90),(R Z7522 u28 28),(R u7 Z316 7)⟩,⟨Z1353,Z5262,Z1353,Z1353⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5906,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3199 126),Z6717,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4516,(R Z7774 u116 116),(R u107 Z529 107)⟩,⟨Z1591,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1591,Z1591⟩,⟨Z2417,(R Z6096 u116 116),Z2417,Z2417⟩,⟨Z3430,Z6826,Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z4822 u117 117),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1814,Z5522,Z1814,Z1814⟩,⟨(R Z2663 u116 116),Z6266,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3677,Z6975,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3996,Z7241,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5138 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u104 Z2071 104),(R Z5703 u117 117),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2963 121),(R Z6544 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4320 u96 96),(R Z7588 u28 28),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1381,(R (R Z5316 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2295,Z5976,Z2295,Z2295⟩,⟨Z3231,Z6740,Z3231,Z3231⟩⟩,⟨⟨(R u108 Z582 108),Z4648,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u1 Z1678 1),(R (R Z5407 u26 26) u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2446 107),(R Z6132 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3505,Z6855,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),Z4849,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z5573 u117 117),Z1871,Z1871⟩,⟨Z2725,Z6370,Z2725,Z2725⟩,⟨Z3758,Z7037,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3820,Z7095,(R u1 Z16 1)⟩,⟨Z919,Z4903,Z919,Z919⟩,⟨Z1931,(R Z5609 u96 96),Z1931,Z1931⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6420,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4144 u84 84),(R Z7292 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2157 u44 44),(R Z5748 u117 117),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3055 121),Z6618,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4422 u96 96),(R Z7665 u116 116),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5344 u26 26) u90 90) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2339,(R Z6024 u116 116),Z2339,Z2339⟩,⟨Z3321,Z6772,Z3321,Z3321⟩⟩,⟨⟨Z651,(R Z4756 u84 84),Z651,Z651⟩,⟨Z1743,(R Z5437 u96 96),Z1743,Z1743⟩,⟨Z2581,Z6188,Z2581,Z2581⟩,⟨Z3593,Z6895,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,Z7145,(R u65 Z32 65)⟩,⟨Z974,(R (R (R Z5078 u26 26) u84 84) u90 90),Z974,Z974⟩,⟨(R u104 Z1966 104),(R Z5645 u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6464,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨Z289,(R Z4240 u117 117),(R Z7491 u28 28),Z289⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5210,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5849 u117 117),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6666 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z496,(R Z4467 u96 96),(R Z7740 u28 28),Z496⟩,⟨(R u126 Z1535 126),(R (R Z5363 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6060,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3375,Z6810,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4789 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,Z5502,Z1764,Z1764⟩,⟨Z2632,Z6232,Z2632,Z2632⟩,⟨Z3645,(R Z6922 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,Z7208,(R u65 Z64 65)⟩,⟨Z1054,(R (R Z5119 u84 84) u96 96),Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z5670,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z6508,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4291 u26 26) u90 90),(R Z7530 u28 28),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z5267,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5942,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3203 126),(R Z6721 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4540 u117 117),(R Z7806 u116 116),(R u107 Z538 107)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5391 u26 26) u90 90),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u107 Z2428 107),Z6104,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3446,Z6832,Z3446,Z3446⟩⟩,⟨⟨(R u16 Z778 16),(R Z4832 u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1828,Z5531,Z1828,Z1828⟩,⟨Z2669,(R Z6286 u116 116),Z2669,Z2669⟩,⟨Z3712,(R Z6992 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4018,(R Z7249 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R Z5146 u84 84),Z1107,Z1107⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5711,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6562 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4364,(R Z7594 u28 28),(R u71 Z363 71)⟩,⟨Z1389,(R (R Z5322 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2306,Z5984,Z2306,Z2306⟩,⟨(R Z3235 u64 64),(R Z6746 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u108 Z592 108),Z4668,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1695 65),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2482 104),Z6144,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3521,Z6863,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),Z4857,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z5583 u117 117),Z1879,Z1879⟩,⟨Z2732,Z6378,Z2732,Z2732⟩,⟨Z3763,Z7042,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R Z7105 u116 116),(R u65 Z20 65)⟩,⟨Z940,(R Z5063 u84 84),Z940,Z940⟩,⟨(R Z1945 u40 40),(R Z5625 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2825,Z6428,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4172 u84 84),Z7325,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5194 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2164 108),Z5778,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z3059 121),Z6626,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,(R Z4437 u96 96),(R Z7690 u28 28),Z436⟩,⟨Z1475,(R (R (R (R Z5348 u26 26) u90 90) u96 96) u117 117),Z1475,Z1475⟩,⟨Z2346,Z6030,Z2346,Z2346⟩,⟨Z3326,Z6795,Z3326,Z3326⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4768 u26 26) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1750,(R Z5442 u96 96),Z1750,Z1750⟩,⟨Z2596,Z6198,Z2596,Z2596⟩,⟨Z3610,Z6903,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z7156 u116 116),(R u1 Z36 1)⟩,⟨Z982,(R (R (R Z5083 u26 26) u84 84) u90 90),Z982,Z982⟩,⟨(R u7 Z1990 7),Z5653,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6484,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨Z296,(R (R (R Z4263 u26 26) u90 90) u96 96),(R Z7502 u28 28),Z296⟩,⟨(R u121 Z1274 121),(R Z5235 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2228 107),(R Z5858 u117 117),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6702 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z516 u43 43),Z4476,(R (R Z7746 u28 28) u116 116),(R Z516 u43 43)⟩,⟨Z1555,(R (R Z5368 u26 26) u90 90),Z1555,Z1555⟩,⟨(R u126 Z2386 126),Z6070,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R Z6816 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4794 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R Z5510 u96 96),Z1788,Z1788⟩,⟨Z2655,Z6248,Z2655,Z2655⟩,⟨Z3658,Z6926,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3935,(R Z7217 u28 28),(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),(R (R Z5125 u84 84) u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z2058 104),Z5685,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2955 121),(R Z6526 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7550 u116 116),(R u71 Z327 71)⟩,⟨Z1370,(R Z5294 u117 117),Z1370,Z1370⟩,⟨(R u108 Z2279 108),Z5956,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3207 126),Z6725,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z548,Z4570,(R Z7821 u116 116),Z548⟩,⟨(R Z1605 u87 87),(R (R Z5397 u26 26) u90 90),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2435,Z6116,Z2435,Z2435⟩,⟨Z3469,(R Z6841 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z817 1),(R Z4837 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1846 108),Z5545,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2676,Z6352,Z2676,Z2676⟩,⟨Z3735,(R Z7000 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z162,Z4032,Z7258,Z162⟩,⟨Z1114,(R (R Z5168 u84 84) u117 117),Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z5725,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6572,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4372 u96 96),(R Z7610 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1393,(R (R (R Z5327 u26 26) u90 90) u96 96),Z1393,Z1393⟩,⟨Z2316,(R Z5992 u28 28),Z2316,Z2316⟩,⟨Z3258,(R Z6754 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u14 Z606 14),Z4689,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u65 Z1703 65),Z5419,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6160,Z2507,Z2507⟩,⟨Z3534,(R Z6872 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z877,Z4881,Z877,Z877⟩,⟨Z1894,(R Z5590 u96 96),Z1894,Z1894⟩,⟨Z2741,(R Z6394 u116 116),Z2741,Z2741⟩,⟨Z3780,(R Z7051 u116 116),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,Z7059,(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4887,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1919,(R Z5596 u96 96),Z1919,Z1919⟩,⟨(R u62 Z2780 62),Z6404,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4128 u26 26) u84 84) u90 90),Z7272,(R Z188 u84 84)⟩,⟨Z1124,(R Z5176 u84 84),Z1124,Z1124⟩,⟨(R u121 Z2119 121),(R Z5734 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z6592,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4396,(R Z7632 u116 116),(R u1 Z404 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5334 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2323,Z6002,Z2323,Z2323⟩,⟨(R u126 Z3291 126),Z6761,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z638,Z4708,Z638,Z638⟩,⟨Z1724,Z5426,Z1724,Z1724⟩,⟨(R u121 Z2541 121),Z6170,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z6888,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,(R Z7126 u116 116),(R u65 Z25 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5071 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u104 Z1952 104),(R Z5633 u96 96),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2848 u56 56),Z6448,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z259,(R Z4187 u84 84),(R Z7356 u28 28),Z259⟩,⟨Z1187,(R (R Z5200 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2187,Z5831,Z2187,Z2187⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6644,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4450 u96 96),Z7712,(R (R Z487 u78 78) u90 90)⟩,⟨Z1487,(R (R Z5355 u26 26) u90 90),Z1487,Z1487⟩,⟨(R u62 Z2356 62),Z6040,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,Z6800,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4777,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1757,Z5462,Z1757,Z1757⟩,⟨(R Z2612 u116 116),Z6210,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3616,Z6910,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R Z7178 u28 28),(R u1 Z41 1)⟩,⟨Z1032,(R (R Z5089 u84 84) u96 96),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5659 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R Z6494 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4274 u26 26) u90 90),Z7515,(R u7 Z306 7)⟩,⟨(R Z1282 u90 90),(R Z5254 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2241 107),Z5890,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3195 126),Z6713,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4500 u117 117),(R (R Z7757 u28 28) u116 116),(R u107 Z523 107)⟩,⟨Z1577,(R (R Z5375 u26 26) u90 90),Z1577,Z1577⟩,⟨Z2403,Z6090,Z2403,Z2403⟩,⟨Z3425,Z6821,Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z4800 u96 96),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R u107 Z1799 107),(R Z5519 u96 96),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2660 u116 116),Z6260,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3670,(R Z6961 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3985 u26 26) u90 90),Z7231,Z88⟩,⟨Z1082,(R Z5132 u84 84),Z1082,Z1082⟩,⟨(R u104 Z2067 104),Z5696,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2960 121),(R Z6538 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4316,(R Z7578 u28 28),(R u7 Z335 7)⟩,⟨Z1377,(R Z5309 u117 117),Z1377,Z1377⟩,⟨(R u108 Z2287 108),Z5966,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3228,Z6737,Z3228,Z3228⟩⟩,⟨⟨(R u108 Z576 108),(R Z4636 u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u1 Z1666 1),(R (R Z5403 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2441,Z6126,Z2441,Z2441⟩,⟨Z3498,Z6848,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),Z4843,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1857 104),(R Z5568 u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2689 u56 56),(R Z6362 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3754,(R Z7020 u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3808,(R Z7066 u116 116),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),Z4896,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1923 u117 117),(R Z5602 u96 96),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2792 62),(R Z6412 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4136 u84 84),Z7280,(R Z192 u84 84)⟩,⟨Z1128,(R Z5182 u84 84),Z1128,Z1128⟩,⟨(R u121 Z2126 121),Z5741,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z6602,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4408 u117 117),(R Z7645 u28 28),(R u65 Z421 65)⟩,⟨Z1459,(R (R (R Z5340 u26 26) u90 90) u96 96),Z1459,Z1459⟩,⟨Z2332,Z6018,Z2332,Z2332⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6768,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4751 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1735,(R Z5431 u96 96),Z1735,Z1735⟩,⟨(R Z2556 u117 117),Z6182,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3579,Z6892,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R (R Z7135 u28 28) u116 116),(R u65 Z29 65)⟩,⟨(R Z969 u87 87),(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z1961 104),(R Z5638 u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 Z2857 120),(R Z6456 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4224,Z7370,(R u14 Z267 14)⟩,⟨(R Z1206 u56 56),(R (R (R Z5204 u26 26) u90 90) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5845,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R Z3119 u116 116),Z6650,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4464 u96 96),(R Z7734 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨Z1497,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1497,Z1497⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6054,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3357,Z6807,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4786 u26 26) u90 90) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,Z5492,Z1761,Z1761⟩,⟨Z2623,(R Z6226 u116 116),Z2623,Z2623⟩,⟨Z3633,Z6918,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z7203,(R u1 Z45 1)⟩,⟨Z1046,(R (R Z5102 u84 84) u96 96),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5666,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2948 57),Z6502,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4286 u26 26) u90 90),(R Z7524 u28 28),(R u7 Z317 7)⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5910,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3200 126),Z6718,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z531,Z4524,Z7797,Z531⟩,⟨Z1592,(R (R Z5380 u26 26) u90 90),Z1592,Z1592⟩,⟨(R Z2423 u43 43),Z6098,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,(R Z6829 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4825,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1818,Z5524,Z1818,Z1818⟩,⟨(R Z2664 u116 116),Z6268,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3707,(R Z6980 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3998 u96 96),Z7242,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5142 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5707,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2964 121),(R Z6548 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4340,(R Z7589 u28 28),(R u7 Z340 7)⟩,⟨Z1384,(R (R Z5317 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2297,Z5978,Z2297,Z2297⟩,⟨(R Z3232 u64 64),Z6741,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z586,Z4650,Z586,Z586⟩,⟨(R u65 Z1689 65),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2451,Z6134,Z2451,Z2451⟩,⟨Z3506,Z6857,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z851 65),Z4852,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,Z5576,Z1873,Z1873⟩,⟨Z2726,Z6372,Z2726,Z2726⟩,⟨Z3759,Z7039,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,Z7096,(R u1 Z17 1)⟩,⟨Z922,(R (R (R Z5057 u26 26) u84 84) u90 90),Z922,Z922⟩,⟨Z1934,(R Z5610 u96 96),Z1934,Z1934⟩,⟨(R u126 Z2815 126),Z6422,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4148 u84 84),Z7309,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5189 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2159 u44 44),(R Z5749 u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6620,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4424 u96 96),Z7667,(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5345 u26 26) u90 90) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2342,Z6026,Z2342,Z2342⟩,⟨Z3322,Z6773,Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4761 u84 84),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1744,(R Z5438 u96 96),Z1744,Z1744⟩,⟨Z2582,Z6192,Z2582,Z2582⟩,⟨Z3596,Z6898,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R Z7150 u116 116),(R u65 Z33 65)⟩,⟨Z976,(R (R (R Z5080 u26 26) u84 84) u90 90),Z976,Z976⟩,⟨Z1968,(R (R Z5648 u96 96) u117 117),Z1968,Z1968⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6466,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨Z292,Z4248,(R Z7499 u116 116),Z292⟩,⟨Z1235,(R Z5222 u96 96),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5852,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6668 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z499,(R Z4468 u96 96),(R Z7741 u28 28),Z499⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5365 u26 26) u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u126 Z2377 126),(R Z6062 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z6811,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4791 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5505 u117 117),Z1765,Z1765⟩,⟨Z2635,Z6238,Z2635,Z2635⟩,⟨Z3647,Z6923,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,Z7209,(R u65 Z65 65)⟩,⟨(R Z1070 u87 87),(R (R Z5120 u84 84) u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u71 Z2021 71),Z5671,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z6512,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4292 u26 26) u90 90),Z7539,(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),Z5270,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5947 u116 116),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3204 126),Z6722,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z540,Z4548,(R Z7815 u116 116),Z540⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R (R Z5393 u26 26) u90 90) u117 117),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2430,Z6106,Z2430,Z2430⟩,⟨Z3452,(R Z6837 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u16 Z783 16),(R Z4833 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1834,Z5534,Z1834,Z1834⟩,⟨Z2670,(R Z6288 u116 116),Z2670,Z2670⟩,⟨Z3713,(R Z6994 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4022,(R Z7254 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5151 u84 84),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5713 u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6564 u28 28) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4368,(R (R Z7595 u28 28) u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1390,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1390,Z1390⟩,⟨Z2308,Z5986,Z2308,Z2308⟩,⟨Z3254,Z6748,Z3254,Z3254⟩⟩,⟨⟨(R Z593 u80 80),Z4674,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u65 Z1698 65),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6146,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3522,(R Z6867 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z859,Z4858,Z859,Z859⟩,⟨Z1885,Z5586,Z1885,Z1885⟩,⟨Z2735,Z6380,Z2735,Z2735⟩,⟨Z3775,(R Z7043 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,Z7107,(R u65 Z21 65)⟩,⟨Z941,(R Z5065 u84 84),Z941,Z941⟩,⟨(R Z1948 u40 40),(R (R Z5628 u96 96) u117 117),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2836,Z6440,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4176 u84 84) u117 117),Z7334,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5195 u26 26) u90 90) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z5819 u117 117),Z2171,Z2171⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6628,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z440,(R Z4440 u96 96),(R Z7691 u28 28),Z440⟩,⟨Z1476,(R (R (R Z5350 u26 26) u90 90) u96 96),Z1476,Z1476⟩,⟨Z2347,Z6032,Z2347,Z2347⟩,⟨Z3328,(R Z6796 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4770,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1752,Z5443,Z1752,Z1752⟩,⟨(R Z2607 u116 116),Z6200,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3611,Z6904,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,Z7157,(R u1 Z37 1)⟩,⟨Z983,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z983,Z983⟩,⟨(R u7 Z1992 7),Z5655,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6486 u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4264 u26 26) u90 90) u96 96),Z7505,(R Z297 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5237 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2230 107),(R Z5859 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6704 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4484,(R Z7747 u28 28),(R Z518 u43 43)⟩,⟨Z1557,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1557,Z1557⟩,⟨(R u126 Z2388 126),Z6072,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,Z6817,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1789 u43 43),(R Z5513 u96 96),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2656,Z6250,Z2656,Z2656⟩,⟨Z3663,Z6948,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R Z7225 u116 116),(R u65 Z69 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5126 u84 84) u96 96),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5687,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2956 121),(R Z6528 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4307 u26 26) u90 90),Z7551,(R u71 Z329 71)⟩,⟨Z1372,Z5297,Z1372,Z1372⟩,⟨(R u108 Z2281 108),Z5958,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3208 126),Z6728,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u16 Z551 16),Z4624,Z7822,(R u16 Z551 16)⟩,⟨(R u16 Z1614 16),(R (R Z5398 u26 26) u90 90),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2437,Z6118,Z2437,Z2437⟩,⟨Z3471,(R Z6842 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z823 1),Z4838,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5561,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2680,Z6354,Z2680,Z2680⟩,⟨Z3737,Z7002,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z163,Z4042,Z7262,Z163⟩,⟨Z1116,(R Z5170 u84 84),Z1116,Z1116⟩,⟨(R u57 Z2093 57),Z5726,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,Z6574,Z3018,Z3018⟩⟩,⟨⟨Z387,Z4376,Z7612,Z387⟩,⟨Z1430,(R (R Z5328 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2318,Z5994,Z2318,Z2318⟩,⟨Z3259,Z6755,Z3259,Z3259⟩⟩,⟨⟨(R u14 Z609 14),Z4692,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1704 65),Z5420,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R Z6162 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z6883 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z885 u26 26),Z4882,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1895,(R Z5591 u96 96),Z1895,Z1895⟩,⟨Z2743,(R Z6396 u116 116),Z2743,Z2743⟩,⟨Z3782,Z7054,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,Z7060,(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4888,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z5597 u96 96),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2781 62),Z6406,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z189,(R Z4131 u84 84),Z7275,Z189⟩,⟨Z1125,(R Z5177 u84 84),Z1125,Z1125⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5736,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3031 57),(R Z6594 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4400,Z7636,(R u1 Z405 1)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5335 u26 26) u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2325,Z6004,Z2325,Z2325⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6762 u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z641,(R Z4716 u117 117),Z641,Z641⟩,⟨Z1726,(R Z5427 u117 117),Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z6172,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z6889,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3841,(R Z7128 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5072 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u104 Z1953 104),(R (R Z5634 u96 96) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2849 u56 56),Z6450,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4188 u84 84),(R (R Z7360 u28 28) u116 116),(R u14 Z261 14)⟩,⟨Z1193,(R (R Z5201 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5834 u117 117),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6645 u116 116),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4452 u96 96),(R Z7716 u116 116),(R Z488 u78 78)⟩,⟨Z1490,(R (R Z5356 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6046,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3352,(R Z6804 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4783,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1758,Z5463,Z1758,Z1758⟩,⟨Z2613,Z6212,Z2613,Z2613⟩,⟨Z3619,Z6911,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,Z7179,(R u1 Z42 1)⟩,⟨Z1038,(R Z5096 u84 84),Z1038,Z1038⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5661,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2942 57),(R Z6496 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4276 u26 26) u90 90),Z7516,(R u7 Z314 7)⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5898,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3197 126),Z6714,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z525,Z4508,(R (R Z7766 u28 28) u116 116),Z525⟩,⟨Z1578,(R (R Z5376 u26 26) u90 90),Z1578,Z1578⟩,⟨Z2404,Z6092,Z2404,Z2404⟩,⟨Z3427,Z6822,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4812,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R u107 Z1805 107),(R Z5520 u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2661 u116 116),Z6262,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3674,Z6964,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3986 u26 26) u90 90),Z7232,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5133 u84 84),Z1088,Z1088⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5700,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2961 121),(R Z6540 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4318 u96 96),Z7581,(R u16 (R u7 Z336 7) 16)⟩,⟨Z1378,(R (R Z5313 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u108 Z2288 108),Z5968,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3229,(R Z6738 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z580,Z4644,Z580,Z580⟩,⟨(R u1 Z1672 1),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2443,Z6128,Z2443,Z2443⟩,⟨Z3501,Z6850,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),Z4844,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1859 108),Z5571,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2722,Z6366,Z2722,Z2722⟩,⟨Z3756,Z7021,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,Z7083,(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4899 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,(R (R Z5604 u96 96) u117 117),Z1924,Z1924⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6416,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4138 u84 84) u96 96),(R Z7281 u116 116),(R Z193 u84 84)⟩,⟨(R u7 Z1132 7),(R Z5185 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z5742,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6604,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4418,(R (R Z7650 u28 28) u116 116),(R u65 Z422 65)⟩,⟨Z1461,(R (R (R Z5341 u26 26) u90 90) u96 96),Z1461,Z1461⟩,⟨Z2334,Z6020,Z2334,Z2334⟩,⟨Z3318,(R Z6769 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1739,(R Z5432 u96 96),Z1739,Z1739⟩,⟨Z2560,Z6184,Z2560,Z2560⟩,⟨Z3589,Z6893,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R Z7136 u28 28),(R u65 Z30 65)⟩,⟨Z971,(R (R (R Z5076 u26 26) u84 84) u90 90),Z971,Z971⟩,⟨(R u104 Z1963 104),(R Z5641 u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2859 120),Z6460,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z270,Z4232,Z7377,Z270⟩,⟨(R Z1207 u56 56),(R (R Z5206 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5846,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3124,Z6652,Z3124,Z3124⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4465 u96 96),(R Z7735 u28 28),(R (R Z492 u78 78) u90 90)⟩,⟨Z1498,(R (R Z5361 u26 26) u90 90),Z1498,Z1498⟩,⟨(R u62 Z2365 62),Z6056,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,(R Z6808 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4787 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,Z5498,Z1762,Z1762⟩,⟨Z2626,(R Z6228 u116 116),Z2626,Z2626⟩,⟨Z3642,Z6919,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,Z7204,(R u65 Z62 65)⟩,⟨Z1047,(R Z5114 u84 84),Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z5667,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),Z6504,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4287 u26 26) u90 90),(R Z7525 u28 28),(R u71 Z318 71)⟩,⟨Z1359,(R Z5264 u117 117),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5918,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3201 126),Z6719,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4530,Z7800,(R u107 Z532 107)⟩,⟨Z1595,(R (R Z5381 u26 26) u90 90),Z1595,Z1595⟩,⟨Z2425,Z6100,Z2425,Z2425⟩,⟨Z3443,Z6830,Z3443,Z3443⟩⟩,⟨⟨(R u16 Z775 16),(R Z4826 u96 96),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1821,Z5525,Z1821,Z1821⟩,⟨Z2665,Z6272,Z2665,Z2665⟩,⟨Z3708,Z6985,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4004,(R Z7246 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5143 u84 84),Z1103,Z1103⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5709,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z2965,(R Z6558 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4352,(R Z7590 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1386,(R (R Z5320 u26 26) u90 90),Z1386,Z1386⟩,⟨Z2299,Z5980,Z2299,Z2299⟩,⟨(R Z3233 u64 64),Z6742,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u108 Z587 108),Z4654,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1692 65),(R (R Z5410 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6136,Z2454,Z2454⟩,⟨Z3517,(R Z6861 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z853 65),Z4854,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,(R Z5577 u117 117),Z1874,Z1874⟩,⟨Z2729,Z6374,Z2729,Z2729⟩,⟨Z3760,Z7040,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3822,(R Z7097 u28 28),(R u1 Z18 1)⟩,⟨Z926,(R (R Z5060 u84 84) u96 96),Z926,Z926⟩,⟨Z1942,(R Z5611 u96 96),Z1942,Z1942⟩,⟨(R u126 Z2816 126),Z6424,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4164 u84 84),Z7313,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5192 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,Z5752,Z2161,Z2161⟩,⟨(R u121 Z3057 121),(R Z6621 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4428 u96 96),Z7672,(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R (R (R Z5346 u26 26) u90 90) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2344,Z6028,Z2344,Z2344⟩,⟨Z3323,Z6793,Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4762 u84 84),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1746,(R (R Z5439 u96 96) u117 117),Z1746,Z1746⟩,⟨Z2585,(R Z6194 u28 28),Z2585,Z2585⟩,⟨Z3608,(R Z6899 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,Z7152,(R u65 Z34 65)⟩,⟨Z977,(R (R (R Z5081 u26 26) u84 84) u90 90),Z977,Z977⟩,⟨Z1975,(R (R Z5649 u96 96) u117 117),Z1975,Z1975⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6468,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4260 u26 26) u90 90),Z7500,(R Z294 u78 78)⟩,⟨(R u57 Z1248 57),Z5227,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5853 u117 117),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6670,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z514,Z4470,(R Z7742 u28 28),Z514⟩,⟨Z1553,(R (R Z5366 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z6066,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z6812,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4792 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,Z5508,Z1771,Z1771⟩,⟨Z2651,Z6240,Z2651,Z2651⟩,⟨Z3649,Z6924,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,Z7214,(R u65 Z66 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5121 u84 84) u96 96),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2022 71),Z5680,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z6522,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4295 u26 26) u90 90),(R Z7544 u116 116),(R u71 Z324 71)⟩,⟨Z1368,(R Z5273 u117 117),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5950,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3205 126),Z6723,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z546,Z4564,(R Z7817 u116 116),Z546⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5395 u26 26) u90 90),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u107 Z2433 107),Z6108,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3456,(R Z6839 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z811,(R (R Z4834 u96 96) u117 117),Z811,Z811⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5538 u117 117),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2674,Z6292,Z2674,Z2674⟩,⟨Z3715,(R Z6998 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,Z4026,(R (R Z7255 u28 28) u116 116),Z141⟩,⟨Z1110,(R Z5152 u84 84),Z1110,Z1110⟩,⟨(R u104 Z2078 104),Z5715,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4369 u96 96),(R Z7596 u28 28),(R u71 Z366 71)⟩,⟨Z1391,(R (R Z5325 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2310,Z5988,Z2310,Z2310⟩,⟨Z3255,Z6751,Z3255,Z3255⟩⟩,⟨⟨Z599,Z4676,Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5417 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6148,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3524,Z6868,Z3524,Z3524⟩⟩,⟨⟨Z864,Z4867,Z864,Z864⟩,⟨Z1888,(R Z5587 u96 96),Z1888,Z1888⟩,⟨Z2738,Z6390,Z2738,Z2738⟩,⟨Z3776,Z7046,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7111,(R u65 Z22 65)⟩,⟨Z942,(R Z5066 u84 84),Z942,Z942⟩,⟨Z1949,(R Z5630 u96 96),Z1949,Z1949⟩,⟨Z2837,(R Z6442 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4182 u84 84),Z7336,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5196 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2173 108),Z5821,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3071,Z6630,Z3071,Z3071⟩⟩,⟨⟨(R u14 Z453 14),(R Z4442 u96 96),(R (R Z7695 u28 28) u116 116),(R u14 Z453 14)⟩,⟨Z1481,(R (R (R Z5351 u26 26) u90 90) u96 96),Z1481,Z1481⟩,⟨Z2348,Z6034,Z2348,Z2348⟩,⟨Z3333,Z6797,Z3333,Z3333⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4771 u96 96),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1754,Z5444,Z1754,Z1754⟩,⟨(R Z2608 u116 116),Z6202,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3613,Z6905,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R Z7161 u116 116),(R u1 Z38 1)⟩,⟨Z986,(R (R (R Z5086 u26 26) u84 84) u90 90),Z986,Z986⟩,⟨(R u7 Z1993 7),Z5656,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),(R Z6488 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4266 u26 26) u90 90),(R Z7510 u116 116),(R Z298 u78 78)⟩,⟨(R u121 Z1277 121),(R Z5240 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2232 107),(R Z5865 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z3181 62),Z6708,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4486,(R Z7748 u28 28),(R Z519 u43 43)⟩,⟨Z1560,(R (R Z5371 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u126 Z2391 126),Z6074,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,Z6818,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4797 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),(R Z5514 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2657,Z6252,Z2657,Z2657⟩,⟨Z3665,(R Z6949 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3980 u84 84),Z7226,(R u65 Z70 65)⟩,⟨Z1076,(R Z5127 u84 84),Z1076,Z1076⟩,⟨(R u104 Z2061 104),Z5688,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2957 121),Z6532,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4308 u26 26) u90 90),(R Z7566 u116 116),(R u71 Z331 71)⟩,⟨Z1373,(R Z5299 u117 117),Z1373,Z1373⟩,⟨(R u108 Z2282 108),Z5960,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3209 126),(R Z6729 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 Z557 16),Z4630,(R Z7830 u116 116),(R u16 Z557 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5399 u26 26) u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),Z6120,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3488,(R Z6845 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z828 1),Z4839,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1851 104),(R Z5562 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2681,Z6356,Z2681,Z2681⟩,⟨Z3739,Z7009,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z164,Z4046,Z7265,Z164⟩,⟨Z1119,(R Z5171 u84 84),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5728 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3019 57),Z6576,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4380,(R Z7616 u116 116),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5329 u26 26) u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2319,Z5996,Z2319,Z2319⟩,⟨Z3260,Z6756,Z3260,Z3260⟩⟩,⟨⟨Z615,(R Z4696 u117 117),Z615,Z615⟩,⟨Z1706,Z5423,Z1706,Z1706⟩,⟨(R u57 Z2512 57),(R Z6164 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z6884,Z3546,Z3546⟩⟩,⟨⟨Z887,Z4883,Z887,Z887⟩,⟨Z1897,(R Z5592 u96 96),Z1897,Z1897⟩,⟨Z2744,Z6398,Z2744,Z2744⟩,⟨Z3783,Z7055,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,Z7061,(R u1 Z7 1)⟩,⟨(R Z913 u84 84),Z4889,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1921 u117 117),(R Z5598 u96 96),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2789 62),Z6408,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4132 u84 84),(R Z7276 u116 116),(R Z190 u84 84)⟩,⟨Z1126,(R Z5178 u84 84),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5737,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3033 57),(R Z6596 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4404,Z7637,(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z5336 u26 26) u90 90) u117 117),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2326,Z6006,Z2326,Z2326⟩,⟨(R u126 Z3293 126),Z6766,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z644,(R Z4720 u117 117),Z644,Z644⟩,⟨Z1729,Z5429,Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6178,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z6890,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R Z7130 u28 28),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1954 104),(R Z5636 u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2850 u56 56),Z6452,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u14 Z262 14),Z4200,Z7364,(R u14 Z262 14)⟩,⟨Z1203,(R (R Z5202 u26 26) u90 90),Z1203,Z1203⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5838,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u108 Z3107 108),(R Z6646 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4454 u96 96) u117 117),Z7717,(R (R Z489 u78 78) u90 90)⟩,⟨Z1495,(R (R Z5357 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u62 Z2360 62),Z6050,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3353,Z6805,Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4784 u26 26) u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1759,Z5483,Z1759,Z1759⟩,⟨Z2619,Z6222,Z2619,Z2619⟩,⟨Z3620,(R Z6915 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,Z7181,(R u1 Z43 1)⟩,⟨Z1041,(R Z5100 u84 84),Z1041,Z1041⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5664,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2945 57),Z6498,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4284 u26 26) u90 90),(R Z7520 u116 116),(R u7 Z315 7)⟩,⟨Z1352,Z5261,Z1352,Z1352⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5902,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3198 126),Z6715,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4514,(R (R Z7768 u28 28) u116 116),(R u107 Z526 107)⟩,⟨Z1579,(R (R Z5377 u26 26) u90 90),Z1579,Z1579⟩,⟨Z2415,(R Z6094 u116 116),Z2415,Z2415⟩,⟨Z3428,Z6823,Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z4813 u96 96),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u107 Z1808 107),Z5521,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2662 u116 116),Z6264,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3675,(R Z6969 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3988 u26 26) u90 90),Z7237,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1089,(R Z5137 u84 84),Z1089,Z1089⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5701,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2962 121),(R Z6542 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4319 u96 96),(R Z7586 u116 116),(R u7 Z337 7)⟩,⟨Z1379,(R (R (R Z5314 u26 26) u90 90) u96 96),Z1379,Z1379⟩,⟨(R u108 Z2294 108),Z5974,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3230,Z6739,Z3230,Z3230⟩⟩,⟨⟨(R u108 Z581 108),Z4646,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u1 Z1677 1),(R (R Z5406 u26 26) u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2444 107),(R Z6130 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3503,Z6853,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z847 65),Z4848,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5572,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2723,Z6368,Z2723,Z2723⟩,⟨Z3757,(R Z7036 u116 116),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,Z7084,(R u1 Z15 1)⟩,⟨Z917,(R Z4900 u117 117),Z917,Z917⟩,⟨Z1930,(R Z5606 u96 96),Z1930,Z1930⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6418,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z194,(R (R Z4140 u84 84) u96 96),Z7282,Z194⟩,⟨(R u7 Z1135 7),(R Z5186 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z5743 u117 117),Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z6608,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4420,Z7654,(R u65 Z424 65)⟩,⟨Z1464,(R (R (R Z5342 u26 26) u90 90) u96 96),Z1464,Z1464⟩,⟨Z2336,(R Z6022 u116 116),Z2336,Z2336⟩,⟨Z3319,Z6770,Z3319,Z3319⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4755 u84 84) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1741,(R Z5435 u96 96),Z1741,Z1741⟩,⟨Z2576,Z6186,Z2576,Z2576⟩,⟨Z3591,Z6894,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7143 u116 116),(R u65 Z31 65)⟩,⟨Z973,(R (R (R Z5077 u26 26) u84 84) u90 90),Z973,Z973⟩,⟨(R u104 Z1965 104),(R Z5642 u96 96),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2877 u87 87) u117 117),Z6462,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨Z285,Z4236,Z7490,Z285⟩,⟨(R u120 Z1224 120),(R (R Z5207 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5848 u117 117),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6664,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z493,(R Z4466 u96 96),(R (R Z7739 u28 28) u116 116),Z493⟩,⟨Z1499,(R (R Z5362 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6058,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3373,Z6809,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4788 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z5499 u117 117),Z1763,Z1763⟩,⟨Z2631,Z6230,Z2631,Z2631⟩,⟨Z3644,Z6920,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R Z7205 u28 28),(R u65 Z63 65)⟩,⟨Z1049,(R (R Z5115 u84 84) u96 96),Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R Z5668 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2950 121),Z6506,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4288 u26 26) u90 90),(R (R Z7529 u28 28) u116 116),(R u71 Z319 71)⟩,⟨Z1360,Z5266,Z1360,Z1360⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5930,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3202 126),Z6720,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4536,Z7802,(R u107 Z535 107)⟩,⟨Z1598,(R (R Z5390 u26 26) u90 90),Z1598,Z1598⟩,⟨(R Z2427 u43 43),Z6102,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3445,Z6831,Z3445,Z3445⟩⟩,⟨⟨(R u16 Z777 16),(R Z4827 u96 96),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1822,Z5526,Z1822,Z1822⟩,⟨Z2668,Z6284,Z2668,Z2668⟩,⟨Z3710,(R Z6990 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4006,(R Z7248 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R (R Z5144 u84 84) u117 117),Z1105,Z1105⟩,⟨(R u104 Z2074 104),Z5710,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6560 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4356 u117 117),(R Z7591 u28 28),(R u71 Z361 71)⟩,⟨Z1388,(R (R Z5321 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2304,Z5982,Z2304,Z2304⟩,⟨(R Z3234 u64 64),Z6745,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u108 Z588 108),Z4666,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1694 65),(R (R Z5411 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z6138,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3519,Z6862,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R Z4855 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,Z5580,Z1876,Z1876⟩,⟨Z2731,Z6376,Z2731,Z2731⟩,⟨Z3762,Z7041,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7100,(R u65 Z19 65)⟩,⟨Z938,(R Z5062 u84 84),Z938,Z938⟩,⟨Z1943,(R (R Z5613 u96 96) u117 117),Z1943,Z1943⟩,⟨(R u126 Z2818 126),Z6426,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4170 u84 84),(R Z7322 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5193 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2162 u44 44),Z5777,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6622 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4432 u96 96),(R Z7688 u28 28),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R (R (R Z5347 u26 26) u90 90) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2345,Z6029,Z2345,Z2345⟩,⟨Z3324,Z6794,Z3324,Z3324⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z4763 u84 84),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1749,(R Z5441 u96 96),Z1749,Z1749⟩,⟨Z2586,(R Z6196 u28 28),Z2586,Z2586⟩,⟨Z3609,Z6900,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7155,Z35⟩,⟨Z980,(R (R (R Z5082 u26 26) u84 84) u90 90),Z980,Z980⟩,⟨Z1977,(R Z5652 u96 96),Z1977,Z1977⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6472,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4262 u26 26) u90 90) u96 96),Z7501,(R Z295 u78 78)⟩,⟨(R u57 Z1253 57),Z5228,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2226 107),Z5856,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6672,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4474,(R Z7745 u28 28),(R Z515 u43 43)⟩,⟨Z1554,(R (R Z5367 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z6068,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,Z6815,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4793 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u43 43),(R Z5509 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2652,Z6244,Z2652,Z2652⟩,⟨Z3651,Z6925,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3931,Z7216,(R u65 Z67 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5122 u84 84) u96 96),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u71 Z2023 71),Z5681,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),Z6524,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4296 u26 26) u90 90),Z7546,(R u71 Z326 71)⟩,⟨Z1369,Z5293,Z1369,Z1369⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5954,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3206 126),Z6724,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 Z547 16),Z4566,Z7820,(R u16 Z547 16)⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5396 u26 26) u90 90),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u107 Z2434 107),Z6114,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3458,(R Z6840 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z814 1),(R Z4836 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1845 104),Z5544,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2675,Z6350,Z2675,Z2675⟩,⟨Z3733,(R (R Z6999 u28 28) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z161,Z4030,(R Z7256 u28 28),Z161⟩,⟨Z1113,(R Z5167 u84 84),Z1113,Z1113⟩,⟨Z2083,Z5716,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6570,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4371 u96 96),Z7605,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1392,(R (R Z5326 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2313,(R Z5990 u28 28),Z2313,Z2313⟩,⟨Z3257,Z6752,Z3257,Z3257⟩⟩,⟨⟨(R u14 Z605 14),Z4688,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1701 65),(R Z5418 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6158,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3525,Z6871,Z3525,Z3525⟩⟩,⟨⟨Z868,(R Z4879 u117 117),Z868,Z868⟩,⟨Z1893,(R Z5588 u96 96),Z1893,Z1893⟩,⟨Z2740,Z6392,Z2740,Z2740⟩,⟨Z3778,Z7047,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R Z7116 u116 116),(R u65 Z23 65)⟩,⟨Z943,(R Z5068 u84 84),Z943,Z943⟩,⟨(R Z1950 u40 40),(R Z5631 u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2839,(R Z6444 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4184 u84 84),(R Z7353 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5197 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2175 108),Z5822,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6632,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z470,(R Z4446 u96 96),Z7705,Z470⟩,⟨Z1484,(R (R Z5352 u26 26) u90 90),Z1484,Z1484⟩,⟨(R u62 Z2351 62),Z6036,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3339,Z6798,Z3339,Z3339⟩⟩,⟨⟨Z705,Z4774,Z705,Z705⟩,⟨Z1755,Z5447,Z1755,Z1755⟩,⟨(R Z2610 u116 116),Z6204,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3614,Z6906,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R Z7170 u116 116),(R u1 Z39 1)⟩,⟨Z989,(R (R (R Z5087 u26 26) u84 84) u90 90),Z989,Z989⟩,⟨(R u7 Z1995 7),Z5657,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6490,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4268 u26 26) u90 90),(R Z7512 u28 28),(R u7 Z303 7)⟩,⟨(R u121 Z1279 121),Z5247,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2233 107),Z5878,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3191 62),(R Z6710 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z520,Z4490,(R (R Z7752 u28 28) u116 116),Z520⟩,⟨Z1566,(R (R Z5372 u26 26) u90 90),Z1566,Z1566⟩,⟨(R Z2396 u78 78),Z6076,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3422,(R Z6819 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4798 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),(R Z5515 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2658,(R Z6254 u28 28),Z2658,Z2658⟩,⟨Z3666,(R Z6957 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3982,Z7227,(R u65 Z71 65)⟩,⟨Z1077,(R Z5128 u84 84),Z1077,Z1077⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5693,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2958 121),(R Z6534 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4312 u26 26) u90 90),(R Z7568 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1375,Z5302,Z1375,Z1375⟩,⟨(R u108 Z2283 108),Z5962,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u126 Z3210 126),Z6732,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z574,Z4632,Z7831,Z574⟩,⟨Z1659,(R (R Z5401 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u107 Z2439 107),Z6122,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3489,(R (R Z6846 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z830 1),Z4841,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u108 Z1853 108),Z5565,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2682,Z6358,Z2682,Z2682⟩,⟨Z3752,(R Z7014 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z165,(R Z4124 u84 84),Z7266,Z165⟩,⟨Z1121,(R Z5172 u84 84),Z1121,Z1121⟩,⟨(R u121 Z2115 121),Z5730,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),Z6580,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4390,Z7617,(R u1 Z392 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5332 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2320,Z5998,Z2320,Z2320⟩,⟨Z3261,Z6757,Z3261,Z3261⟩⟩,⟨⟨Z625,Z4702,Z625,Z625⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6166,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z6885,Z3547,Z3547⟩⟩,⟨⟨Z897,Z4884,Z897,Z897⟩,⟨Z1899,(R Z5593 u96 96),Z1899,Z1899⟩,⟨Z2772,Z6400,Z2772,Z2772⟩,⟨Z3789,Z7056,Z3789,Z3789⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41648 ok41648)
