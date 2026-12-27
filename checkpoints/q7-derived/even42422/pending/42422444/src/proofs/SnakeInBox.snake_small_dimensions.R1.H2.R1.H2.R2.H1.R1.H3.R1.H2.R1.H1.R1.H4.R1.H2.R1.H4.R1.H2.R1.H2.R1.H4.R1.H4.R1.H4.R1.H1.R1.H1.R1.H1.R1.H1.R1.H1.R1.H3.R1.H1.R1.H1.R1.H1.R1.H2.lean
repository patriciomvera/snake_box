import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s17071 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 7969687071156861091852) (lf 286739) (lf 286739)) (lf 16040583343) (lf 15369789603) (lf 105565599039546)) (node (node (lf 936845489248239752) (lf 8191210137324945391642) (lf 936845489248239752) (lf 936845489248239752)) (lf 13624713411) (lf 811059) (lf 136354877866086)) (node (node (lf 10478164980977407000588) (lf 8560289139485441769508) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 7449731147) (lf 3195149) (lf 2056224)) (node (node (lf 15436406946) (lf 8191327250706466537534) (lf 15436406946) (lf 15436406946)) (lf 16711950553) (lf 3506533) (lf 1130534363923857512))) (node (node (node (lf 9463472261) (lf 8560081960708442816524) (lf 9463472261) (lf 9463472261)) (lf 20669939748) (lf 9003074085041039229092) (lf 125358553464916)) (node (node (lf 10537312403) (lf 936845484885409824) (lf 10537312403) (lf 10537312403)) (lf 1026937276696404162) (lf 9224480056518695862450) (lf 1130484879725854732)) (node (node (lf 6375596059) (lf 8560226090190170095654) (lf 6375596059) (lf 6375596059)) (lf 114912791167120) (lf 3244321) (lf 1130500274633703462)) (node (node (lf 10994520702001000833058) (lf 127557308317776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9224362949183415074970) (lf 3219847) (lf 882780298318970888))) (node (node (node (lf 3020136461) (lf 738671705165398036) (lf 3020136461) (lf 3020136461)) (lf 9224227824150620029082) (lf 7047274569) (lf 9150539925943575281722)) (node (node (lf 14564139157) (lf 1044953867785797664) (lf 14564139157) (lf 14564139157)) (lf 57730333745161) (lf 9445854496202495295672) (lf 1130494775867523092)) (node (node (lf 87046201075363972919820304) (lf 127555160834096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12544200349672429731860) (lf 3440955) (lf 1130507971886301232)) (node (lf 95119232770189) (lf 14832803997) (lf 8412490002516081475612) (lf 828759097586614280))) (node (node (node (lf 1187857) (lf 91269531746326) (lf 1187857) (lf 1187857)) (lf 105565935583406) (lf 199018987405354) (lf 136352864600136)) (node (node (lf 102815008792731) (lf 8191147092427720228900) (lf 102815008792731) (lf 102815008792731)) (lf 745547) (lf 25636487262) (lf 1130496975293464602)) (node (node (lf 1351717) (lf 14497022040) (lf 1351717) (lf 1351717)) (lf 1777753) (lf 3490133) (lf 1130531062973005892)) (node (lf 7449485359) (lf 53332689952801) (lf 8412724189696705167388) (lf 122054918258696)))) (node (node (node (node (lf 1597573) (lf 882782497342226444) (lf 1597573) (lf 1597573)) (lf 106114751783085) (lf 1876069) (lf 126456320278586)) (node (node (lf 10134659219) (lf 8191327230915257237530) (lf 10134659219) (lf 10134659219)) (lf 1017928978064244931) (lf 2056437) (lf 137997836353544)) (node (node (lf 846763051944411276) (lf 8560081975002093977638) (lf 846763051944411276) (lf 846763051944411276)) (lf 16040730831) (lf 3211535) (lf 138004682096672)) (node (node (lf 2617548809) (lf 8781695118660283990078) (lf 2617548809) (lf 2617548809)) (lf 52232909840411) (lf 3457387) (lf 6051162634893771505672))) (node (node (node (lf 10000375941) (lf 8560172032700990390284) (lf 10000375941) (lf 10000375941)) (lf 16711688377) (lf 1892455) (lf 125358956118106)) (node (node (lf 14295474325) (lf 122058139484192) (lf 14295474325) (lf 14295474325)) (lf 1026937276495052932) (lf 16712130791) (lf 1130493675819008012)) (node (node (lf 10671579287) (lf 8560081977201117233194) (lf 10671579287) (lf 10671579287)) (lf 696403) (lf 3195179) (lf 1130514568285077542)) (node (node (lf 102266259734699) (lf 130856380121176) (lf 102266259734699) (lf 102266259734699)) (lf 761947) (lf 3441021) (lf 6493992579054663139336))) (node (node (node (lf 85771571798148) (lf 972858889278324756) (lf 85771571798148) (lf 85771571798148)) (lf 12953559227) (lf 13282196222757368004680) (lf 116561118134336)) (node (node (lf 118759605059732) (lf 828753601907441700) (lf 118759605059732) (lf 118759605059732)) (lf 128107668906181) (lf 2105595) (lf 1130514567077117972)) (node (node (lf 2885984291) (lf 8781587024572645507120) (lf 2885984291) (lf 2885984291)) (lf 121510330785989) (lf 3408193) (lf 1130525564072607792)) (node (lf 103915460010125) (lf 794719) (lf 119857237147676) (lf 8781442887394336833544))) (node (node (node (lf 2214731785) (lf 104463671476246) (lf 2214731785) (lf 2214731785)) (lf 105015844126878) (lf 15906668716) (lf 125358553464916)) (node (node (lf 120409073885339) (lf 12349374500) (lf 120409073885339) (lf 120409073885339)) (lf 14631420107) (lf 17249018049) (lf 1130511268944838682)) (node (node (lf 6778363941) (lf 999917876880851032) (lf 6778363941) (lf 6778363941)) (lf 6510288969) (lf 3359067) (lf 16846143582)) (node (lf 4228243495) (lf 123710025212113) (lf 105564659515436) (lf 8191327221019652587528)))) (node (node (node (node (lf 106663500726404) (lf 1044912086343483404) (lf 106663500726404) (lf 106663500726404)) (lf 97318457409680) (lf 1603336999258325028) (lf 119859653066816)) (node (node (lf 10403111059) (lf 1044925280483049504) (lf 10403111059) (lf 10403111059)) (lf 6778691653) (lf 2023635) (lf 1130500272620437512)) (node (node (lf 8117414155484147122316) (lf 8560145025396877279270) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1071978771065200842) (lf 3195157) (lf 138001058660388)) (node (node (lf 7046750217) (lf 7969930296323065118788) (lf 7046750217) (lf 7046750217)) (lf 12765570287955624935450) (lf 3391859) (lf 8559919828922833928200))) (node (node (node (lf 13221666949) (lf 8191327223218675843084) (lf 13221666949) (lf 13221666949)) (lf 1414164371814629418) (lf 9076870068535266394278) (lf 126458870415456)) (node (node (lf 1237015) (lf 999903577189629984) (lf 1237015) (lf 1237015)) (lf 57729796874309) (lf 136905775456441) (lf 138001058463756)) (node (node (lf 14966579351) (lf 972878686393663536) (lf 14966579351) (lf 14966579351)) (lf 14295916739) (lf 3309873) (lf 1130500274902138922)) (node (node (lf 26941055131685) (lf 8781695125257353756746) (lf 26941055131685) (lf 26941055131685)) (lf 761941) (lf 3359103) (lf 8560027915313891016712))) (node (node (node (lf 1216014783430770704) (lf 8560081965106489327636) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12953559197) (lf 136904835899593) (lf 125357211287616)) (node (node (lf 50029725442067) (lf 8781397866791225835556) (lf 50029725442067) (lf 50029725442067)) (lf 119311039013001) (lf 2105581) (lf 1130507970141470742)) (node (node (lf 12013838499) (lf 12752191550) (lf 12013838499) (lf 12013838499)) (lf 9003002018649834406084) (lf 3457357) (lf 138002266783818)) (node (lf 8707655931444491223180) (lf 1008928926708908190) (lf 8043618171436002656284) (lf 104462731952136))) (node (node (node (lf 5436088337) (lf 130851950936086) (lf 5436088337) (lf 5436088337)) (lf 175926223028256) (lf 909391) (lf 123159932829786)) (node (node (lf 981886983818403986) (lf 7674701308757696561188) (lf 981886983818403986) (lf 981886983818403986)) (lf 5436432397) (lf 3219847) (lf 1130525562596212762)) (node (node (lf 125355869642914) (lf 107764890763326) (lf 125355869642914) (lf 125355869642914)) (lf 123709622493385) (lf 3490139) (lf 1130522267282505802)) (node (lf 11879702695) (lf 1153045214564942032) (lf 8043618180232095678508) (lf 7010429357724455305228)))) (node (node (node (node (lf 2483101701) (lf 8560036924712169029644) (lf 2483101701) (lf 2483101701)) (lf 483379) (lf 130307766132901) (lf 1572928)) (node (node (lf 7748434236364146507923) (lf 999890383049900064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 125908377215173) (lf 2056371) (lf 1130514566271811592)) (node (node (lf 2214846487) (lf 118758396592166) (lf 2214846487) (lf 2214846487)) (lf 123709085573321) (lf 3195163) (lf 1130517866685792292)) (node (node (lf 7046832137) (lf 127556905664586) (lf 7046832137) (lf 7046832137)) (lf 122610245066907) (lf 3408249) (lf 84671522357256))) (node (node (node (lf 13490004101) (lf 84672327663636) (lf 13490004101) (lf 13490004101)) (lf 105015911276715) (lf 1108016365720846502) (lf 2031736)) (node (node (lf 12416376981) (lf 15570108448) (lf 12416376981) (lf 12416376981)) (lf 57729259970569) (lf 9445854497302812360920) (lf 1130517865075179532)) (node (node (lf 53330676293661) (lf 8560172052492199690288) (lf 53330676293661) (lf 53330676293661)) (lf 1744981) (lf 3473717) (lf 1130517867088445482)) (node (node (lf 1351106279510458404) (lf 8560289168072744091736) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14832853205) (lf 3539327) (lf 7010510420318724866056))) (node (node (node (lf 1433759) (lf 114359142055956) (lf 1433759) (lf 1433759)) (lf 4362592315) (lf 7449894987) (lf 119860189937736)) (node (node (lf 10404224882845128286226) (lf 7010555471708161441828) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1044953874296242312) (lf 1941693) (lf 1130525562327777302)) (node (node (lf 15235080355) (lf 999906881764573252) (lf 15235080355) (lf 15235080355)) (lf 9003002018649834291348) (lf 3244369) (lf 1130525565012131902)) (node (lf 1433647) (lf 122610177917086) (lf 8412580074508629049372) (lf 7674728314962298044424))) (node (node (node (lf 14026940557) (lf 936833390257373210) (lf 14026940557) (lf 14026940557)) (lf 1153027620231151800) (lf 16040706222) (lf 126458870415456)) (node (node (lf 18143888236557) (lf 8560172045895129923620) (lf 18143888236557) (lf 18143888236557)) (lf 1695823) (lf 3383707) (lf 138000118136864)) (node (node (lf 125355869642884) (lf 127556100358206) (lf 125355869642884) (lf 125355869642884)) (lf 14564368585) (lf 3375461) (lf 1130525566220091472)) (node (lf 12819226795) (lf 827491) (lf 125355869110316) (lf 6051225687487578062860))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8559982881516640485388) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1450033) (lf 15504007363) (lf 119859250413626)) (node (node (lf 1204243) (lf 114359544709146) (lf 1204243) (lf 1204243)) (lf 14161584323) (lf 679987) (lf 1130480481410842632)) (node (node (lf 86322065875085) (lf 8781695104366632828964) (lf 86322065875085) (lf 86322065875085)) (lf 7449862223) (lf 3244301) (lf 138002265882656)) (node (node (lf 15436464295) (lf 8560262132181328658494) (lf 15436464295) (lf 15436464295)) (lf 16711885001) (lf 3539301) (lf 5460866824533992112136))) (node (node (node (lf 10000343173) (lf 12349177868) (lf 10000343173) (lf 10000343173)) (lf 20669939732) (lf 9003056068993060733092) (lf 126458065109076)) (node (node (lf 14295408787) (lf 1044931877552914464) (lf 14295408787) (lf 14295408787)) (lf 954873085387358340) (lf 2040053) (lf 1130485979237498892)) (node (node (lf 4228112407) (lf 8191327237512327004198) (lf 4228112407) (lf 4228112407)) (lf 123159329751184) (lf 3277089) (lf 138001058676774)) (node (node (lf 102816082665643) (lf 130855843250256) (lf 102816082665643) (lf 102816082665643)) (lf 1810525) (lf 3375485) (lf 9127067656))) (node (node (node (lf 9887652997286160605188) (lf 855765297221861396) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 9224227824150619963546) (lf 8121032805) (lf 8265123232001670463546)) (node (node (lf 14564139145) (lf 1071975465952673824) (lf 14564139145) (lf 14564139145)) (lf 119311039013061) (lf 2056411) (lf 1130496974890811412)) (node (node (lf 10625756967207516225552) (lf 7674755358550294872112) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 12544200348022960848916) (lf 3522875) (lf 16845766704)) (node (lf 97318390243469) (lf 1826911) (lf 94568469331996) (lf 7010555456314998652936))) (node (node (node (lf 1140957193) (lf 96767089967126) (lf 1140957193) (lf 1140957193)) (lf 105565935583390) (lf 199018987208746) (lf 8412697198885266473044)) (node (node (lf 120407194837147) (lf 8560081973902582349860) (lf 120407194837147) (lf 120407194837147)) (lf 6107553867) (lf 25636487230) (lf 1130500273828397082)) (node (node (lf 368677) (lf 14899675230) (lf 368677) (lf 368677)) (lf 6510288981) (lf 3539285) (lf 16845979722)) (node (lf 3154468903) (lf 53332287299617) (lf 123155772080156) (lf 127552476479496)))) (node (node (node (node (lf 1335443) (lf 9395503116) (lf 1335443) (lf 1335443)) (lf 106114751766673) (lf 1603338648727339076) (lf 1523770)) (node (node (lf 10403094675) (lf 747687700647411744) (lf 10403094675) (lf 10403094675)) (lf 1613893) (lf 2007219) (lf 1130493675550572552)) (node (node (lf 990878240020267148) (lf 12349390886) (lf 990878240020267148) (lf 990878240020267148)) (lf 14966972619) (lf 3244303) (lf 1130494776941264932)) (node (node (lf 7046750245) (lf 114362363281476) (lf 7046750245) (lf 7046750245)) (lf 50033349713947) (lf 3285391) (lf 6124949611188743929864))) (node (node (node (lf 11074117765) (lf 114358605185036) (lf 11074117765) (lf 11074117765)) (lf 16644571321) (lf 61029942616103) (lf 126458467762266)) (node (node (lf 14295408773) (lf 12751192096) (lf 14295408773) (lf 14295408773)) (lf 1026937276696404100) (lf 25233924200) (lf 1130494775330652172)) (node (node (lf 12819095707) (lf 7969849217236121141290) (lf 12819095707) (lf 12819095707)) (lf 6107603027) (lf 3457325) (lf 1130517866820010022)) (node (node (lf 102266125508770) (lf 127558247841886) (lf 102266125508770) (lf 102266125508770)) (lf 6241869853) (lf 3473789) (lf 828752500516749320))) (node (node (node (lf 94567664820356) (lf 1044916484389994516) (lf 94567664820356) (lf 94567664820356)) (lf 12685107373) (lf 136904835916005) (lf 8265123235300205346880)) (node (node (lf 118759605059720) (lf 91270471270436) (lf 118759605059720) (lf 118759605059720)) (lf 119310502109321) (lf 2056429) (lf 1130534358286712852)) (node (node (lf 2886000675) (lf 8191327243009885143088) (lf 2886000675) (lf 2886000675)) (lf 121510330785941) (lf 3440961) (lf 1130534360165761072)) (node (lf 130303739076749) (lf 778331) (lf 125354795368476) (lf 12349145096))) (node (node (node (lf 3288473609) (lf 7969849206241004863510) (lf 3288473609) (lf 3288473609)) (lf 1581121) (lf 1957999) (lf 9150611997831264501844)) (node (node (lf 837756402579759250) (lf 999900283352629284) (lf 837756402579759250) (lf 837756402579759250)) (lf 14631395522) (lf 17248821441) (lf 16845586458)) (node (node (lf 125905692565667) (lf 1071975470918910040) (lf 125905692565667) (lf 125905692565667)) (lf 8120967257) (lf 3391835) (lf 16846225512)) (node (lf 7449468967) (lf 9445746397716005191888) (lf 125355869110316) (lf 8560262102494514708488)))) (node (node (node (node (lf 1089541) (lf 90169349013516) (lf 1089541) (lf 1089541)) (lf 105564995960976) (lf 128108474425541) (lf 123158187999296)) (node (node (lf 12013723795) (lf 792724797103849504) (lf 12013723795) (lf 12013723795)) (lf 117111478853827) (lf 2023603) (lf 138001058430984)) (node (node (lf 990895282651824268) (lf 7674728331454972461094) (lf 990895282651824268) (lf 990895282651824268)) (lf 1712209) (lf 3162391) (lf 1130507971080994852)) (node (node (lf 3288637449) (lf 8781695121958818873412) (lf 3288637449) (lf 3288637449)) (lf 12765561280206010400794) (lf 3539315) (lf 5682263782215928414216))) (node (node (node (lf 13221798021) (lf 8781695091172493295628) (lf 13221798021) (lf 13221798021)) (lf 1414164371814629402) (lf 1071984270166999206) (lf 1835104)) (node (node (lf 152834129715218) (lf 1044939574134423584) (lf 152834129715218) (lf 152834129715218)) (lf 44535120437257) (lf 141303956185273) (lf 1130507969470382092)) (node (node (lf 14966841503) (lf 1044936280431722544) (lf 14966841503) (lf 14966841503)) (lf 14295916691) (lf 3375413) (lf 1130507971483648042)) (node (node (lf 26941055131661) (lf 8191327260602071187536) (lf 26941055131661) (lf 26941055131661)) (lf 6241820701) (lf 3383707) (lf 8781388844198808289288))) (node (node (node (lf 1302673) (lf 855785094202769428) (lf 1302673) (lf 1302673)) (lf 12684992669) (lf 136355080093924) (lf 126456722931776)) (node (node (lf 50031738724379) (lf 93469494558756) (lf 50031738724379) (lf 50031738724379)) (lf 128107132035209) (lf 2105565) (lf 16845553686)) (node (node (lf 15235063971) (lf 972881985465417790) (lf 15235063971) (lf 15235063971)) (lf 9003002018649834406036) (lf 3490125) (lf 16845881406)) (node (lf 8707709976289488486540) (lf 123160269373598) (lf 8412553052910864777244) (lf 7674701293364533772296))) (node (node (node (lf 5436219409) (lf 738675003700281370) (lf 5436219409) (lf 5436219409)) (lf 106115691389105) (lf 16040902862) (lf 9150593986731289870426)) (node (node (lf 981886983952621714) (lf 8560145024297365651492) (lf 981886983952621714) (lf 981886983952621714)) (lf 5033730061) (lf 3285391) (lf 1130534358689366042)) (node (node (lf 1026915284114751620) (lf 114361960628286) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 136904298930389) (lf 3408225) (lf 1130525565817438282)) (node (lf 12819243183) (lf 1153045214564909264) (lf 8412580083304722071596) (lf 81373255860236)))) (node (node (node (node (lf 4630585349) (lf 93467883945996) (lf 4630585349) (lf 4630585349)) (lf 12550824099) (lf 128108474179749) (lf 1638472)) (node (node (lf 1220629) (lf 1071947978161569824) (lf 1220629) (lf 1220629)) (lf 117111478853765) (lf 1859795) (lf 1130517864806744072)) (node (node (lf 4228128799) (lf 122056931524646) (lf 4228128799) (lf 4228128799)) (lf 123709085524113) (lf 3473693) (lf 1130525563267301412)) (node (node (lf 1400875) (lf 130855440597066) (lf 1400875) (lf 1400875)) (lf 9224371956933029675210) (lf 3424633) (lf 738665108095631368))) (node (node (node (lf 13490069641) (lf 7674539170375017906196) (lf 13490069641) (lf 13490069641)) (lf 105015911211163) (lf 1908841) (lf 8043645209526441345082)) (node (node (lf 12416376969) (lf 972891874627551264) (lf 12416376969) (lf 12416376969)) (lf 57730333810761) (lf 9445854497302812360888) (lf 1130525561656688652)) (node (node (lf 10625612834976808796176) (lf 114361021104176) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 51133264076821) (lf 3506485) (lf 1130525563669954602)) (node (lf 1351106279510409228) (lf 14832853149) (lf 94568469331996) (lf 91268592222216))) (node (node (node (lf 1695903) (lf 118757188632596) (lf 1695903) (lf 1695903)) (lf 4228341807) (lf 7449698347) (lf 125357748158536)) (node (node (lf 10404368998033204142098) (lf 96768029491236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1044953874766045320) (lf 1810621) (lf 1130534358420930582)) (node (node (lf 12013887651) (lf 1071964475802632260) (lf 12013887651) (lf 12013887651)) (lf 6376071191) (lf 3375445) (lf 1130534361105285182)) (node (lf 3288719403) (lf 1843297) (lf 105563585773596) (lf 8560172030501967134728))) (node (node (node (lf 11879456905) (lf 972862187813208090) (lf 11879456905) (lf 11879456905)) (lf 1153027620231151792) (lf 131407076245678) (lf 136354475212896)) (node (node (lf 51129505521691) (lf 7969930278730879074340) (lf 51129505521691) (lf 51129505521691)) (lf 5436465227) (lf 3178761) (lf 138000520839200)) (node (node (lf 1368103) (lf 7969903271426765963326) (lf 1368103) (lf 1368103)) (lf 16711885013) (lf 3391845) (lf 1130534362313244752)) (node (lf 16040452267) (lf 843875) (lf 9150611975841031946284) (lf 7010456379322219577356))))) (node (node (node (node (node (lf 1204357) (lf 738667307118886924) (lf 1204357) (lf 1204357)) (lf 4362477613) (lf 15504007331) (lf 123157785346106)) (node (node (lf 1543675923) (lf 118757591285786) (lf 1543675923) (lf 1543675923)) (lf 15235326147) (lf 203416228479026) (lf 1130485978969063432)) (node (node (lf 121506572230797) (lf 828759099599880230) (lf 121506572230797) (lf 121506572230797)) (lf 14027448523) (lf 3260685) (lf 138002668584992)) (node (node (lf 126455515504802) (lf 8781623061066245931070) (lf 126455515504802) (lf 126455515504802)) (lf 1794139) (lf 3228009) (lf 5682227753418909384712))) (node (node (node (lf 11074084997) (lf 999900281742016524) (lf 11074084997) (lf 11074084997)) (lf 169328146415636) (lf 9003074083391570215076) (lf 1736788)) (node (node (lf 117108525670547) (lf 1507360) (lf 117108525670547) (lf 117108525670547)) (lf 1026930679425286276) (lf 2007269) (lf 1130488178260787212)) (node (node (lf 6375596055) (lf 8781695105466144456742) (lf 6375596055) (lf 6375596055)) (lf 123159329702032) (lf 3227943) (lf 1130507971215212582)) (node (node (lf 102815948431523) (lf 122060286967896) (lf 102815948431523) (lf 102815948431523)) (lf 6510321755) (lf 3391869) (lf 1044909887320227848))) (node (node (node (lf 95118293049477) (lf 9932374036) (lf 95118293049477) (lf 95118293049477)) (lf 9224218816401005428890) (lf 7047258185) (lf 119859250413626)) (node (node (lf 101165137297544) (lf 1044957166320730144) (lf 101165137297544) (lf 101165137297544)) (lf 128107132035269) (lf 2056379) (lf 1130507970007253012)) (node (node (lf 10625756967207516209168) (lf 7969930285327948841008) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 119311307530437) (lf 3244351) (lf 1130514568956166192)) (node (lf 103915728511117) (lf 6510338139) (lf 102265050841116) (lf 96766150443016))) (node (node (node (lf 2214731789) (lf 7674638250666331865110) (lf 2214731789) (lf 2214731789)) (lf 864796144299262110) (lf 199018181902378) (lf 119860995244116)) (node (node (lf 102814874558611) (lf 8781442902787499622436) (lf 102814874558611) (lf 102814874558611)) (lf 119860593516738) (lf 25636356158) (lf 138001058578458)) (node (node (lf 6778363941) (lf 15570763880) (lf 6778363941) (lf 6778363941)) (lf 5973385289) (lf 3359063) (lf 16846028880)) (node (lf 4228243499) (lf 12986944728738600517712) (lf 136349911810076) (lf 7969930263337716285448)))) (node (node (node (node (lf 1597587) (lf 936825693675978764) (lf 1597587) (lf 1597587)) (lf 864788446912544912) (lf 1603338648727339044) (lf 136351925076026)) (node (node (lf 12013707411) (lf 792723697592205344) (lf 12013707411) (lf 12013707411)) (lf 5704851525) (lf 2056439) (lf 1130494775062216712)) (node (node (lf 990895282651873428) (lf 1044936279760633894) (lf 990895282651873428) (lf 990895282651873428)) (lf 16040714443) (lf 3260687) (lf 1130496975964553252)) (node (node (lf 3288653833) (lf 118760409858116) (lf 3288653833) (lf 3288653833)) (lf 12765570287955625001034) (lf 3482023) (lf 6493884492663606050824))) (node (node (node (lf 13221601413) (lf 118756651761676) (lf 13221601413) (lf 13221601413)) (lf 34638576115739) (lf 131407277777063) (lf 1785946)) (node (node (lf 117108525670533) (lf 936853181466918944) (lf 117108525670533) (lf 117108525670533)) (lf 1646665) (lf 25233924184) (lf 1130496974353940492)) (node (node (lf 14966579355) (lf 118758665027626) (lf 14966579355) (lf 14966579355)) (lf 745555) (lf 3522861) (lf 1130525563401519142)) (node (node (lf 102266259726498) (lf 130856782774366) (lf 102266259726498) (lf 102266259726498)) (lf 6510321749) (lf 3506557) (lf 7010501413119470108680))) (node (node (node (lf 94568470126724) (lf 8560027921910960783380) (lf 94568470126724) (lf 94568470126724)) (lf 12685107357) (lf 128108608659657) (lf 119859653066816)) (node (node (lf 118759605043336) (lf 7674593222366639472676) (lf 118759605043336) (lf 118759605043336)) (lf 128106595131529) (lf 2056413) (lf 1130496975025029142)) (node (node (lf 11208532131) (lf 8781695110963702595632) (lf 11208532131) (lf 11208532131)) (lf 117112149942421) (lf 3522881) (lf 138001461477438)) (node (lf 6936768500368374268044) (lf 123710025195727) (lf 126454307012636) (lf 1044936277747367944))) (node (node (node (lf 5435957257) (lf 8191210135125922136086) (lf 5435957257) (lf 5435957257)) (lf 35738356162593) (lf 909415) (lf 126458065109076)) (node (node (lf 981871590655615122) (lf 1044936279626416164) (lf 981871590655615122) (lf 981871590655615122)) (lf 119860593516738) (lf 3187075) (lf 1130514567479771162)) (node (node (lf 125905692565637) (lf 1071978769453793374) (lf 125905692565637) (lf 125905692565637)) (lf 53332287332425) (lf 3440987) (lf 16846274670)) (node (lf 7449600047) (lf 1013431976714764496) (lf 1409068) (lf 8781695088973470040072)))) (node (node (node (node (lf 872488965) (lf 8560027917512914272268) (lf 872488965) (lf 872488965)) (lf 105564995944592) (lf 125909316706469) (lf 125357211287616)) (node (node (lf 14161207443) (lf 936839987327189024) (lf 14161207443) (lf 14161207443)) (lf 125907571876035) (lf 2056419) (lf 1130507969201946632)) (node (node (lf 1302559) (lf 111061815083046) (lf 1302559) (lf 1302559)) (lf 6510223433) (lf 3227927) (lf 16845668388)) (node (node (lf 7046832165) (lf 118760812511306) (lf 7046832165) (lf 7046832165)) (lf 122610379350171) (lf 3252619) (lf 666607513789169672))) (node (node (node (lf 1122313) (lf 6051225691885624573972) (lf 1122313) (lf 1122313)) (lf 105016045559979) (lf 1108013067185963174) (lf 1867876)) (node (node (lf 10604437650) (lf 1044942872669356064) (lf 10604437650) (lf 10604437650)) (lf 57730333745221) (lf 141303956054201) (lf 16845471756)) (node (node (lf 999903581552459926) (lf 8560145030894435418160) (lf 999903581552459926) (lf 999903581552459926)) (lf 14698569875) (lf 3391797) (lf 16845717546)) (node (node (lf 24741897609229) (lf 8560262142076933308496) (lf 24741897609229) (lf 24741897609229)) (lf 761885) (lf 3408255) (lf 6494001586253917896712))) (node (node (node (lf 1433745) (lf 999900282278887444) (lf 1433745) (lf 1433745)) (lf 864795044787617948) (lf 128108541542600) (lf 136352327729216)) (node (node (lf 50031738740763) (lf 8560054952304818077732) (lf 50031738740763) (lf 50031738740763)) (lf 1044953874766045380) (lf 2105533) (lf 1130514567211335702)) (node (node (lf 11476983971) (lf 999903583229689918) (lf 11476983971) (lf 11476983971)) (lf 9002984002601856041108) (lf 3539277) (lf 1130514569895690302)) (node (lf 8707709974640019669132) (lf 1008928926708908190) (lf 102265050841116) (lf 8560145008904202862600))) (node (node (node (lf 9731940489) (lf 855768595756744730) (lf 9731940489) (lf 9731940489)) (lf 869299194305118384) (lf 16040902830) (lf 126458467762266)) (node (node (lf 1286173) (lf 107763145932836) (lf 1286173) (lf 1286173)) (lf 1495245659191197764) (lf 3318163) (lf 137999715434528)) (node (node (lf 125355399856260) (lf 118760007204926) (lf 125355399856260) (lf 125355399856260)) (lf 15101272277) (lf 3490145) (lf 1130531063375659082)) (node (lf 16040468655) (lf 1153045214430691536) (lf 8412724198492798189612) (lf 7969660049559096819724)))) (node (node (node (node (lf 2483134469) (lf 8560054939110678544396) (lf 2483134469) (lf 2483134469)) (lf 12550824083) (lf 130307497435301) (lf 119860995244116)) (node (node (lf 5704491029) (lf 882802288551657504) (lf 5704491029) (lf 5704491029)) (lf 125907571875973) (lf 1859763) (lf 1130525561388253192)) (node (node (lf 6375612447) (lf 127554489745446) (lf 6375612447) (lf 6375612447)) (lf 123159329751240) (lf 3178785) (lf 1130534359360454692)) (node (node (lf 3959791659) (lf 118761215164496) (lf 3959791659) (lf 3959791659)) (lf 9224371956933029675162) (lf 3449251) (lf 747672307484590088))) (node (node (node (lf 109960827576452) (lf 7969687075554907602964) (lf 109960827576452) (lf 109960827576452)) (lf 102816351084699) (lf 7047274597) (lf 105565599039546)) (node (node (lf 12416360585) (lf 1044949469739221024) (lf 12416360585) (lf 12416360585)) (lf 48933703852041) (lf 9445854497302812229816) (lf 1130488178797658132)) (node (node (lf 10625756950164884652048) (lf 118759067680816) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 48933972254741) (lf 3522869) (lf 1130531061228175402)) (node (lf 97318390292645) (lf 15101305045) (lf 7822194192156302082076) (lf 8560036922513145774088))) (node (node (node (lf 1695919) (lf 792716001010778134) (lf 1695919) (lf 1695919)) (lf 11732417495893935505438) (lf 6644391979) (lf 9150611991234194735176)) (node (node (lf 10404369013426501156891) (lf 7674638258362913259556) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8560262142083443753096) (lf 9445858999802391134396) (lf 137999044313114)) (node (node (lf 15235113123) (lf 13557497930) (lf 15235113123) (lf 15235113123)) (lf 188022797303890) (lf 3391829) (lf 16845930564)) (node (lf 3288719399) (lf 53332690018385) (lf 116558702215196) (lf 114358336749576))) (node (node (node (lf 14026940553) (lf 1044919782924877850) (lf 14026940553) (lf 14026940553)) (lf 1153027620231119024) (lf 131407076245678) (lf 126459138850916)) (node (node (lf 15944730714125) (lf 8560226089090658467876) (lf 15944730714125) (lf 15944730714125)) (lf 7449747535) (lf 3227913) (lf 16845832224)) (node (node (lf 1324114368627269666) (lf 7969930293024530235454) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 136904298930377) (lf 3424613) (lf 1130525566756962392)) (node (lf 12819226791) (lf 15504023779) (lf 126455380754476) (lf 84671790792716))))) (node (node (node (node (node (lf 1335429) (lf 855760899175350284) (lf 1335429) (lf 1335429)) (lf 11215908654132681342992) (lf 1035953273856082082) (lf 125356808634426)) (node (node (lf 1812127763) (lf 127553684439066) (lf 1812127763) (lf 1812127763)) (lf 14161633475) (lf 2023669) (lf 1130488177992351752)) (node (node (lf 121506572181645) (lf 96768163708966) (lf 121506572181645) (lf 121506572181645)) (lf 14966989007) (lf 3162383) (lf 138003608223776)) (node (node (lf 3288653861) (lf 8560289153779092930622) (lf 3288653861) (lf 3288653861)) (lf 51133398212635) (lf 3359083) (lf 630578716770140168))) (node (node (node (lf 13221568645) (lf 107761535320076) (lf 13221568645) (lf 13221568645)) (lf 20669825044) (lf 9003074085041038983332) (lf 123159932829786)) (node (node (lf 10537312389) (lf 118759604551712) (lf 10537312389) (lf 10537312389)) (lf 8412670170696942895236) (lf 2007253) (lf 137998104789004)) (node (node (lf 6375858207) (lf 96768432144426) (lf 6375858207) (lf 6375858207)) (lf 1728595) (lf 3260711) (lf 16845684774)) (node (node (lf 95669055742114) (lf 127557845188696) (lf 95669055742114) (lf 95669055742114)) (lf 6241869909) (lf 3416479) (lf 6125057697579801018376))) (node (node (node (lf 774704907479523460) (lf 936830091722489876) (lf 774704907479523460) (lf 774704907479523460)) (lf 9224227823600260169882) (lf 8121032777) (lf 123157785346106)) (node (node (lf 118757323341960) (lf 6494001601647080685604) (lf 118757323341960) (lf 118757323341960)) (lf 114912455598217) (lf 3113052) (lf 16845537300)) (node (node (lf 1335331) (lf 8191291214212866113584) (lf 1335331) (lf 1335331)) (lf 119311307530389) (lf 3277119) (lf 1130517867491098672)) (node (lf 130304007577741) (lf 6510338139) (lf 105563585773596) (lf 8560081958509419560968))) (node (node (node (lf 5435957261) (lf 1071957876451164182) (lf 5435957261) (lf 5435957261)) (lf 105565935485086) (lf 15906676909) (lf 123159530176596)) (node (node (lf 120407060603027) (lf 855785095276511268) (lf 120407060603027) (lf 120407060603027)) (lf 13826089154) (lf 17249018081) (lf 1130507970409906202)) (node (node (lf 827429) (lf 15973417070) (lf 827429) (lf 827429)) (lf 8120901717) (lf 3490135) (lf 16846094424)) (node (lf 7449468971) (lf 12986944728738600517664) (lf 102266124582956) (lf 8560226073697495678984)))) (node (node (node (node (lf 1597603) (lf 972854491231813644) (lf 1597603) (lf 1597603)) (lf 105564995961004) (lf 13134550210374361710628) (lf 116561118134336)) (node (node (lf 14161191059) (lf 882795691481792544) (lf 14161191059) (lf 14161191059)) (lf 6778593349) (lf 2023651) (lf 1130496974085505032)) (node (node (lf 990895282651873420) (lf 7674701309857208188966) (lf 990895282651873420) (lf 990895282651873420)) (lf 16040845519) (lf 3293455) (lf 1130500274499485732)) (node (node (lf 7046832167) (lf 127556503011396) (lf 7046832167) (lf 7046832167)) (lf 12765570287955625000986) (lf 3359091) (lf 76974940848136))) (node (node (node (lf 11074183301) (lf 127552744914956) (lf 11074183301) (lf 11074183301)) (lf 34638576050203) (lf 1108016365787996386) (lf 136354072559706)) (node (node (lf 954848892909928580) (lf 972881979022753824) (lf 954848892909928580) (lf 954848892909928580)) (lf 48933703852101) (lf 136905775456473) (lf 1130500272888872972)) (node (node (lf 12819095703) (lf 12349472816) (lf 12819095703) (lf 12819095703)) (lf 14698586323) (lf 3260721) (lf 1130534359494672422)) (node (node (lf 1417261) (lf 130857453863016) (lf 1417261) (lf 1417261)) (lf 794717) (lf 3539325) (lf 90169080578056))) (node (node (node (lf 253969) (lf 8560036929110215540756) (lf 253969) (lf 253969)) (lf 12953559213) (lf 136904835915977) (lf 123158187999296)) (node (node (lf 1269787) (lf 8560036937906308562980) (lf 1269787) (lf 1269787)) (lf 128107668971721) (lf 2056381) (lf 1130500273559961622)) (node (node (lf 11476967587) (lf 882809992917844030) (lf 11476967587) (lf 11476967587)) (lf 121510330671253) (lf 3547567) (lf 2056376)) (node (lf 8707709976289488486564) (lf 123160269373646) (lf 1277980) (lf 1071957875511640072))) (node (node (node (lf 3288604689) (lf 127553416003606) (lf 3288604689) (lf 3288604689)) (lf 175926223028272) (lf 7449927759) (lf 136353669906516)) (node (node (lf 981886983952629915) (lf 1071957877390688292) (lf 981886983952629915) (lf 981886983952629915)) (lf 5436432453) (lf 3195139) (lf 1130517866014703642)) (node (node (lf 94569074278532) (lf 1071984267011932264) (lf 94569074278532) (lf 94569074278532)) (lf 66526963769429) (lf 3473755) (lf 1130517869235929162)) (node (lf 11879702699) (lf 1153045214564942040) (lf 7084387488397454164012) (lf 6051198665889813790732)))) (node (node (node (node (lf 1409359877) (lf 6494001588452941152268) (lf 1409359877) (lf 1409359877)) (lf 1466419) (lf 130307766132933) (lf 126456722931776)) (node (node (lf 14161240211) (lf 972868784883023904) (lf 14161240211) (lf 14161240211)) (lf 125908377182403) (lf 2056403) (lf 16845438984)) (node (node (lf 2214846491) (lf 114360350015526) (lf 2214846491) (lf 2214846491)) (lf 12396644407632502259728) (lf 3277079) (lf 1130514568150859812)) (node (node (lf 7046733833) (lf 122059347443786) (lf 7046733833) (lf 7046733833)) (lf 122610245066955) (lf 3375481) (lf 693629111553441800))) (node (node (node (lf 1188989885118226436) (lf 7010456383720266088468) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 105016045559963) (lf 1108016365787996326) (lf 1884262)) (node (node (lf 10134659209) (lf 14496235552) (lf 10134659209) (lf 10134659209)) (lf 48933166948361) (lf 136904835801273) (lf 1130514566540247052)) (node (node (lf 35736342749213) (lf 107763951239216) (lf 35736342749213) (lf 35736342749213)) (lf 981901281160872082) (lf 3424565) (lf 1130514568553513002)) (node (node (lf 26941055082509) (lf 8560289163674697580624) (lf 26941055082509) (lf 26941055082509)) (lf 15101305051) (lf 3441023) (lf 828753600028393480))) (node (node (node (lf 1695889) (lf 1071957876316946452) (lf 1695889) (lf 1695889)) (lf 1564735) (lf 136355080077512) (lf 9150539933640156676168)) (node (node (lf 50031738707987) (lf 828759099465662500) (lf 50031738707987) (lf 50031738707987)) (lf 972891882211803272) (lf 1941725) (lf 1130517865746268182)) (node (node (lf 12013854883) (lf 13154844740) (lf 12013854883) (lf 12013854883)) (lf 9003002017000365523092) (lf 3178833) (lf 1130517868430622782)) (node (lf 8707709976289488437388) (lf 123160269275294) (lf 8043645193033766928412) (lf 107761266884616))) (node (node (node (lf 11879456909) (lf 10335027226) (lf 11879456909) (lf 11879456909)) (lf 9445602264933595545776) (lf 131407076245678) (lf 125359358771296)) (node (node (lf 18143888236565) (lf 7674728330355460833316) (lf 18143888236565) (lf 18143888236565)) (lf 1495245659191148556) (lf 3449251) (lf 137999849668640)) (node (node (lf 1026915284114751620) (lf 122058542137406) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 136903762026697) (lf 3514795) (lf 1130534361910591562)) (node (lf 11745452199) (lf 6913040483) (lf 123156845821996) (lf 8559955859918876213260)))) (node (node (node (node (lf 2483200005) (lf 96766418878476) (lf 2483200005) (lf 2483200005)) (lf 102266595197074) (lf 9003074085041039229124) (lf 123159530176596)) (node (node (lf 10182981046450943836164) (lf 11811553312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 125908377182341) (lf 1728691) (lf 1130534357481406472)) (node (node (lf 4228112411) (lf 7969930279830390702118) (lf 4228112411) (lf 4228112411)) (lf 1008921229322158224) (lf 3211553) (lf 1130496976098770982)) (node (node (lf 3959808043) (lf 122059750096976) (lf 3959808043) (lf 3959808043)) (lf 9224371956933029609626) (lf 3187075) (lf 792708304429383688))) (node (node (node (lf 1155085) (lf 8559982885914686996500) (lf 1155085) (lf 1155085)) (lf 9224227824150620029098) (lf 8121032807) (lf 116560715481146)) (node (node (lf 14563844233) (lf 999917870841004064) (lf 14563844233) (lf 14563844233)) (lf 57729796874249) (lf 9187586568371679461560) (lf 137998641659924)) (node (node (lf 10625756967207516225564) (lf 122057602613296) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12544200349672429731908) (lf 3359035) (lf 1130534359763107882)) (node (lf 97318390292621) (lf 15101304989) (lf 8043555121041219354652) (lf 8781397851398063046664))) (node (node (node (lf 113261375897744) (lf 1044917583901622294) (lf 113261375897744) (lf 113261375897744)) (lf 864796144299262110) (lf 199018987405386) (lf 126457259802696)) (node (node (lf 10404369013426501148690) (lf 7969786163542802956324) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 6107521091) (lf 7449862207) (lf 1130494776270176282)) (node (node (lf 8338730055520019054755) (lf 13960151120) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1540282755513466902) (lf 3424597) (lf 1130514570298343492)) (node (lf 4228259887) (lf 53332690018337) (lf 119857237147676) (lf 118756383326216))) (node (node (node (lf 14027202705) (lf 999900282681540634) (lf 14027202705) (lf 14027202705)) (lf 1153027620096901296) (lf 811091) (lf 136354743648356)) (node (node (lf 18143888187405) (lf 8191327236412815376420) (lf 18143888187405) (lf 18143888187405)) (lf 6375989323) (lf 3178765) (lf 138001460477984)) (node (node (lf 11678310562) (lf 8191291221909447508030) (lf 11678310562) (lf 11678310562)) (lf 15101272265) (lf 3457381) (lf 1130534363252768862)) (node (lf 16040452263) (lf 15369789635) (lf 136350985551916) (lf 7674539165976971395084))))))
set_option maxRecDepth 524288 in
private def p17071 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x130c26282590c052a962918517022a130c26280b301060f1407880f502792a2602c805304260624553812d00b601641358aa515122aac38d847909be1c72555c12d03561cec0d5805b00b211e4554c4df0e7d1bd637c81ab0de92a9e029805900d2018c37a8a7f0d4d2a26096811500b60164237858b0a2e148c5448aa1822a130c2628aa0954b04ac08a805b00b2130c26286ff0e2601a40d5873308de162c28b8523154302cc09d808315412a8e50a86d2954303d4078452785fe0142237c1e302961434293805102fa10a4237847d0ed9289e08c8a1f099e130c26280f30116133408980770106078c0a580b30a2e162c286852700a205f417c846f00be07d43b6470f898a1c3c5138730953f2a7c37941ab829e06aa54fc22f0e7d2a760a781d2953713140df81a8953307d423c49d580a20c5c4ea8506835713140de81aa952f125424684348a0708bc06c44fd80c6010c01b84fd0a052a5604380b295270e941968a91878a0e3a543c059150d2a3e0f981ce841b133c26684c3098a07c4106805300ee03bc546c2630116044a545c25904dd2a0e2628a8295131c1c26f84790e11194e0348119027602cc290c6530a412a1e0298212950b02ec343404780ee070c0234a8382aa07dc0d64a8187b60f3a53fc1c3042129f60f8817e94f712ac53cc4c70b32169c2d24a77800a008453ac11301e10506509814094e7133c26480bd04f129c60fa8a5e94df08a413c4a6d83e228222cec4c3098a03cc07784cf099a002c002808b02de070c089456b8b4e15aa2cdc59d0b351b463738a150da115762d3855c94d708641114a6987921392533c2190441298e2628a6294cb04ac1344a63835606a4005805904c5298604580f2942b04a450a410389861314045810301e1297e18484788b6316cc2d884e494bb1b8422d86ec87a70f4c3434a59861e11e20eec1db03ba1c7a385c1930e152846100847882f7080c0bd8a5914991afe0a6816e8d7b014c50846a18d7e1af435080f70d491af607f80f90d791afe35f86dd01fa1a9a52dc4c5045209820bdc17b14b308042628269040217f602d847882f71db40bd8495091a11b421c85fc94af1c0c08c86d48a6708642994a51822a1be408b81190dc2285436646a994a21aa43564a5582660f62529c0b30d991a2e0c3818d0d1529460db81b30e19293e29084fd8b2a13f2526c4ed0e4d14ce11085330465292e215876a9493016c13449cd80de01ac34446a983621aa2280c5a10a01163e24284c7139a163a27cc4f909c9011e0158046948b2914523c021008d291626784cd016e0432088c4cf099a0084011811094870c1451f4a4186021d8a51fc4c305d128f626183d8941f002c0d644ed8eda283c2764a3b804a277251ac07305fa13d22dfc30500bd13b65158a1703fa133c26684c5098609a40bf805b022a04cc095800f029a043c1768a3509da1bec37186af0e1e1cc43a4874501f20e240da85be89db28ec22d81e10e061adc376877300de03e418184ec9477133c266810f09861ab438686e10df21cdc39d81b701f20e242df4a35825e285c51a86cc941f07f45048a0e947313cc02846538b2a1452298c46d0ca5143e28a85950a1513ce279850c89eb0144287820709ea14c2507ca0f146f07f40bf4a35801e130c02d812f05da116c36a4a0f800e133c26581fd146a073c507804a946b13140aa81ac94671314139826089e713cc28b80b2946307cc50e4a2f83fa09a2516c44d02e928ae26784cb098a074c0eb81f9144d28a60eb8a27829e06b2512c30b07b1288e28e813c944304ec509c0511426147250fc4c5098603ba278c26903e609fa276c08700a2141c28484ed09e2147428c813d078a036a50ec4c504d1286e09582628a23147c2d08510942f131450b4a1980e21dea50ac4c50986285250bc1f9035105c60b8800702f1285604880f29427167c2834a118052011a507c4c5141b014c02a8268941707f4504c14d02fd281e2658495091200940138424940b0024007816e9407009c4e845a389c613e62d884f90a7f168c2634263898a130c079426184c6016413045338a6614fa500c15702b212824ffc4a306ee113c25c45358b4e14d229bc05d07ad13de29b827109ee152a4fec5b10a6716cc29949fb8446278e26389e30a6d157e2ce855e8ad316cc2b445658b6615924fcc4c50482090c10d81a6880f167429b432580160034203431d863a015c19249f7894a107c26b8350867f0ca419f49f5800a003415149f382a2053c4f549f1848227ac0a789ef83f2069a4f6c9ed0fbd130627384c093db279c3ee4245898a092c12249eb898a09124f4c24f09b9279e15d87e293cb04c405a457d898e15f44f1c59d0b51054e0a8815309410cde047833693c313a426049df895212fa4eec2d30079276e25184c093b301ec01e49d7859a00f24eac59f0aad274e0fa847a87a71a641c4869c85cb0a0417243cf87a6016c1e749d180fa0b1c01e42e5860a0b922a4c4c704de16942d38548939f0ea4170838d098e15a44e6c5b30b45118e1708462939712ac20685990af7169c2bd41b983722726263852b0b1a16aa1c9c3a905c20e4a18dc3190636017a4e3c5b30b61271604b80ec9387126c2488435085e27060ff817e937f0dac1b38666937b0cc41998010830b05540fb818493770e941e2832d0719) (ReplayFast.packedGroup 6 0x1bc60f4871e84cb287c079808b04ca017a36cc06900da1c12358c0f3001629f2132c0770225049e0018047098613143758735141e03ca031c123024e1b6450a86f08007000c035874300c6000c034826480c71d4c358800300d601a437d800300c601a43ad454580d601a437d44ed84da18ea12ecaa704b9037e136825c8007037c37e800309da000c10087108007000c2a28753045e19122a2c54515061ccc06f80030eb3133c2648aa704f60972387c11f022e1bfa2a2c0df0a891bf606f87428d6308bc001864589861314322425b89be1da20f3c1e70ed9076e18783090ef1067e1e1819f03b5037e06f81f1008e1314134825a8a4314840a14611898613141e4864284b71d4c06f8a830006130c2628735045e1912090c11f02421d620cfc313099a13241f083f109861314321819f04b61cca132c04703e6131413282730df9037e06f82ef808e28c206fc75305de037c52084ee85df0bbc38780df03cf0c243b240df8ea6037c17c82fd15321db206fc1e7008e130c06f83d8861b07bc02f40df83ce0c3c0f58727023e014428485a10a520c2c06f876283cf1d4c0f382ef95321c3a0f3c7530e1e047c17c830d0ec61c9c0f480510a12168429480df83d2015c17782f10eba1ad416f802d0e6a1ac402540db816a047c02e84c50016020c04481ad01be036c11786108007079c261804700060f62512c07714491d3e26182ec8007000c0f3830f0ea61d3c3a184ed89da0634393474f808e0174262874f0007000c034870094830c1c3b24a2583e2017a3adc6f905be1a9a001c4c303ce011c51280030eb628fe22d8762947b07c423c4a33861e1db238ac30f0dcb07fc23c46c3861e2a62001c1e70006130c0238a248007079c36186e50a0a000a277c0471479000e3ad81ed023e1cd40018544835701741ec400380a213140f781ab05be06a40d681af028e1d8c28485a109de141c2cf84ff0e2a1ad400c80028ed70c1c1ec475b83ce1b0c3b6472383be07a439046c38986011c237c30f07b1079e0f3876885bf07bc54d40d188b2163a001c04305be034400141e788de079c361872309da1d4a391c46f03ce1b0c0f8876a83cf079c391875b0a89287618282e88a8b1514393475b8eb61dae02384c50e9f1d4c13282730e9d1d6e23786c28e830c1403f805e8e47130c02e82e88e27015c1094711808e2872237c46f0ed11bd6214847488df11bc02e838909860ba40ff81f50d8f1d1435ec18d0e51140e0d985ee88df06740f3c3890ec50676186847881631cec39c838914861cda023c04700d201b43828a430e0602c454186f9156604d622d8708808f11bc375813503ce2acc02d8047147e1b92023c6f5016204d40998503033a045402885090b4214a43a9822f008d194e36c83890da9079e098813301622a0c08a87011502079a281c76b0a09079e36987350ea6021c28141498ca6079a023c0f50e0203dc07c86c70d6a011c35e81490e291bd6058850595061cd209ac6f5033a11bc28281348e1f1b0c3b446f5825e2acc3b487530d87137c3b641e78e66079c3ad46118df203dc361414982921842379ca5d0de51ace116858e8ca7079455141db87c227520cec7430e02132426780b100b6016423c84ed04f62a0c23784c3098a076c102864d0c7a067439f86e10e66137c06b80d30e7604c432986cc83b702c4541805b00b211e427681db0992133c13d846f022a1acc26284f50c7a11c454f875a8d6709b405881930d651b96520876c8dbf141c02845ef84da08bc2f746b395121c4a0edc1db03be1cca058c05b00b211e4058812f0d6607ae36f81eb03da1c9236fc72f03d21d6a359c76d0dbe1da4058812f0d661c443918059031a062438746b388de1bac38886b30dee062437a46b386061b9408a80510e22141c2cf84ff016204bc26f8059098a1ccc0d48a9b035e1d04359472389be1c92388c0b1025e016c26182e909be116c3aa46e580b201a4035806300da1c2437d86a70e0a2a6c52186f908b61c0a058c0b10da51b7e05881310da502c605887008d8306bc0d445918b4e164424246b1829608bc308c1af03410976261861081632abc058825d0d6228cc39146b181622abc12e805b00b211e45264545831a1d0a282ca330e9d0976237818d04ba1b8c3728273155909760c680870ca603d407c8aad03121d0c13986b1008e1c42058c75301622abc23786eb022a07a42618087152a194c28a85950a8a0974069862c816302c42378135155e045402c86df0e4a021c54a85050ca6145435580f501ee165436085450d7a2ac438f81e5156b08bc12e4ab380b6016423c4ab19536070438587208a0b11bc36f8aaf00d2045402c84c501f204ec5588523045e162c38f8505035206bc00a80429563021c06c8a81898614642d0851f150204f2557c26b155a1c9a3a0c0150e812ab60c68a870e852a96214847c8e8303e402141db83ca076c3a0476b83ca1d4a237c76b08dd005e00a80170d56040c360446f88de1c9a551c1ed0e7d1dae3b5805b00b2130c0bf800f05da1d8a3b5ca830ed62a8622d873495130164504476b80b205fc0a6876d15121c540cb876a9513016c02c842d08f911be5518035151211bc03489cd0df511be544812b025a045402d8059031a06243a087490df61c3c237858b0a2e148c5528aa715412aae181876c954f)) (q (ReplayFast.packedGroup 6 0x12343a1843903f608bc262845b0e1209b431e41fb8e7e1be413685308343000c34f80df88b61a3a031c063098a07ec0d6814f008e037c3948745030e1c5a06fc04700c607ec2fe84cb099e07ec26281a9035a053c0eb800303420c3c02f807501be1a420d0c4c9099e09ec26684c30162037c03a805f06120fc40d0872b0dee13fc39641a18992133c13d825d0712061c38d40df80061a2c34640b18006133426184c9098a1a4437d874900ea0e2402f830907e21d1c1f0864b04b2190a031cab3008e018c39b822f0e8a133c26184c904f61c0c136846f0986131431d83cb0ee5018e031830909860f6426484cf008e09ec391811f0162037c3ac83890e0e09b403782e300a214342c585471569037e3a480dd87120972058c4c9099e09ec18987310df202c406f40d9899e133426584c503a6043c06c822f01ba06841c487070a061aea0d0c4c3098a18ec2f8826d03661a9a06ec4c3098a1bec357874901f20e242e840d989861cc435686f90e7603e413683890bad021e00184c3098a1a3c348868907a608bc276406380c61c7c11780470e42133c26184c9098a09ec37b826d0c760e24237872c80c7011c0318723099e130c264827b045a11bc03a811f0a0e08bc0a585170a12168428c8529034206bc523850f01ea037406c80870ca5145e28b87470e0a1de403785268a2f0bec028807300e21bea287c0751489141e26484cd07e2130c39886f90e761ce427fc26d07120f84325422d8992133c023827b099a130c087846f099e132c0e984cd0986132426283f109fe08bc11683890ba2190c31d85f1008204e435344ff8d5a0bc439c406380061a3c11784c308de076a023c4c5008e016403186ed15661bcc16f81ad0d4a001c001868705e60bc437489d10ddd13ce001869f09df137c34e431184f2084a132c38909be099217cc0c305df0fd41e7425b86fe0fd2116c6bb05e21de20edc4c9099a0fc400184c3098a0f4c34e869b0d120f8432140638ea61d8c031804700b62a6424684950872014c26784cd0eda2a8416f810f0e4e076c0f2825b1495076e26184c50c1218ac06985cc80c71d8c023805b153208b416f8aa10986131454f81da808f1bac3a9804703de018c090876305be08b63b282f10d69018e3b1804703de018c0f2807b091a125421c805f0622096c246849508721c9c261822d0c56292c3b6422d898a0e241c583870efe292c30484590d65048603f830700bd018e3758a71008e07bc26281ad05be018c09087630d862a6402b82df14e213140f781ad000e08b43b48389007a130c1ad83c90ece0dfc313422d8dae0bc435140638006018c34c4121801602d2031c0030d360bc43414047808e018c38786f280c7048437386c300c504863618120808f1d8c39a804705dd076e170860281a308b41c5838701a1011e37580470e6a036c3a986c3153208bc322876305f20e24329870703b6021c0388a38808f1cd402384ee84cb1dfc26684c904c913be3b182ef88b61db2132c3f10ef6130c262822f09be190c1f0870884b70b4c22a8a07007907960018696808f29c406d81e50dde1b7403880471531079654c8a710e6a036c187804703c6079c0f2870700e2076a0f3c76f00e21c0a0f2c22f099213341f883890c21078e3ab80710dfd049e001868900e21a6a06dc0db03ca078c39240db8de21cca023c30f05f2014402380db00ae07d410940db94e21324266830f07e2000c2678279150a000c06d80bb0d39036e00180db01761a5206dc003045e02ec1e98610808f14242d085190e661cdc370873b0712036a001c1270006011c2628a2f03ce000c13281f904021b643b6825b08b61af2132c4c5008e09a400141e785de000a00bc1f304d1000e00180470986131400b86e701e600340f382eb0ea9079e00180170dce130c262804701e6002c132872515061ccc22d89c10ed9005e00b81278986000c02384c50dd603cc00682ea802f1d8c0f3801715062a843b640178e22285400b81230da5005e09386c703ce07ac0938711142a151426184c5008e03cc00580830a1e13bc00b83010ed9005e53181af0986131402380f30106287c07a8545142a0144283850b0b3e165427f851509e6063400b80430d56070438544f381661b3a277c51709de13ca36dc6fd0db51b663a2873108b61d2a287c4c500ba06b428741e783ce1b943938265831a049c3a1425b8e62063438f41e7824e011c26184c500ba1c44079800b0e8606340bf8726824f1d4c36c80470986049c12d8a8303e2099417481e684b71b640f58127008e130c38883d904b613ca28bc4c3098a011c0798083142a0c0422d86cd0166145c2c5850d00a201a437c44f38006018c26184c5008e03cc0418a150efe1d6c55585170b16143427980508d63116c39c44f380d21c22132c4cf099a130c262826483cf000c37941278006049c02e8047098613140f386eb01e6002c0d6873508b61d8c3a08764824f011c26184c5024e1ac438841278006049c03186d903d613ca093c05d14660c2c51f812689e701b417c80470986131427987108a1f0be428780510a16165428a875b08b602cc36a475b81661b6a287c2f900a2143c529471180061baa37ec45b0d991b663a981f508f2000c187806305f229c436c81f5008e130c26281270dd60794279ca1501e60144369808309e5) (ReplayFast.packedGroup 6 0x122424b80870d321d1452b87030daa034405e806f04da1b2403380c30a260d4c3b8859f0c1e147419e81430ebe0f8c4e8876e810f000426484cf04f6051a000c00103e22a0c02384cf0992132c0438279041a29b4058c1d500ee084a043c00103e2011c24a848d14fa060c003800b04c6014c0f2803d010e29c4169842e810f011c0008a7d0016098c0968a1503ca014c061811500b6131426180f1010e1b543b8835b0ee5021e07a81f1150628f40a4821304d604d406f8a21071601c43584083801a0aa2028c0030d25000602380010eaa000c34a84cf099a130c262805105be07bc0d6800b01e2044c05e874c80a31bfc06786d10232036c399845b0eda29c43ab81e305f6014428585950a2a1d3408c80030d2a02f43628067810a02ca000c047010e01ec26784cd0986131400082df03de06b400580f1022629cc1094001808e285424c808700f6034401e800103d6133c24a84c9092e019c13c808302be02c44e882d101920a2404580108107021c03d808281a3008c08f40b180f6285426784cb042a07540818021019200f41c180b08107130c262821301a201645304067810e01ec244848d099202f40618067023e00f416984b9010608aa08fc4cf099a130c2628a768107021c11480670106047c24a848d08620504397871d03161e0208fc2d3023e281c22b4083810e02f403d8489092a132c0128a3b13a2107c26784cd098613140ba81790016070c53a4067810e02f403d8a150106019c093821300b2051c39487030e6e079c51386d4828f0b8412e4127817a285411480b080cf133c266811300ce287a058c021023e02c4394871703161dd2058c6db0246049c22d86cb0716021405841278e3e1c340c5873c823f01ec01e8489092a123426582cd0872109422940d1899e1334109821500b2070c0898a1e8107021c05e807b0b3a016453f8067825a045450a84cf099a130c2628067022603c404180b10eee137c3b940b18db6037c51c400183ea011c04384cf099a130c262800105be06b400580f1022629cc05e825d05c21d42000c1f5008e021c03d84cf0992036c058831103ea021c03d8213010e030c05e8a71142a09ac0008a570e06079c36a876f0d921dc404283e30a4202ca000c08703ea29c4000845d01a201ec010803d045207d423a8a970876113417084c30c5e18a406cc16713950346043807b03ea133c26582e28163011c2ce805b1531000650a87370e3e1be452886cd0e720bec03880510a16165428a85250166020c000826302fa016c55240878006131434686990d1207a408d80870d3e116c34781ef035a002c131812d09dd021e00184c503ea29c434d812705f6014428585950a4a021c0be8147029606b4347408783ea1bd2023c0470dd5018e0a689c0808f1d4c26484cf00c609ec0238a83098a021c3a287030e6e09b40fd4087808e018c26484cf04f6021c05880d10a0a08bc06c811f010e08bc06c807d1506133c24484950996274401e82d3083e05cc0e7804a82e705340ba411f899e2a0c26581d300fa122424a89d1007a0b4c20f811108b6133c26581d3098a1d2c38486a90bdd04460a6817281bf0bec180877a81a3011c03184c9099e09ec0438a830162034411780d901be0444261805300ae0f62088ca830992133c13d80df099a130c01e82ef09860dfc1e740d189861314398873f0df209b432680d10c79037e2838265045e1d24383826d035102c602381ff14be02c206cc4c3098a008c01081110d420b842e840b1808e07fc03184c9099e09ec0438a830dca015c02d830f01b202c40108a83023e037c156803c81bf076c3b487650e020e24039819e810f2a0c04387150341018e1c380470006037c34c822d00c6037c001869905f2011a06fc38700c6011c06f82f9045b01ec0f88a83099e132c1088a6d045a07521c5ca190e110be603d81f1099e133426184c904260be413c40df80061a7c0018a8301bd0e1e031804703e22962033c3870e0a019c353438780e2019435c41db85f61d92031c753008e2a0c03187730e6e08bc27687730e06133426184c9098a29c41f8876f07c20f2c3214063808e018c279807b03e22a0c26784cb14da076c11682e383aa0842116c07b03e212542468021007a0b4c217818283b7076c3bf845b0e75076e1328aa880c7011c0f88a8314e2018c03d8213099e29b403d81f115061334265821103aa0084539810d0091018e001868f045e076a023c063008e1b9c37184cf099209ec36e826d0c31018e03187528357009401e414188da18da06ec38b070e163a031c063008e1c8c08f84cf0992131413d814100b203743a287770e0609b40378601045e11c439b86c109e9037626484cf008e09ec06e83c304ba0e2c4e74135826a1be20d4c4c3098a18ec1c4845b0efd050602380630e46047c26181ab0e521d143bb870304da0b8c276877303521d14381806f09861adc11680f900ba0f5423883db028113b626f877688df147409d42e38e8a1c0c13684c9099e09ec262873703f708bc31e41ab8992133c023827b00c607ec3a180dd03561c04391826d05c61cbc24a848d087214c2171c26d023e130c3b681a987b2131402e8307035206bc0e08a35030e1c6206ec0470992133c13d80dd0ed106ae26181ab045b133c26584c5145206a20fdc4c9099e011c13d8063092a))) (q (q (ReplayFast.packedGroup 6 0x121c26e46e98d8e032a373c14f03d510c622784308dcb05b40f546e390a6215c26f88548a67096429946e186d614b22ebc3070bad0e461d2839089fb005427e463d877a18f236ac3b90da9055e0ab81808c9b08a4326459f875a167a2f7c0790bdd1b7626184c501e20034077805b05da04ac0004097825a025a346c0210d19146609685188daf1b5c36e804a8dbf0ba4173832f0502076a36ec0070012069c02e82e68db703a436cc247093e27aa36bc05500ae069c00782e68dab03a436546d383e2060a368c00b000a05d2367c14d03011afe01286be8d8f13bc06645f18d8e17c443d46cd877a097222ec07f07d90afe15f845c884b01ec1094399857e1f9c21287ea812f025c1cc41d180ea0742365c32f048d1b26096858e8d8b128414286ab880a0042134c26904ce09244f545c18d560634362447582c6059c2e0447388e6017423a41df83be01cc4ea46c781fe03dc40046c58312236a361c3a1044d1b0615a87d68d7b0af44af42b985722634160898e85730adc15c89a68b6316c425546bb8232050a15fc6bb057a0afc4d346bb933a0b044d046b987fa0992350c6a10f7910de20d8520886710dc24784328d6f1adc43b80fd10151ade07f80f70ff91ad629a82208d671acc3ca878301f21e4a359c6b30f0e03f43cb46b381fe03dc3c246af8d5e1f2a1f3c55d0ae60eb41f3469f849a1a7a358c3a509f11abe15989568d5b119c26e46ab9196064c48346a98c760882353c91b135610ac4d646a584de1a8e20f85b88d43061c3e3469f877603a4086469d831a062446b469b87fa10d234cc18d125d1a5e12582408d2b0f040f1447d80ae015423e469385020bb21ccc39901e51a46500817e8d1f0a040188010812b025405a468d80ea00f22b7c3590add1a2e262824909b91a2627589e88d0f0fe420543f1877e0fc22afc3ad0abd13fe26c84d7021e13fc086464587fa19122bbc265045a00cc2bb4685874a0f1c1c6429d852a0a740084083800a020a341c02d0099194e25481a989d206a2326c4e906f6067a325c381033d1916226822c873b0e741f34643876214b231ec37103c518ee1aa85388c5f210407c87ee8c57278c533460187f210322b1c2e1071914f61d0856288c314f423045fd8c0217f442180fd100d180630088748c4f052413f4611843227ea301c0ff01ee1ffa2a7c54f05bd180641b80ff0ff517f607b80f90fe117c607e880e82bb11b42d1415b82b6057425045ef890a094c02445d787ae174602983228b9b01fc19145b785fe10822d9c077037e012a2d8c5b10b2d16be1fc84108b5b21bc438842b10c10e761ce82f88b5707e402f451b80ae015423c41298252024405a4101876a010417b851b020116a6230821584ae066c0a5420f842a0154107454b880e152a279c4f304fd169e1c0827c89e713cc1fa45a58abe095c13c45a187ee10322cfc32906c60d022afc32906c629a41a0855f0b6d16761c08595877e0fba2c9c3bd03c5163e04580ea8b1b078c2c5c49b045916260fc82668b0f0cbc0f1458586e615b22bfc07906450aae1fa83ef04fe13cc13c42a185420024155457785020a8a2bac263091e09922b8c38905f115b61dc832f04b9159e14c81e88ac3126c132822d00660a0c15145418a82101c5354553877603a41234551853227da1c8c3c70721153e2af83408a9b10041ff80108a8f0cbc1174545849613722a1c0a904b914f61ac82e28a630d5c2b7452d94f212b2295c56d0b3612b2294c1f90476299228dc3570a35149e18084208a4b00140b74523805a0122290c02f02e914761df811288ef0c2423b4519873227121f9c37f07db0fcc26983ec8a2f07cc108451580f6144e01389d68a1f0844286c05d0641142e029821087a30e141e84509860e0f5a283c2850545141602e83228a0701fc10944ff8052012a27ac1f3042513ce0f98133024113be04480b489db0ec41884231843208c20e5c07d13b904f61f1813c8393072c0e484dc898f003c15244c18842288a25fc13307a107460108048839b074426c81cc897b15f420844bb805612e603c8048890b01e40254285850a0a0c250447185f20e741f2445d887627b2213c4c513e10f4e00183d2884b0af44f342ef8b4e0bba211c5950b0910862cf86de883f153c2a643d58a9e150a1d0c54f0a790e7e2a7852c873b15dc2ba439b8aee15c21c5c5770acd0e262bb8560870f15dc2a943598b1a16221abc58d0aa10d562c6857e86a716cc2c343518b16148a188c5af098d0be62d684c685df169426342e38b56131a16fc5a9098d0b462c98484851312a44ff427d8946130213bc4a313bd09d625189e084cb12942104241898a0902131c4a3097109762538352848f130c1ce424389860e7a11fc4c3074108be261839a845b129420f420d894a109a0fdc4a5084507ae252842483d3129c1ac41e7894e0d520f1c4a706a1076e25383568353128c25d41a1894612fa0cfc4a3097905f6262824682f31314121414b898a08fa0a4c02513b1051e03e8a3a826b000c34e412780061a6a08fc0030d31045600186908217000c347410980061a2206fc0030d09036e001868281a3000c34340b38b1a14aa043c10b09b60422023c27d09aa09d2000c0470ea2000402384c9099e09dc0a3874c80cf002c0bf40478ea6011c50a84c9099e000413d8003099a) (ReplayFast.packedGroup 6 0xdd41f746ab85721f7a27bc21904b213da354c49109260262025c07500951a76128851c8ceb0cbc19980f285d70bac0004673880205ac132466d892a08b2332c05b0cc70ba400040e5802203943a8465f81520dd41f78087012e0972288c2590dee299a085c03d018d027e288809e81b7045408580da8c87086432144df89be239a118c19b046119664a7895909be256a326c1330481179e12c85e68c870964119442789ba2a34087417b80a6109a085ca1702f606cc0854629825603ca292c00b0a49187e007800b098603cc50d805b0c3b1d3c000459786ea07a22c8c3cb079219ca27bc4f7044116261eb822e84e3096413840e78776039a19ac95312d2137c4b540e7866a039c2c4875b047d16261dd824701ce00422b5c491086914c629887ab0d3a2322242c02d090914c62b5853081c70f3c07183d68ad7064c0c387b681c7038c08640a18142021a2b4c0bf010d154e4a9893104da229a298c9050d3a1f02295c21f0509023e1df86f8811b023404784a088b30d9c32143eb87860faa0efc12303bd0e960b4872a871f0154029826686df07cc133436d874214aa1acc36d0a7d0bbe25484e706fa0576227826281bb0e94177815d06b2085c24f80dd074a154c1b783c10a6218a41e484ad065a16642cb856b0b22271c1c789ba86df0e940ae8359093e154c06e83c906d618a410b8621065212b41b785990b2e16444e3838f88b213821acc3af074a05741ac83c9049a0e3c3144359849a03a4120825706b114c61b0854287f3100c355438f865a0be4380839b04ae1cc41c743a581ba03661fc80d886b30f2427c42f58d5216ba06ec0dd0c710bbe0ae8676848714c417a40dd8c66057412180dd074a0bbc1e4824d0b1213a42b440dd874a0fe4126862d01ba0d62177c3c105dd15a627c825714dd0e96121815d094613a41dd84690d150bbe32684910721090e39e824281bb0e9429f856905de16d45348a9301ba095c06782170481090e121862c872302a41bd825c848703a41268553093e27ac12183910655090e1dd80e90e2a090a2a9c3bb01d209343a285528b130eb41d286628ae71aa4300456f8ade117a2b0c2e105e913fe0ff8690884f016c18f43e586160ba21b6c569071d057636a824d0dae05741b684ff01d20f9413a842687cb124c1f244ff8daa1b5c30e86330a7e271c2b487650792138438f846b0de619d213ac383045209d21f2c22903510db636b86330daa1144225836d0ac20f0c1d782ef0b6a13fc1b183e5062a1c7c32f44ff8e3e19b21b6c6d50c3a1144126857306da1cec32c436d86da13fa2b9c73b0cc913fe18a821d85de15cc39f415d8daa09340ae872f077603a42b086db0439109e3ac8727084e001c00782a303f5119614e822c82bb09340ae83bb01d215841c8832b093e1d4c11f415d8dae112c22886330daa18740ae821706220e8438c85ec82bb09340ae80cf0c3e0cac02984fe82bb0574232432b93d61624120415d875a14fc1a982f907360574195867488cb14fc1a9815d0cd908763ac821d08c91b6e126839109fe015c1eb46d985de16d427046d78db618e21f2c2ef0ae603a41dd824d07ca0f0c08786d90dae090a3adc30b05cd187e4f5824103f2187a36dc6d50db626fc1d7852c8db71b543af83b10aef26fc296456181d20eec36d824288cb15dc2b0823e843b1d6c232821b043a0a723b2c2e113751d8e268820c8b530ff40fd415d82ba11b41fd85a88ebf1b54333461d8762187230fc61f034e1d76003800f05451d6e3ac842704c90cae1958a908eb31274200872684df08141374757936a23041f089b88eab1d240a5475386160f5a3a8c74904811d363a6897f07c622c23a6c3df07ba22b23a5c8af12fa0f844c04749843608740084747822601d406346d587820934397832f0daa03a43a2c23f06160e441eb474385020b9a3a0c37b0452276a394c3c10e511cfe1e483e48e5f18b4397873d849a1cee17083588e73112c0d046e1875e1b8239bc3c101520de40f447358152044a399c21704411cc606782408e5f1a14338434589220d1413146a58d4a138a38cc16304411c0e1e584e08d0b0b841d4853f0ad21c0a232c22d0e3208321c8c059026627e21acc3a50a7e15a41718359078e0e4434280cf08fe119427c82bb83360aea381c32d0e051ca61bd872887cf0d8c1f346db87761c5436d472d85020baa395c4ab1396166424086b48e5302a40f4472793d627bc12042bb84ae05e215ac2bb056a262a392c2810dcf00c4152461f8dce069a30ec61d074a187a391c4db077e03b44f54721820a0752373c4010dcd1c7e23684e08e3b135c268838107dd1c6e31d822686bb0f241ae4719893a109a36dc3bb049a1b6a361c6c306211c5e171835907f611b422f47158dae0934074810e8e230e84112470f80560122386c5810b060e841c482250e17120c1a1470982ce1682383c30505cd0f9e1e483e70b3d0e761e4839c881b0fe42be840c8a8b13142a24705895210e2381c3cb07191c061e584f88dff016c13346fd83de06b237dc07d00791be625184e709b914ae241822087330e242c0436f86de14ac1cc46f793fa138a379c44b07fa1bca37ac57106851bce254842e8de311b433c46ef88da19b21ccc32b0d090afe15f83988b630f1c2d846ed8796255206cc44301b11bae0048174890f)) (q (ReplayFast.packedGroup 6 0x3bc536817f0d9e270c023805900ba05cc14c87430286154c420820787e61f9c1ec414385160a6432a833f0c9103be13b86ce801b053401281750532107400686bf01220b2c50180ee8277280c4af40ef9176282c53686cf00c620d4127827b09d62102006c6bf0596280c0a681f714da05fc50586cf1386003402c805d03b224ec4b9826d023601bc0d782070a5e0d4409d814301ea0f6c077856d08ca093c13d84d30e861622232c64906c62672048c14d004a024423246bb8d7621bc05d89648d7722e41658711029a29b40bf8a0b03b207fc4a089a700e204641f18979135e09b417e8a130d751c4650189a088cb0a740ba43ff804a05d2006c14d004a092c3aa8175001a0ffc23384650c2d0cde1a6833685a3059c38882d0908700ac0ba4841937e19ec1b1866e907f0ecc04e86c2881f0fdc0b3840e824b0474092885e907b20f445e83dd0ead17f630385fc8c2f185c01e483d87be1d5a41cc02705511c7e4b7871f121920de0438113077618a2401c4d70f5313441fa46c9812e1b243d4825c8edf0d6c434454786f2151a207c43d081d1ae63b7881101ee200a226c44d0d7120d611580c88b8f07440e644658ce611922e2c5c504b2171a3c8c9f50f2120861d783b50bc515ce10c81670ae509c607b82708a7b14f411242118926122c24c849f042120760498540903303c411f4793814602ac00845478772151a3b9c7730f25039e00580e68ac70ef42b1481789d61b522cac4eb0b29036e51580da80db01ac036457f860a15fa407c0790a45039612680e481cf0014073465f877e197a391c3b70e451abe0b88175029e1e02159c2b30d5e0adc15787dc8d5f262c15e87d685670acc4c640ad8d5e257a052c0ad014a0fe20fec1fd0305159e1bc856680c712a4379869b00c61ae2351c25915161a8c272456386e60972277c09509de0972279c4eb077e0944279856290170a4c0f1480786ea150a402c3bf07e9151e2c387450a8d1ab625286ac8dab0ef436a433f87620cfa159c2b3133920061fa8a03018d1a0623686808fff01041da89c903751f7e20b84548f9b059c20647bf8782044c043824d0ce90b461fb82d0885b10b425640f181d603c4096822e8d1713ac34545d180b617423cfc02909711e7601480488c77059c31d82268f371e6c3ce879f0312224a3cec193030e1e723cdc88d0f36063444547a78f4e249448181890fd91e9e3d387bf032e23423dbc253021918ee31d840e8f571eac410881503622072338c3c90ce119e61e386788ac713ac128827885670acc3ef424387520b8412185628f6b119c0f547ab8f5624a40da88e28f5706dc0d988d48e3308ac25b80c68c2f01540bf461583ee29b40ea41bd83de06f2176c38505d906b61c283d8834f06b434b81a68423056c0d641bd837a08422a0c12f01690c2e126851c80e701cc18b428786160a1a119c541046509be137854b0e31182612e85430b1d181e30a82590c0d17a630b82590c11179e2f385e88f17092c3c54085810a28e23c8c031015d062e0c588ed121a06243e6418b8f2206440c587aa8f2323240cb87b68f1b0e04131478b848a04ac0a547678ece1e443c6818f0f151e460c88199102d1d9e41087670f211ea6096839501dd1e9e0c581910f65181612c86048d431a843da87730f4e1a843da87730f511ed63508195032e062c3da47a7831e1e9a3fec07b0ff7009c01e42b1856226723fbc007001e0a9a385c09d0e1627ea3fac1610d851dd61948367068117c62f887748b170a642c5863c8adf0ef41b88566871b0b842b7838c8fe3124c24e842e8fdf010417b462f8c5e20d23f5c80510e603f44204773832206640cb88c68d6f1adc3b947e7876e08fa372c467053e1b923e3c1d500ee012211ec23d09411ad635a8481081d17d60b381630be91ef624082208f6300dc52781448f2f04cc1f7439780f201d416d4287850e0e5c17644c7800e131a3cac46704c91936096864c8d431e4c35087b08f271e4c0c6818911c51e4e4678193121101b6036806911411e1e26b84d9021d1e160078007049a1d523c1c14d0a4103b61db83bf01d91e0626b84db03a5012e010804a8503187414080008eff00c40f14563865a158a187c30f14211dee3bd88ed1266061c486477b8ef606540c589048ef7235c0c788c88ef3139c1b982628eef266448a842b13351dce3b987f28eeb1fd441e80f910911dce42280f910711dc642587f701f220fa3b7c0ff01fa21f22f5c16702c617aa3b4c4450cfd1d9e0c688188ecb0fd403f83ef060e0c823afc1530a411d66128810e8d8f0e140764131819604c4363475380a6016c190474f89d60ef41ba83ef018e09743a5c13101291d1618287428e8313ac39fc3bd0e7d1cf6002873c82ef00cc008829702ed1cfe1ba83f48e7b0034152452b801e0034295473b94060fd2398c02502ea05bc233822c8e5f139c1fa413d80e204f2395c74d0e9507de0aa81f702fd1c9e0fa871313a512b60ff818282ef00cc0bb40e389aa134c05480e286fb139c1be8262867f0d9c19f84ac8e3f10ac4b2471594020602365c3b90d95157612682408a870f042a14233843208ca205c57d08150cfe2cc855d067d0e461e083908def13a43a0459d89ce1672339c4670ce5161e1dc85868c3f131430f46db87520b7a151c03105451b5e1ba86cc8dab) (ReplayFast.packedGroup 6 0x102e1d8840a8c43056c22d4613834a1e1212dc3bf04b50a9e01382a689e313c413c4487891a121a304c00f0dd50fc609683f0859f0b1416781e28c0b0a6c0f4434385220d0a2efc1d10a460b5a138c3b104e10bee03e832083ff07fc17d43198992133426183cf07ea2874000831914a902961bc80a48ab30b342ac404584a601121a0c3b3068117261e1883c8b83044c0458628871b0cb41c645bd8c9a0f5a2b8ca030aaf02f40f4454b83fa1a82100c20104f50e1e1298386894f029c253452d8a5a0fd2211c5c108461eba132c1eb059a0992139c3c10aad0146000827300a10dc61ba88170e82152c3b540f3877e0dc407942c9859215c22dcc2190c1516a626d81d68b37069422d42e780b60b9a2ccc5050a05108e2e087bb030e1f1209bc1370ca90c6e18d83f488170a44205428f851e108a2c5c79f07e91626302861289c716e4271426784b2182a0a5c14b04ce15de0a5812b13d515c616283f4856b017437f42b185620ad42b8898e8563269c158898c8ae30abc4d0445b8f8e073a147c28f051a19aa08cc97b1256116c4c24117852219ba06fc4c30cc5034608b811901a2285406f454783e21a420ddc04103750ae635582b90d82151a285c50b12c10f6627483d88adf242c21589668ad729f451b827a8acf00c41534089811209e22a3c2b90fc514b618383ee8a1f01fc287450b8d7a1f2a255c3cb0ce1112602e8a48802f09fc13c801703e6142a1c3c4c307761ab2138c3b50b790366321827114d5021e1c383b10c4a036429680870c760e1a06cc635070e14b407784ab0b32166c2bd8687051603641d183750b0e07a4054844881b30ec406c452d8dc218ca103c47f0685042e346851503ad021e08584d5049a021a085c3bf01520dd42b3810d040e04a414f87470215036606c862088b3075437e81d688930ed436d85c881970dd40654337877e11220ffc45103fd08e6141833683f308e40fc444789ce1e32031c44b00c510fe33a8608871b0ea41c64285850a00c415442a389420a141a682a2870f03bc53d4371877e1a740458758814b150c052856a86d70dc4065873686cf02a41e087b681df110c1b38633088e0ebc07785890aed0d9e22180ef088e0d9c22c862486cf02a42b742f789a213540e7403f870e1a7401f82f6819702a4275880514061d3a044c0cb011215020fdc37f0a5903be0fd836b088e03bc21d8443077a0dc43d4858a81df10fc0778367087618942e785710a8d14b627583f486d720841b5852c8a8f20fc2d4870a83f7110c22381fb0c7e151c2ef463f81de07ee221865b062607ea2a3c299065e151c31e85d683f718fc223829908760dc42b781fb0cbb026c3fa465b85f20e2431285cf013a1dd231fc63306d60872221c4430c690d9e31f844306cd0dae1b5863286cf0d9c334443f887e18da31fc0ef0a59183e31f82590c1d022606680890195195e4de848b86f209741bc880b0f25084624582108c9302a41bc80cc83a7074c0e7454b8a9615b22efc3b50752177a31dc3b50b9d147626c8803090a1472223c4470c3516a60b0828b0b5118be12986ac81df0ec4077402b805600bc08945ef88ce1a2227fc3b1075e199a106c9bd0bb907ee0fd820d093613fa282c0550a0917763c986d68b1b20c444480f9117d162614c87368ab3003434d41d38e1e074a040c2e10e2d013602680808aaf094439a455384ba0b0c0ed45518192032c2a7c0230df5152e19783b91032022c11f44a7805a044a202c4a70942133412e4403880a100a052c3c10936029412e44038936100c3c9825c8a7b073c42181d2808b001402288368a5f1dfc12e451794ce152c54543418652027429e834089ff135c0f144f3878e1ac224ec4f30b2912664de825c88cb145c13c40f381e61d62058c0b1039d021e1e0865f100e02a41ba820707ea0fbc0168097010d05a60b4883e87e31d4c1f8444987021cba21ac0790641108e32b82910cb90516194854e827f23fc3f481891245013e0a2804f027d10763bc837309221b32043c10d0bde021a039c07310d90fde1fb863a88170fdc20543d98952067a1cac07310d50d4605480c6867f0cbc4e24211893a124c24c849f086a13fc3f841f983f2084218bc9e30446120c37a42fb88a20a641bb826309a2134c2c642cb88a21d8c228829584c6123c0fd4207878207a20ffc48f09220ddc2a840fd83fe18ba07bc0f701fa03e442340f78fe603dc40641ff8fd603fc07b87f883bf077c22184470cb5077e3b4866082e723141f189b6801b0534012800d0c2d048e08c81231159050e454882501f221fa09dc24b029504de10285fe81df0ed42ee40e7877a07a2048c35b127d01ce4bb835b12e90036367800d0d9e0094039400d801a0534012817507fa1cc2039c14d14590036367814d07fe0244165814d059a270c0bf81ff03b2017402c8a0b14da07dc35d8415053a1d0c217800d01de1d0c0b986f30532102421482ad01ce21041ed813700e61564211844906ce189209bc3db02762172073c74302e61bcc14c82950812280c1658429055a0f8c42083f3040e0f6404580e7072a2004275814300e20c5c2ac8557084611241b385dd026e10820b9c2fd05f6266a09dc8ab03be227a077c9a9132a116c496400d8122003405e813a801b0b3400686a881230b341658a03029a009450580bb0122)))) (q (q (q (ReplayFast.packedGroup 6 0x223c0c9889c894f03d40d782ad09fa0efc25382c90552204430481c71122064c45141cb8072072c4c74567869a159a2b7c4e70e7d15b62dd82050bb5158e26b85a8887310e4310423d887208f21c4c43907110a1621c8284854710e415145478872151a2afc4390d15152621c875e8a5710e4295454588721c52283c4390a0d023621c808c8a1710e42a244f388721b12271c4390d11137621c8a00895710e4348415b8872056a0e4c4390391054e21c8152894710e426e44a18872128224cc26100e616242f483c50d4d120e2f586c284b31a7c316423184b208c20dcc163040a06e42a44453943a1cb416a42af855e186a21cc4a30c711046043867e849f10e41274399877e0e62047c4c5011e03721ccc4c50731087610e88ee86030ecc18040d981b2138a1efc3df13410fc612885c10eb108060fa820087bf268c21589168733093437c4343930e0f7c45940a18522059c0508481090610441cc834283e71b3c0f942758c7618fc12e424f88a606dc22a41bd86f6011a072c34101c906de1c18046811f093404741a9836606dc4694191849e13a40d48653091e259413f820b032209d40d587950c9a186a0c8c4e9049e09e412b827f0412082c32986d312ca06a424985a70dee062c0c881bd01360314094812f04d10646485819108e61f3c377855f0de10ace15982d70c350e2e127838a81e70efc275875907e203ca218c43d0e11103e233866d08850fee254844b088d0f662548430874b0e04023439d898a19821c6ca9d03ad0d960c488f68683184c06e42d183d2009c24c40478452011a15fc14d10850ae615f861a85570c743254249882610120cac7a70da60652103c2b90c3507ce0fb86d3039d06160c2815703fa04ea098c41908a902861d881670522081a042c1d7004a1aba023c4e9010a189419483a50142276c02382510492093c2e785b90bda0b440b18635073a0d02044c3650c35011e27483a507b2011c04483c305560edc31683fb02820e32023c0850c4a13a402380a1033e124424b85a50c65021602384e9033e12442c981e30b0e136c13c82570c6613cc3164047810a13a44ed863508a2186c02381310955021614583a50142103c0b3871a808f14540f98513010a011a255c31d0a1504c627489db0112129409884db03e5125e1d181e309fd0e961ec8636811313a40cf848f07b2276c38e83ef07da136c04482d303e6051c2b741f38a2a09fa050c0a103e60bae04e85ce83e707cc31240a1813602820f9c4e9033e124404d856d0ac612ac316832d139d028612884e9033e124c175827f01920e940f98129025e001405085b304d10e9627483a504f10a0624b82810b2515c653586468adf07ac22a4561840a17da25ec311097a0e843de455994ce191a1eac25309ae1c820aec4a902b908c62a4862b0622080c0b083d50462073a267c57b02ce1ad2226c55908991226367865486870ec41a14427876a1fba1fec3a90ac105be1fe86688257122436e84cb099e1334264861f02de070c213812b098619921b8c0cb06e1042e166810a8aa302f431344df818615c2252c4e708e1032e1df80cb0b2d11c62d383810e5e0fbc09882d30396154400289e4873b0d941ce428d851a186a1cec4510c350bae114839c8013130c00482ea873b13a413c423d8a3208f21c5c46703a902b6056861a871314ac373435f878e11c218bc44b07110c0604e831685fb0bf417f830313350bf64cb83011359087626f88ea83db15bc38f4145928224740c687e2823711d42fa81390be502161248a0c80e30f241948363073a051410e82f90db213e408d807107160bf40f6808506bd10d621a810e888712942f743a58a8203220cbc6350bda065c1d28443032f083c09b81710bf608ac46b4195832e06543f68193120506560cc81950f65065e4a687c9032e2392232c4d909a2119431441738b9205cc3ab42f39362264c1798832856f0adc30d4315862a186a172c38505c919461c286928b0b100433984510eb914ee0b8820f11c50e26254826281a30344084422581360c5a103c2250e1a14ec2088389040d1606172831d098e0a8439e868f0b0901a603487b0807f160404d803e872b106c150407380e60e5231cc0870c710f3e1c283ce82df00ac0b745fb82ce17ea325c2b30c3517ee0b185fa801300240f280df898a00f402b8a0d01bd16ae09985aa8bf3139c325449d89521ce210ac229070212720dcc215037113d61c784f4883f17e432840d9883e0e841ea80d882db05b40b580108d370f24351417d8e9205f233ac6750d361f8c0c787ba8d3706640c6891c8ceb25043e28191120d0246048893c8ce324641ad88608be7059c0b185f28c8b136c26b81d503ae07bc21245598ab21912335c4d509a2083c543830d03a919a622587948b23021c2c8408187520202331c189030e1f2c28a892e8cc3098400045978152165a048c09110c501ce3b780728cbf197c479893503261f5232fc65f0f86065c46c465f832a06643d6450d8a0601fc286465b80ba1c4a32ac1f70da60732326c441088a19f2321c9bd03cd0d1e181896284730d1c11c82d68bf308142fc4603840a1ffa07bc0f710f203dc301883a8c7f078c14b87928803119c200816b03d518ee24d86e5137918860a9862088c30fec23041b5836a249a314c4d109b209fa1d7c3af0cf5) (ReplayFast.packedGroup 6 0x1a5402380290f3e07542cc838d0a42075a0eac63903fe0c72014c593092e079c32e802881b707044b04033817a0ae2017c0bd056500a634a802903a20aca014c63903c6135c34a802309b6116c023856303de109415940238c72011c29784d709b600cc14d81e7004600bc014856303aa07bc28182b2806714bc1de803303ce008c11940338a5e0ef418e86390a5e00cc0168563004e0d3c14f819d07820ef41d18005008e0ae421d8a870cb61b1c1e880db04721f342f04239878e07044d2423380620aaa117c63909ce1cbc3a9808684571a140218806826704cc0d6421189ca0f0c1e5801c841b0e341684201893e15dc19f89ea83bf0de419889bd0f2618120e4c043046506c6088804302a503c60ce804301e1066e02c8536832f1e5c0434165808606741bc820903c60a4c078c0f102b5057e29e814d05ed056e0d8875b0365048607481b281e3022c07882e70b1d0446005821b13e6053c2bb86c6821f072c3e541018f1e072c41540f79106072c3cc40db8be21acc0e580f681870e9c1b1835e81430c441b68358810f0fbc29681ac80ef11b423082bb0b4501a6021801d0362164c0d7874280cf0ea417086db05f214fc203839b06a6117c231847f0902066c1c98221019e05840bc8a8f0161019604586c680a309fc2518077038e1192015c43b040200ac2548779042a10ec015820109521de428280510936297c217405180ca08040158051058610ec0ae84d309521de4282855302ba134c264843b0952195c20182110a9212ac0ad815e80cb10ec015820109521de418e4051887600ac10084a90ef20a6c18e40418ba6178434d85d8805700ac14d829f03bd00ae02082990ea600ac5018065102e0c1c190805500a2048403c80db00110146020829900ca00ac40b830706421d143a983bd06e2157c26c843b040201045018211053200ac03283bd0886143c24284eb0ea60c4c145805504f60dd41f782730e9e0c3c04d843303ee09a4067805102020282032c22b00820a642868a03052e00ac21d8375041a19cc061893103921f02020c41103be059c0158411058e0104032828b021e12f2032c01304561922020c2c7082200ac189828b090a01440b2804101420dac0cb40418876109c0208555073e06ec10181990ece04443c4402b842a077c189828b00d200ac1e2824280570b0c0438043033a097404d822f005603a430880648057010c161819d04ba00ac14d82930ba208bc04380670b1e1d2412587450b7a08ca117c5d70039019e050831305160144213835705c500ae10a802b00ce0b1c0ef402b860e0c14189828b069a0d3c054802b021e08bc1714067840210ec184843300b6017411c8067016908e606382150586077a119c19d005508be1ab83fc842b0a6418e42098086067412e420183ca0a640fdc637087a18d20f2c1dd0c6d00de156803683bb110430d41cf888a186a0e5c2bd0c350726160861a83830da430d41b5870a0ba20d9c2470c5906c611f862c835f0f3431640e981d218b20d4c3bb0c5906761dc862c82ff0edc3164137898618b208fc4d9023d04d6197823882570a0c2b34071875a01c208fc4d70869045e262823c822b02741f340df81be045440d81b1103d04560d481b4821f0ed4050410d821e04342d6410f8b5a0d6c4d4410d8ce20d6c21589a68213229425b88b682070b54158861a81e7191c2fa862a81df0b6410340df91a6204c0d988da81a308cc32340cb83a20212043c087075d030e04381368143021c2f24069810e19ea032c0870c19014604385fe809f11b433e4043865e18b201fc2050c3100ae117862c803b1b2c31640018026094426284cb0992130c266862d005600040e7827b04fe112429484bf05d2043405e83d280030794128802b0086132c24a868d04ca1334000810d036e0d9c04d801309fe1314043867f014200fa000c2510056010c10484950996004c00e868d04ca187c2618495091a1324262817f14ca09e400080c3033a093c229401d942a040c261801d018a04d411485908087133426584c508b2187c087402b899a094402184c9099a130c262801304a203d4135827b0892282c1f884bf03820ba4015810901a2045409a811f139a07742db846e8057133426184c504a2132413d83f10382004c13f8a5b04ae00ac316848d0996037c05e810d0c3e299429e8201089a1db434086f101de16c2021c1c30256043a01fc6110c81007626183e500a1004e10a80cb002600fc00e8087051d007601f801301960a842758215077e0f6c0d7825101ea09ac0ef8457116a1d8402784e30a3e1404034869d10520194021801d002a23e42a887da80d31d8434681c9038e1f6c47c8193127100fe00984eb077e119c22183870abe03cc34681e480270efc1bf8595022e08541df81fb0196004c0778069062619bc33f83b102ce028401f85ae80d310ec145840f00d1004e1bf8595077e004c08bc3190885004e00980cb042a021c034c1170cfd004e27583bf055a032c1ed81af04a203d413584a70396000c27e806909c6110c00980190af60b24154800f0c1215ac40a81c70ee515ee47a81c9104d072e1df81fb0af6072c3eb457b89d60efc50182c90fc5129e1df81fb09d6129c2bd8a0305921e922bdc1cb0f41129e27582ad01960efc0d7825101ea000c27e84e30886129c40481c9038e)) (q (ReplayFast.packedGroup 6 0xb2c31c424780021712031c0630c7109160008606848700042f442418002179a11fc001084908f6000860e8477000439342338e5e18e2116c001071d08a61778638842b0e4431c4213868a18e2107c0010655082e394863883f31c1431c41ef8df218e20f3c59d0c71077e2ba863883bb000428141d7851218e20dfc27d0c7106f613b8638836f000412a41a7870618e20d0c3810c71067e4ed86388333098c31c4191896618e20c6c4e70c71062e258863882ef12a431c416d86ee18e20b5c0010bb50576000826082a30004109414d8002097a09ac44b0c7104be22786388247000430c41218002083a08dc4510c71044e25b86388217068431c4107833e18e2062c0010c9d023625a863880db0dcc31c4035817a257a001c639006a000c1c182da8033000427a4003811a2164062895f0172245c31c844f08a2257c25880030da61e0c216854503fa060c46e886500da25240ec8019024600dc27d84210a4e0c0c4a18287128d03c6000820f02e22372062c6390312113c113853906aa18dc062818908761682062c63908a218d2046c18d10b20234062863903fe257c3c18003006a066449084b1026a1522062c08d10b206640c988fd119a18e4227895f0962000c2a280350269023642c808d01e200c40628639001e06640c988fd08a20aa2062c639011a06640c988fd018a2332078c639006a0e0c159408d90b218e44af80030332041c0468921096210dc0a880f0811b18e40a68783082a1b3c254808d0539041e4af8035020e030416e41078c72257c01a84b70565009e31c851300aa009c30b818308961fda082c3370c7103f631c843b06fa073a078c41b0509033631c84e708da02040bf83eb0db103162278180814f18e41bd800d08ce09d4003816b014d00b6006824b04ba07a424f83310666131c15282d1005a044c0638201025215040d181a6817f003c050c749034a04ea02ec05b00ae017418380a0815b067402181e3052e14bc104846702d603c4053c24b0b3501461bd8638808f077c24540458c720dec0068593045e010a01ec56f0c71005e0b185ec800318e41148639074a18cc00080170c72011c1b0859f0652156c2b2835c802f03343124001819a000404e8624800300042e740138d721dc2002c3c3078e06a4090400181fa001418e8000800b0e9431c40018c72000407e80cd000a0a8420d8191002d001631c825109d209fc00080fd029202b2000c639007a005c12884e904fe000413c8005037e01440828107018a04bc40e824509e1001600b803d01fa004c18e80cd000a0e2c15080ac800b18e400b80cd008e09442748279007a001407e8013063a00040fb81f9031612bc28380ac807b18e412884e904fe005c10580fd04f2011c05f868d007a042c089804504760f5200bc639074a037431c825109d2005a002c639000a13a41288279014e1504062411182ce013a085c68d0ad103f60db863881e7060c48540cd837a18e2050c5bf03910266074855c8127219c4b6835b12d502161338618808325c43e882b712e900a631c83990639008e21e8606801b18e4269802913b606741de83cf04c612a4247849309220f0426d84d7008e008c02081ff045a07542ba82b90a4a06ac0bb800d017611f4088849880830f3c2f581710072083c1d184db065a0f2c470835909f2107c06782570482024a01cc3cb120100a631c83a309a602640ff80290072067c2488041059a079c04d8482808318e42698039005202640ff815d0876011c02086e8807318e41e08029013207fc269815d077a0e8c26684b100720d241a782cd0d06151431c804702e2083c0638129010a046c3cd40398c7212c404c81ff0052134c0ae84cd00720334050834b0a8a03ca050c0a103cd03ce31c8171008e083c21140cd8c72011c014809903fe134c0ae843b008100e631c809903fe00a402384d302ba10ec1e081d105a602f40f380390083016402d8040810b05c421d80fd081a172a020c171041e0e8c2f5847b081a107c02788e4807318e4199849f013207fc0148171033a0f041de83a309b6011c36383cf0bd60cac07980fd04c2171439540298c7202640ff843b033a0f041de83a309b6133426b8047005212c4011833306920d2c06681d10072021432289bd150e05840d886c704060dbc20685fd0081033606380b50ba20b5a014c63909a602640cf849100520d3c16680cc814302540634099833a0ef41e78099063a0c541e381c1136502661de8632812710f42f44023804600a40ce83bd0132024c31c84db099a011c368817502a6131c0a6814f022212a425883cf01421e045438727016a1262050c4bb03a20b6a049c639004600a41a784d30132024c085852303a2203c02980a1018d042e31c80230052134c26b84db077a0d3c04c8093008e19140eb80c70b322a1c050c0b50e7a057416d84b1064a1012049c63909b6133426984d7008e124c21c826302ea042c0638093016a014c54380490ac5026631c84d309ae136c0118029069e133414b809909261d2421c8263043e106c049810b018d026631c84d309ae136c014831703e607fc14b83bd042a0d3c0ce83a303de15d415c8161035605b40e880bb00ae11f404c8651019e028431881dd07be20bc178877681430f3c0b981dd0cf202820f7c63909620922014c63903c6136c26b859303ce) (ReplayFast.packedGroup 6 0x25742bf85bf1046018403e87cb114a005408e8036803701ac282801b12ca063c079401b8bae258c035850508ee259c0f0801a80d704bc0de401b85fe0b4c16287cb12ae01ac00d811d1149006e00d8037884213ec01b40c592c218cc1f188a4818302ec346831d12be03043fd805710460bc43a1895c8183258418e895f055e255a05dc961021e0c744af40af80f60524346827681130f0c1e5817f00f1015612a8132809b043c4b040458f960adc4ab402f879600ba020c15d008100d64b9897503961f42014c045005201f401a822d017500d601a875c808b002c029802900fa011400780070e92015401a8089009a22da044c00b006a001c014804504ae014c03e800f0e9201541a080af009a01ec03a882d10b624f407f826d02d5015611984db01da083a026c0890382199a022c05300aa05340268035005201f40078045026a0a9c05d823d055a02244c640bb818a25d2022c029000e011405d804d001600d405e805300aa053403a807d00ae003c23d84550a9a03041198803020a1d74076817f03d61adc176814f048e0464062c973055e25c2060c05500ae014c0a683d7056a1cac11e8363133a26941f08108808b00a4003803500fa015c029800b016a0324057810507ae0112026c035005201f43ae8102806b014c014803500ae01f4006823307ae0724021874303c501060398243021a1a9a01ac035015200d404d8057005201d403e800b001a08cc02983d10d8e02f400180410796050a022c0db0569010618a85e2806b00a4006807504ba014c3df833f0d6e173a018c219075227ea014c035001e001c11680a1005200343a480530062023c1a0855d09a20302018c007001600c42a68041045a00d400780a1005200340228749098a014c026818d010e010c250818b050500c601884550081025e0078007014211a40474079831a0fba026c31d009900a6020803108aa00d4029800b000e15343ae82b300f201fc01481eb09ae0c7404b87870183021c07440978eba001c005854d005207ac26b803500820acc03f831d07de13640228007001e08b43aa875102aa045c0c58530805300d4020875d056601fc20c8029018208b40078007006a1d240a7800b00a61c8c1f78041098a05f428c809702a503063ae82aa812f062c374407f831a0c72022c035000e048411680be80830104339812100620154103875d0572081c0158183028900d6018803500aa0ae403f81830ce901062638206806b00d402980570016010402280b507ae031c15a802f013605641f080ac808b00d418e804180a6003c0c68041001a021c021843f02b50106022805300aa053403f82790eba010411e8241051a00fc49b40458eba0aca01ac455006308b401a8031026a003c0038045014211a2022c031026a003c00382a502ee00d4268810709ae015c159831d07de030404b811f0016001c3a5827d008a02ba060c031026a003c00382a5056601fc01a84cb02ee13740a98422806b00d4018813500a603043fb812b001a13bc06340c1806a00c40bb805700a601540058007056601fc03c80c1071a135426d82530496041c04a80eb029a09f402080af0086091c04381ad079616340e0825081830acc03c807f006a00c409a8055045a01040608241018a05c421140c583ee282406f40c1845a127c005800707f20154007851b03f207dc0a5817d0f0a135426d851907de0c72056c7a303960422051c0a3105a03e444240a3820203e407b40358016001c1fc817700ae0154007822d0c3a137423c81f8806305dc005800707f2015c02a8479085d00be4cf87e103962692001c95f10b2000c05e80c1005e0634082873f0f220aca017c85912be030400180bd024e0ae421d818b02b200bc1458031006a055c20b812b0e7a13cc10b82230a720d543438676806b2164017803102b2257c00180bd018200d415c818b024e028c09a829f02561cf400682b1015a142c279821f02ba094426e890f0fa6062447840ad8bea03c42b080c48147000c4af8859017a0304017803102b200d415c818b0172049c14e8455001a02a40518413052e128c15180ad079e1d2415ac15d04a201ca056c0110e9202b40db402f90b2257c060802e853f257c0018859017a030415c8135054105660ac8003038105664af800310b202f406082b90316049c3f2829f132205641a682b111f6064c0c489450a8e247a158c41b0a910a7e4af885901820a2c1584159872a23ec0c98189128a247c53e86d3026a1fda0abc95f10b2000c05e81270572062c0ab82b5053d055e05e818102ae056415182b2853f257c05e82b902621f7c14f42b585160aca158c02f12bd0ab611e829104890a7e3ec836512250a7600186250112267201ac00310b2257c04681910066257a001c0030fba00d442c40858bbe0732000c001010900fe000803e804700040114109821218e2058c0010161019e0008066853700042b64299873218e2047c08f0c710a561fd8638851f0f6431c4289862e18e2143c00107390a1622386388507129431c427f88e218e213ec0010e3109ee000836e82df05bc31c42798b0a18e213bc0010cd509d62c0863884e717e431c426b800214ea134c0010a190996000865a84c700045434261893a18e212fc2950c71095600082b484a300042c4414b8002052a127c41d0c7107fe0ff86388493))) (q (q (ReplayFast.packedGroup 6 0xbc01883cf0e56007c04a80c702f613ba00fc01f003a0f6c017815d00620f3c39582e5050e01f40ea8388806300741ed815d0412023418e8034805f007c03e801d07b60704017813700860824295809b011a0ac40548793048e00a426e879d006201243648003014602b2018c01d079204fa017c01d003e00341ed83cf078a00c401787fb00520b42017c01d078a0f6c1e7801f0062003406384ef00a6016c18f802e806300740e0877d00fa024c046834d0fd20ac409f88ff0a8e064c048401f801a00741ed81e300860f3c11c401d8036007412883bd00da00f4020805f0062078c1158043048e007c144806b0489007e00e8251007a017c00d806d077a010400f854f0062078c021808700b2077405589bd0456057429682810306108c09881ef036e100422a405f803a094401e806d077a01e400d81990922164c297802b117208ac25c82470d9220bc07c888680830074128803d00da006c0ff81d7048a090c0208199049e124404d863d051600ac1fb4041803a07fc122801b03ae090c12883bd007a01b421d82cf05a6010c04383a900b2098c0c1842302c215f42d0401f80da0ef403c824f03d21b343a58a03015d00760ae801b003a007c020816d001a015c04981e904ba0b14109405782da175c039404180820072024c17b0a11010618e801f82ba007c0158979006301b40ae801b077a14b4140807d058a14ac00d804c803f01b407385930086026c11580310baa0eac380401d807a191c0ae83390092014400e804100ae034c06a80d7079608444c088b112fe16d429a85590ae2007c04f813c80af0f2c4404041825201ca00ec03d003a0824067809b008101261e783c309ca16d429a8571013602c2020c72b01a1006e01d84d300c2011c007800703fe006c044818d00ea015c024801904c6173405084ef07ae0b6c11f81f508660102024c05709a6018426884d5008e001c0ff801b0112063403a838d072e012419180f506ce085405480e3019e04a4193849f00861b7c052847305fa01040d2878b00be076403f81fb012201bc0b984c1075204941ac407f8112063403a889f00fe18cc0c7817280ff11cc0c680751136225c44a889907ba1bc202bc4d300c2134426a8047001e001c03a805700b6095413280a1071a10fc1b3804880c301fc26884d50076134c044807505720054030868d041900fe236803f0c6e048c31a860b02ee059c10c853309ee15cc17a862b01fa0a2c07d84ff0416173a01fc46d08d618dc31a8167011e073c20686010b060e84113809b007e02dc3128051005902de1d383b304b2173a01fc63502ce04840b8803b0bda189427f803f0676068446f408f82ee18d40d3812f0332134405b801b007617b4047862502d2173a05bc12f02ee069c0cc84d3045218cc1478403016b01c431240b180a20822019c7b9018a244200ac033002902be13e8014812b137c00a409381720052046c0bd002902260c8801480fb062c00a407b8226005203ac08d002901ae1d581cf0f990136028800d046614b41178321008600a42ee4045802a014400682cd0aad00ee091803b045618cc2f6803707b6014401d8543008604841e28163079e23844a5817103fe070201dc1230bda058c30185ce804f092c107401b89aa13440fb815f03e229b40584015802a069c00d831d12be0c5431940258272045200dc1a1002b006c00a80c1004a02244b14025804a0fa41414025807603044af803b0036013401381ab140a149401280290021009e4b0895f007623a41578957037e063401d895f009a198c39f8027121500ee00d8015824200540df811b02e218d40b388d7024600de10285ec802b006c09080148043003412e401b806e008403e801a806f008413186e88043011401d826304ca01ec13d830d004200dc09d84930436041c085827702360ffa01bc00112a1008601d807b008a0994131830d04f608fc01b823b00fa00840e281c700d60cd403a8093016e025409480b50dc605e400580af05a60b3432c8643067a199c11e874c815f067c0f684d304861bb40d940938076098c132823f038a071c035807b061a09ec01b823b00fa024c28a810b0082124c09d4093808a00ec0e182490076070c01b823b04c609ec132823f038a071c035821d0222024a03ac1e7009101ae0cd81ad031a09cc0bf8486807700540c6804500d60b4c01d80750ac60fd203ac18d00ea008412d804880d700ec03e877a807700ec0df801480770094022811b059a05d401d84d109aa06341c68075008a046c21d8049041613fc035403b804a011408d8175029e0b34169803b015e096c05d84d709b6074a05dc04505a60b341fa80af820e124424b8045023610ec035403b8076011601b80450d1a02bc060818d037e09fc0bf85630356051c0298057035a0fb2057c06102921ff4083819f091e1ed422a4045809a257c1348037008a02bc22a841b00fa14c2057c1bf017501f603e81f7015e03240bb8261020e0afc17b40c980fa02bc0fb818103fa1b3c00382f7017e067c49788e912a2064c0b387cb048a031608d868c815f098c1328a2480fb07dc244817704c2041c26884d50c2a057a035c7cd0c690116022896080c30994057403782ee06f40978107031a030200dc90b0d321f2a00ac0c100d624bc062895f0bae14142e8896308ee259c1a381e10036) (ReplayFast.packedGroup 5 0x24d411d801a803f12b400dc04f131100661428177034206340ae822d00320954125801b011a007c03c81970b5609642e3401f89ae0efc0654013850a05dc090801b00960234246847308d2007c0f7801311e604444c440138242057411b8235049a004c3d585c2803f0a140bb81210036012c239801f02fe008412a8055036a00e408882f2804317ac479401f800606840c682a10e7620e4501817f001e0fcc0c08055003d006e2a5865e8023000c002818d0342097c14581df050a123c3ca80110036189418085ce8037000c00d8624802306340d0825f03be135c39d828502ee11cc008846d0329006e14581a1044a1472002c003003613fc3198123004218d400280dd0bda16e4000826e800b048c233816f0f2a094c0a0849b04621b64002860a8043000c27f87cc803718cc0018625024600942e7401588ce018a008c00309fe0f6c1d880030cce0a54311400d88ea09aa005c6250007006c001800d02ee002a006c00d08e60504001803d00da008c2c9802b135d0036011800d00a20234010400d801a000c028831d05710036001816d05b6008c0b6800d03c60a4c12e852f00520054008805b04aa0394032800302da006c0cc805b0926009c00a4011802205b400d80030332124c00a85d1004f009c01d4011804605b400681e30526097429781ff0052005404580110ba20c8c363822d012d00a60018029039200b40b682d905261c1c16d402d805207240ce8023005a00bc018805103c500c60ea8724805f008c0ed81d504e900b6001802e8053000c014805d005e000c0b682da805300b4014402f80a20ae2016c015049600ea014c01b002a000c2de84930015008e001801b0922002e02881988007000c0228022800701ec006807d002a1314001803b0496011c003800b017e06942a0835103620804167822d00320212001c07b001a00a400d8003009a1824017400380f60034014803b002a00b404d831d0c660c54001402f80f6003401484550076005400d802d0152100c03e822f0daa1d942c58069022e0732014c015098a006c01d862f014d008e028800d011a0b440f480290ff5007618381ac802b007400a802307b60f3c021821502c9008e00a816d001a006c0eb81ff003a057401880430412078c04d828b005e0914121802307ed00c600a801b03ae07fc00e815d005e091412184310af2271c01f8702805f05b400683db0e5600bc16281e90126015a017c72b001a006c0cc802f092200ac0f1401580a2005200fc93511e6061c48840158036003400f81990922097400a801b003e0664006849103c6007401581c1134d00be1a18982803f003400e83db02ba)) (q (ReplayFast.packedGroup 4 0x230a009c00f0a16092c033817e801b003431a4011802600442e74013800617b40b18625013a089c29c80b3024608140dd4011824600dc00b846d02461a9400583b10bda099c12682df0372101c399400d80060034312400f81120012006c43d0815001e08d8005800618940388005001a18cc1428177000e102c31b4005800600140b081230bda081428b860b0c4a20fc27683b10b9e0e841268221042e06e2006c003000a058409186250c6a0ec400a863708da1444305824b010201dc41f80e90b9d001e20481fa800b000c0028007081207ec0bb8285016a18ca003c003000a189431a800703ca11cc31b8141034e09240ca8a0300e20ec40668632800f000c31a8625052a01c4319400580260004009825700220014142849302ee06840068697027606140d1800f000e0064350845d02a100660d081d1047e158c03c4007800606840968007035e0c1c36380830205001e1428177034206340d6817f06360fd43b282fb000d003e08281e70132038400e400d80220014142817703420484003808d00960c2c006400780061a840c08007001e0aa4077400d80060044090808d009600340fb87ab04e218941758482801b000c090800d0c4a0274427884d030e2142006c29b0019004e0088005050a05dc009801911e6059c00f8911030e) (q (ReplayFast.packedGroup 2 0x13fa000c1230022004c006800f000a10ec2338007085211b42e7825303e60054000815d0c161a9400485110406064c3568161030e00cc2b140158006003c31284670532142c31981a9062a030a009c00500f60044214800d08ce11b400b8473002a004c319401788da000406c860a802b000c312813906c6) (ReplayFast.packedGroup 1 0x18005026a000431b40038c6a002c002843b0522133c2da807b000e0e8c0018079078600fc2704007800a10ec3e640038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17071 : (runProg 6 (evenMask 217) (s17071,get4 s17071 0) p17071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h35 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u20 := (R (R (R (R (R Z5099 u27 27) u56 56) u84 84) u91 91) u120 120)
  have u38 := (R (R (R (R (R Z5461 u27 27) u56 56) u91 91) u102 102) u120 120)
  have u43 := (R (R (R (R (R Z5478 u27 27) u56 56) u91 91) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5503 u27 27) u56 56) u91 91) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120) u127 127)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17071 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z6928,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1175 71),(R u121 Z2542 121),(R (R Z5418 u27 27) u91 91)⟩,⟨⟨(R Z386 u80 80),Z7367,(R Z386 u80 80),(R Z386 u80 80)⟩,(R u65 Z1692 65),(R u57 Z2946 57),(R (R Z5866 u56 56) u120 120)⟩,⟨⟨(R Z677 u30 30),Z7564,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u7 Z1993 7),Z3373,(R (R (R Z6324 u35 35) u80 80) u99 99)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z7791,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R u76 Z2287 76),Z3782,Z6712⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6990,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2608,(R (R Z5467 u27 27) u91 91)⟩,⟨⟨(R u76 Z467 76),(R Z7439 u80 80),(R u76 Z467 76),(R u76 Z467 76)⟩,(R Z1759 u102 102),(R u121 Z2964 121),Z6032⟩,⟨⟨(R u7 Z720 7),Z7625,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z2079 u102 102) u120 120),Z3471,Z6408⟩,⟨⟨(R Z1044 u5 5),(R (R Z7825 u35 35) u99 99),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2346,Z3868,(R Z6785 u80 80)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z7068 u80 80),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1496,(R u20 Z2676 20),Z5549⟩,⟨⟨(R u76 Z588 76),(R Z7484 u80 80),(R u76 Z588 76),(R u76 Z588 76)⟩,Z1838,Z3123,Z6120⟩,⟨⟨Z782,(R (R Z7716 u35 35) u99 99),Z782,Z782⟩,(R Z2159 u58 58),Z3593,Z6500⟩,⟨Z1108,(R u126 Z2393 126),Z4931,(R Z6829 u28 28)⟩⟩,⟨⟨⟨Z334,(R (R Z7220 u35 35) u99 99),Z334,Z334⟩,(R (R Z1601 u91 91) u127 127),(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R Z5705 u56 56) u120 120)⟩,⟨⟨Z628,Z7519,Z628,Z628⟩,(R u53 (R u38 Z1879 38) 53),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6248⟩,⟨⟨Z864,(R (R (R Z7750 u28 28) u35 35) u99 99),Z864,Z864⟩,Z2242,Z3713,Z6624⟩,⟨(R u7 Z1139 7),Z2463,Z5036,(R (R Z6866 u35 35) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6938 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1210,Z2560,(R (R Z5426 u27 27) u91 91)⟩,⟨⟨(R u65 Z415 65),Z7392,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1706 u99 99),(R u121 Z2950 121),(R Z5972 u80 80)⟩,⟨⟨(R Z699 u80 80),Z7586,(R Z699 u80 80),(R Z699 u80 80)⟩,(R u71 Z2013 71),Z3384,(R Z6348 u80 80)⟩,⟨⟨(R u20 Z973 20),Z7796,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2310,Z3806,Z6717⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7014,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u76 Z1439 76),Z2613,(R (R Z5482 u27 27) u91 91)⟩,⟨⟨(R u76 Z479 76),(R (R Z7450 u28 28) u80 80),(R u76 Z479 76),(R u76 Z479 76)⟩,(R Z1763 u102 102),(R u121 Z3046 121),Z6048⟩,⟨⟨(R u71 Z742 71),Z7641,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u57 (R u43 Z2086 43) 57),Z3519,Z6428⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R (R Z7829 u35 35) u99 99),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u62 (R u38 Z2356 38) 62),Z3876,Z6795⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z7078 u80 80),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u126 Z1530 126),(R Z2687 u56 56),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z7491 u28 28),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,Z1858,(R u126 Z3195 126),Z6148⟩,⟨⟨(R u1 Z817 1),Z7726,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2167,Z3615,Z6524⟩,⟨Z1119,(R u63 (R u43 Z2407 43) 63),(R (R Z4958 u27 27) u91 91),Z6838⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z7258 u35 35) u99 99),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1605 u91 91) u127 127),(R (R (R Z2821 u102 102) u117 117) u120 120),(R (R Z5776 u56 56) u120 120)⟩,⟨⟨Z635,(R (R (R Z7524 u28 28) u35 35) u99 99),Z635,Z635⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R u126 Z3303 126),Z6264⟩,⟨⟨(R u26 Z882 26),(R Z7763 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u43 Z2247 43),Z3733,(R (R Z6644 u35 35) u99 99)⟩,⟨(R u7 Z1146 7),Z2482,(R (R Z5209 u27 27) u91 91),Z6878⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6944 u80 80),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1231 u84 84) u120 120),(R (R Z2585 u54 54) u58 58),(R (R Z5435 u27 27) u91 91)⟩,⟨⟨(R u65 Z424 65),(R Z7409 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u38 Z1729 38),(R u121 Z2956 121),Z5988⟩,⟨⟨Z703,Z7603,Z703,Z703⟩,(R Z2024 u99 99),Z3413,(R Z6364 u28 28)⟩,⟨⟨(R u20 Z980 20),Z7808,(R u20 Z980 20),(R u20 Z980 20)⟩,(R Z2319 u61 61),Z3835,Z6729⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7031,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1469 u30 30) u61 61),Z2661,(R (R Z5489 u27 27) u91 91)⟩,⟨⟨Z493,(R Z7458 u80 80),Z493,Z493⟩,Z1830,Z3106,(R Z6064 u28 28)⟩,⟨⟨(R u71 Z749 71),(R Z7693 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u121 Z2117 121),Z3550,Z6452⟩,⟨⟨Z1077,Z7842,Z1077,Z1077⟩,(R u62 (R u38 Z2365 38) 62),Z3880,Z6804⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7126,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u126 Z1542 126),Z2706,(R (R Z5640 u56 56) u120 120)⟩,⟨⟨Z606,Z7500,Z606,Z606⟩,Z1862,(R u126 Z3201 126),Z6200⟩,⟨⟨(R u65 Z845 65),(R (R (R Z7734 u28 28) u35 35) u99 99),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2183,Z3675,(R Z6548 u28 28)⟩,⟨Z1125,(R Z2449 u107 107),Z4971,(R (R Z6849 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z7277 u35 35) u99 99),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u63 (R u53 Z2839 53) 63),(R (R Z5820 u56 56) u120 120)⟩,⟨⟨(R Z650 u69 69),Z7534,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u38 Z1928 38),Z3320,Z6284⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7769 u35 35) u99 99),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2279,Z3739,Z6660⟩,⟨(R u71 Z1161 71),(R Z2504 u80 80),Z5227,Z6892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6969,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 (R u26 Z1242 26) 57),Z2599,(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨Z436,(R Z7420 u80 80),Z436,Z436⟩,Z1752,(R u121 Z2960 121),Z6008⟩,⟨⟨(R u7 Z710 7),(R (R Z7614 u35 35) u99 99),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2061,Z3443,Z6384⟩,⟨⟨(R u20 Z989 20),(R (R Z7821 u35 35) u99 99),(R u20 Z989 20),(R u20 Z989 20)⟩,Z2334,Z3859,(R (R Z6772 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z7061 u35 35) u99 99),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1484,(R Z2665 u99 99),(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u76 Z575 76),(R (R (R Z7472 u35 35) u80 80) u99 99),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1834,Z3118,Z6084⟩,⟨⟨Z774,Z7710,Z774,Z774⟩,Z2136,Z3568,Z6476⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z7849,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u126 Z2380 126),Z3886,Z6809⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z7153 u35 35) u99 99),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u63 Z1557 63),(R u53 Z2731 53),(R (R Z5684 u56 56) u120 120)⟩,⟨⟨(R Z620 u5 5),Z7513,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1868 u99 99),(R u126 Z3208 126),Z6224⟩,⟨⟨(R u65 Z853 65),(R Z7745 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2188,Z3691,Z6592⟩,⟨Z1129,(R (R Z2453 u107 107) u127 127),Z4985,Z6858⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z7302 u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1655 u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5844 u56 56) u120 120)⟩,⟨⟨Z654,Z7544,Z654,Z654⟩,Z1977,Z3341,(R Z6304 u80 80)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z7780 u35 35) u99 99),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u76 Z2283 76),Z3775,Z6680⟩,⟨(R u71 Z1169 71),(R u57 (R u53 Z2512 53) 57),(R (R Z5300 u56 56) u120 120),Z6918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6930,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1182,(R u121 Z2547 121),(R (R Z5423 u27 27) u91 91)⟩,⟨⟨Z387,(R (R Z7378 u35 35) u99 99),Z387,Z387⟩,(R u65 Z1694 65),(R u57 Z2947 57),Z5956⟩,⟨⟨Z683,Z7566,Z683,Z683⟩,(R u7 Z1997 7),Z3375,(R Z6328 u80 80)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z7792,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R u76 Z2288 76),Z3783,Z6713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z6994 u28 28) u35 35) u99 99),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2610,(R (R Z5468 u27 27) u91 91)⟩,⟨⟨(R u76 Z470 76),(R Z7442 u80 80),(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1760 u102 102),(R u126 (R u121 Z2992 121) 126),Z6036⟩,⟨⟨(R u7 Z722 7),Z7627,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z2080 u102 102) u120 120),Z3472,(R Z6412 u28 28)⟩,⟨⟨Z1051,(R (R Z7826 u35 35) u99 99),Z1051,Z1051⟩,Z2348,Z3873,(R (R (R Z6786 u35 35) u80 80) u99 99)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7073 u80 80),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1497,(R u20 Z2681 20),Z5559⟩,⟨⟨(R u76 Z592 76),(R Z7485 u80 80),(R u76 Z592 76),(R u76 Z592 76)⟩,Z1855,(R u126 (R u121 Z3156 121) 126),Z6124⟩,⟨⟨(R Z783 u12 12),Z7718,(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z2161 u58 58),Z3596,(R (R Z6508 u35 35) u99 99)⟩,⟨Z1114,Z2401,(R (R Z4934 u56 56) u120 120),Z6830⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z7241 u35 35) u99 99),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1602 u91 91) u127 127),(R (R (R u53 Z2743 53) u54 54) u61 61),Z5762⟩,⟨⟨Z629,Z7520,Z629,Z629⟩,(R u53 Z1885 53),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6252⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R (R Z7751 u28 28) u35 35) u99 99),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u43 Z2243 43),Z3715,(R (R Z6632 u35 35) u99 99)⟩,⟨(R u7 Z1141 7),Z2472,(R (R Z5039 u56 56) u120 120),(R (R Z6867 u35 35) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z6939 u35 35) u80 80) u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1222,(R (R Z2581 u54 54) u58 58),(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u65 Z418 65),(R Z7398 u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1712,(R u121 Z2953 121),Z5976⟩,⟨⟨(R Z700 u80 80),(R (R (R Z7590 u28 28) u35 35) u99 99),(R Z700 u80 80),(R Z700 u80 80)⟩,(R u71 Z2018 71),Z3385,Z6352⟩,⟨⟨(R u20 Z974 20),(R (R Z7798 u35 35) u99 99),(R u20 Z974 20),(R u20 Z974 20)⟩,Z2313,Z3823,Z6718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7017 u35 35) u99 99),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),Z2620,(R (R Z5483 u27 27) u91 91)⟩,⟨⟨(R u76 Z481 76),(R (R (R Z7454 u35 35) u80 80) u99 99),(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1764 u102 102),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6052⟩,⟨⟨(R u71 Z745 71),Z7656,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u57 Z2089 57),Z3531,Z6432⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z7830 u35 35) u99 99),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u62 Z2358 62),Z3877,(R Z6796 u28 28)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z7080 u80 80),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u126 Z1535 126),Z2694,Z5625⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z7494 u35 35) u99 99),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,Z1859,(R u126 Z3197 126),Z6168⟩,⟨⟨(R u1 Z823 1),Z7727,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2169,Z3616,Z6532⟩,⟨Z1121,(R u63 (R u43 Z2413 43) 63),(R (R Z4960 u27 27) u91 91),(R (R (R Z6841 u28 28) u35 35) u99 99)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z7261,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1606,Z2825,Z5777⟩,⟨⟨(R Z646 u69 69),(R Z7528 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R u126 Z3306 126),(R (R Z6268 u35 35) u99 99)⟩,⟨⟨Z897,(R Z7765 u28 28),Z897,Z897⟩,(R u43 Z2248 43),Z3735,(R (R Z6648 u35 35) u99 99)⟩,⟨(R u7 Z1148 7),Z2501,(R (R Z5216 u27 27) u91 91),Z6879⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6952 u35 35) u99 99),Z35,Z35⟩,(R (R Z1233 u84 84) u120 120),Z2589,(R (R Z5436 u27 27) u91 91)⟩,⟨⟨(R u65 Z427 65),(R Z7412 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1740,(R u121 Z2957 121),(R Z5992 u28 28)⟩,⟨⟨(R Z704 u80 80),Z7607,(R Z704 u80 80),(R Z704 u80 80)⟩,Z2030,Z3422,Z6368⟩,⟨⟨(R u20 Z982 20),Z7817,(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2320 u61 61),Z3841,Z6732⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7036,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1470 u30 30) u61 61),(R Z2662 u99 99),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z7459 u80 80),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,Z1831,Z3115,Z6068⟩,⟨⟨(R u71 Z751 71),(R Z7695 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u121 Z2119 121),Z3563,Z6460⟩,⟨⟨Z1079,Z7843,Z1079,Z1079⟩,(R u62 Z2367 62),Z3881,Z6805⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7128 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u126 Z1546 126),(R (R Z2714 u84 84) u120 120),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨Z609,(R (R Z7505 u35 35) u99 99),Z609,Z609⟩,Z1863,(R u126 Z3202 126),(R (R Z6208 u35 35) u99 99)⟩,⟨⟨(R u65 Z847 65),(R Z7737 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2185,Z3677,(R (R Z6576 u35 35) u99 99)⟩,⟨Z1126,(R (R Z2450 u107 107) u127 127),Z4973,Z6851⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7293 u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1637,(R (R (R Z2872 u117 117) u120 120) u127 127),Z5821⟩,⟨⟨(R Z651 u69 69),Z7537,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u38 Z1931 38),Z3324,Z6292⟩,⟨⟨(R Z913 u84 84),(R (R Z7777 u35 35) u99 99),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2280,Z3759,Z6664⟩,⟨(R u71 Z1163 71),(R Z2505 u80 80),Z5241,(R (R Z6894 u35 35) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6975 u35 35) u99 99),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1279 121),Z2602,(R (R (R (R Z5451 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨Z440,(R Z7422 u80 80),Z440,Z440⟩,Z1753,(R u121 Z2961 121),Z6012⟩,⟨⟨(R u7 Z713 7),(R (R Z7615 u35 35) u99 99),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2074,Z3455,Z6392⟩,⟨⟨Z1023,(R (R Z7822 u35 35) u99 99),Z1023,Z1023⟩,Z2342,Z3860,(R Z6779 u80 80)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z7063,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1487,Z2666,Z5513⟩,⟨⟨(R u76 Z580 76),(R Z7479 u80 80),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1835,Z3119,Z6092⟩,⟨⟨(R Z779 u12 12),(R (R Z7713 u35 35) u99 99),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2149,Z3569,Z6484⟩,⟨(R (R Z1102 u30 30) u54 54),(R u126 Z2384 126),(R (R Z4922 u27 27) u91 91),(R (R Z6811 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z7154 u35 35) u99 99),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u63 Z1568 63),(R u53 Z2735 53),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨(R Z621 u5 5),(R (R Z7515 u35 35) u99 99),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1869 u99 99),(R u126 Z3209 126),Z6232⟩,⟨⟨(R u65 Z854 65),(R Z7747 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u43 Z2196 43),Z3707,Z6600⟩,⟨(R u7 Z1132 7),Z2454,(R (R Z4988 u56 56) u120 120),Z6861⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z7303 u80 80),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1656 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z5850 u56 56) u120 120)⟩,⟨⟨Z656,Z7557,Z656,Z656⟩,(R u7 Z1981 7),Z3351,(R Z6308 u80 80)⟩,⟨⟨Z917,Z7783,Z917,Z917⟩,(R u76 Z2284 76),Z3776,Z6688⟩,⟨(R u71 Z1171 71),(R u57 (R u53 Z2518 53) 57),Z5301,Z6923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6932 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z1193 20),(R u121 Z2548 121),(R (R Z5424 u27 27) u91 91)⟩,⟨⟨(R u1 Z389 1),(R (R Z7379 u35 35) u99 99),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1695 65),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z5964⟩,⟨⟨Z687,(R Z7578 u28 28),Z687,Z687⟩,(R u71 Z2007 71),Z3376,(R Z6332 u80 80)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z7793,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2295,Z3795,Z6715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6998 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2611,(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨Z473,(R (R (R (R Z7446 u28 28) u35 35) u80 80) u99 99),Z473,Z473⟩,(R Z1761 u102 102),(R u126 (R u121 Z2996 121) 126),Z6040⟩,⟨⟨(R u7 Z723 7),Z7632,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z2082 u102 102) u120 120),Z3501,Z6416⟩,⟨⟨Z1054,(R (R Z7827 u35 35) u99 99),Z1054,Z1054⟩,(R u62 Z2351 62),Z3874,(R Z6791 u80 80)⟩⟩,⟨⟨⟨Z290,(R (R (R Z7075 u35 35) u80 80) u99 99),Z290,Z290⟩,Z1498,(R u20 Z2682 20),(R (R Z5563 u56 56) u120 120)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z7486 u80 80),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,Z1856,(R u126 (R u121 Z3157 121) 126),Z6136⟩,⟨⟨(R Z784 u12 12),Z7723,(R Z784 u12 12),(R Z784 u12 12)⟩,Z2164,Z3609,Z6512⟩,⟨Z1116,(R u43 Z2402 43),(R (R Z4952 u27 27) u91 91),(R (R Z6832 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7243,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1603 u127 127),(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5765 u56 56) u120 120)⟩,⟨⟨Z631,Z7521,Z631,Z631⟩,(R (R Z1919 u69 69) u102 102),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z6256 u28 28)⟩,⟨⟨(R u20 Z877 20),(R (R (R Z7752 u28 28) u35 35) u99 99),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u43 Z2244 43),Z3716,(R (R Z6636 u35 35) u99 99)⟩,⟨(R u7 Z1143 7),(R Z2475 u64 64),(R (R Z5054 u56 56) u120 120),Z6874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6941 u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1229 u84 84),(R (R Z2582 u54 54) u58 58),(R (R Z5429 u27 27) u91 91)⟩,⟨⟨(R u65 Z421 65),(R Z7400 u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u38 Z1723 38),(R u121 Z2954 121),Z5980⟩,⟨⟨(R Z701 u80 80),(R Z7595 u28 28),(R Z701 u80 80),(R Z701 u80 80)⟩,(R u71 Z2019 71),Z3386,Z6356⟩,⟨⟨(R u20 Z976 20),(R (R Z7799 u35 35) u99 99),(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2316 u61 61),Z3830,Z6720⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7018 u35 35) u99 99),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1459,Z2646,(R (R (R (R Z5485 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨Z484,(R Z7456 u80 80),Z484,Z484⟩,Z1818,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6056⟩,⟨⟨(R u71 Z746 71),(R (R Z7669 u35 35) u99 99),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u57 (R u43 Z2095 43) 57),Z3534,Z6440⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R (R Z7831 u35 35) u99 99),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u62 Z2360 62),Z3878,Z6797⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7093,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u126 Z1536 126),Z2695,(R (R Z5629 u56 56) u120 120)⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z7496,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,Z1860,(R u126 Z3198 126),Z6188⟩,⟨⟨(R u65 Z840 65),Z7732,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2171,Z3619,(R Z6536 u28 28)⟩,⟨Z1123,Z2429,(R (R Z4961 u27 27) u91 91),(R Z6846 u28 28)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z7262,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1614,(R u63 (R u53 Z2836 53) 63),(R (R Z5780 u56 56) u120 120)⟩,⟨⟨(R Z647 u69 69),(R Z7529 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1923 u69 69) u117 117),Z3318,Z6272⟩,⟨⟨Z909,(R Z7767 u28 28),Z909,Z909⟩,Z2253,Z3737,(R (R Z6652 u35 35) u99 99)⟩,⟨(R u7 Z1149 7),(R Z2502 u80 80),(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120),Z6883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6957,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1234 u84 84) u120 120),Z2596,(R (R Z5437 u27 27) u91 91)⟩,⟨⟨(R u65 Z428 65),(R Z7418 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1741,(R u121 Z2958 121),Z5996⟩,⟨⟨Z705,(R (R Z7612 u35 35) u99 99),Z705,Z705⟩,(R u38 Z2041 38),Z3425,(R (R Z6376 u35 35) u99 99)⟩,⟨⟨(R u20 Z983 20),(R (R Z7819 u35 35) u99 99),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2325,Z3854,(R Z6733 u80 80)⟩⟩,⟨⟨⟨Z141,Z7054,Z141,Z141⟩,Z1475,(R Z2663 u99 99),(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z7466 u80 80),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,Z1832,Z3116,(R (R Z6076 u35 35) u99 99)⟩,⟨⟨(R Z754 u80 80),Z7703,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u121 Z2128 121),Z3564,(R (R Z6468 u35 35) u99 99)⟩,⟨⟨Z1082,Z7844,Z1082,Z1082⟩,(R u62 (R u38 Z2368 38) 62),Z3882,Z6807⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7134 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1547 u90 90),(R (R Z2715 u84 84) u120 120),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨Z615,Z7510,Z615,Z615⟩,(R Z1865 u99 99),(R u126 Z3203 126),Z6212⟩,⟨⟨(R u65 Z849 65),(R Z7738 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2186,Z3679,Z6580⟩,⟨Z1127,(R Z2451 u127 127),(R (R Z4976 u56 56) u120 120),Z6854⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7298 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1653 u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5829 u56 56) u120 120)⟩,⟨⟨Z652,(R (R Z7539 u35 35) u99 99),Z652,Z652⟩,(R (R u38 Z1945 38) u54 54),Z3326,(R Z6296 u80 80)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z7778 u35 35) u99 99),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u76 Z2281 76),Z3762,Z6668⟩,⟨(R u71 Z1165 71),(R Z2506 u80 80),Z5292,Z6897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6980,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1280 121),Z2605,(R (R Z5465 u27 27) u91 91)⟩,⟨⟨(R u26 Z459 26),(R Z7436 u80 80),(R u26 Z459 26),(R u26 Z459 26)⟩,Z1754,(R u121 Z2962 121),Z6020⟩,⟨⟨(R u7 Z714 7),(R (R Z7616 u35 35) u99 99),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z2077 u102 102) u120 120),Z3469,Z6400⟩,⟨⟨(R u53 Z1032 53),(R (R Z7823 u35 35) u99 99),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2344,Z3861,(R Z6780 u80 80)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z7064,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1490,(R u20 Z2670 20),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨(R u76 Z586 76),(R Z7481 u80 80),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1836,Z3120,Z6108⟩,⟨⟨(R Z780 u12 12),(R (R Z7714 u35 35) u99 99),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2151,Z3570,Z6488⟩,⟨Z1103,(R u126 Z2386 126),Z4927,Z6816⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7191 u80 80),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1574 u27 27),(R u53 Z2738 53),Z5696⟩,⟨⟨(R Z623 u5 5),Z7517,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1870,(R u126 Z3210 126),(R Z6236 u80 80)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z7748 u28 28) u35 35) u99 99),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R u43 (R Z2210 u35 35) 43) u59 59),Z3708,(R (R Z6604 u35 35) u99 99)⟩,⟨(R u7 Z1135 7),Z2459,(R (R Z5018 u56 56) u120 120),(R (R Z6864 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z7305 u80 80),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1657 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z5854 u56 56) u120 120)⟩,⟨⟨Z657,Z7559,Z657,Z657⟩,(R u7 Z1987 7),Z3353,(R (R Z6312 u28 28) u80 80)⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z7787,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,Z2285,Z3778,Z6692⟩,⟨(R u71 Z1172 71),(R u121 Z2535 121),(R (R Z5304 u56 56) u120 120),(R (R Z6925 u35 35) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6937 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1206 u56 56),(R Z2556 u117 117),(R (R Z5425 u27 27) u91 91)⟩,⟨⟨(R u1 Z398 1),(R (R Z7381 u35 35) u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1703 65),(R u121 Z2949 121),Z5968⟩,⟨⟨Z696,(R (R Z7581 u35 35) u99 99),Z696,Z696⟩,(R u71 Z2012 71),Z3382,(R Z6340 u80 80)⟩,⟨⟨(R u20 Z971 20),Z7794,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2304,Z3801,(R Z6716 u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7009 u35 35) u99 99),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2612,(R (R Z5481 u27 27) u91 91)⟩,⟨⟨(R u76 Z477 76),(R (R Z7449 u28 28) u80 80),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1762,(R u126 (R u121 Z2997 121) 126),(R Z6044 u80 80)⟩,⟨⟨(R u7 Z725 7),(R (R Z7636 u35 35) u99 99),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2083,Z3503,(R (R Z6424 u35 35) u99 99)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R (R Z7828 u35 35) u99 99),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u62 Z2354 62),Z3875,Z6793⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7077 u80 80),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1499,(R u20 Z2686 20),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z7490,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,Z1857,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),(R (R Z6144 u35 35) u99 99)⟩,⟨⟨Z811,Z7724,Z811,Z811⟩,Z2166,Z3610,Z6516⟩,⟨Z1118,(R u63 Z2404 63),(R (R Z4953 u27 27) u91 91),Z6837⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7256 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1604 u91 91) u127 127),(R u126 Z2816 126),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨Z632,(R Z7522 u28 28),Z632,Z632⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R u126 Z3302 126),Z6260⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R (R Z7753 u28 28) u35 35) u99 99),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u43 Z2245 43),Z3722,(R (R Z6640 u35 35) u99 99)⟩,⟨(R u7 Z1145 7),(R Z2477 u64 64),(R (R Z5208 u27 27) u91 91),Z6876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6942 u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1230 u84 84) u120 120),(R Z2584 u58 58),(R (R Z5433 u27 27) u91 91)⟩,⟨⟨(R u65 Z422 65),(R Z7403 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u38 Z1724 38),(R u121 Z2955 121),Z5984⟩,⟨⟨(R Z702 u80 80),Z7600,(R Z702 u80 80),(R Z702 u80 80)⟩,(R u71 Z2023 71),Z3388,Z6360⟩,⟨⟨(R u20 Z977 20),(R (R Z7801 u35 35) u99 99),(R u20 Z977 20),(R u20 Z977 20)⟩,(R Z2318 u61 61),Z3833,(R (R Z6724 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7020 u35 35) u99 99),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1461,(R Z2660 u99 99),(R (R Z5486 u27 27) u91 91)⟩,⟨⟨(R Z491 u90 90),(R Z7457 u80 80),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1829,Z3105,Z6060⟩,⟨⟨(R u71 Z748 71),(R (R (R Z7690 u28 28) u35 35) u99 99),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u121 Z2115 121),Z3548,Z6448⟩,⟨⟨Z1076,(R (R Z7832 u35 35) u99 99),Z1076,Z1076⟩,(R u62 (R u38 Z2362 38) 62),Z3879,(R (R Z6799 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7105,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u126 Z1541 126),Z2700,(R (R Z5635 u56 56) u120 120)⟩,⟨⟨Z599,Z7499,Z599,Z599⟩,Z1861,(R u126 Z3199 126),Z6192⟩,⟨⟨(R u65 Z843 65),(R Z7733 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2180,Z3620,(R (R (R Z6544 u28 28) u35 35) u99 99)⟩,⟨Z1124,(R (R Z2448 u107 107) u127 127),(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120),(R Z6847 u28 28)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z7276 u35 35) u99 99),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u53 Z2837 53),(R (R Z5786 u56 56) u120 120)⟩,⟨⟨(R Z649 u69 69),(R Z7530 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u38 Z1925 38),Z3319,Z6276⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7768 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2254,Z3738,Z6656⟩,⟨(R u71 Z1158 71),(R Z2503 u80 80),Z5222,Z6887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6960,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1235,Z2598,(R (R Z5438 u27 27) u91 91)⟩,⟨⟨(R u65 Z431 65),(R Z7419 u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1746,(R u121 Z2959 121),(R (R Z6004 u35 35) u99 99)⟩,⟨⟨(R u7 Z707 7),(R (R Z7613 u35 35) u99 99),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z2055 u56 56),Z3427,Z6380⟩,⟨⟨(R u20 Z986 20),(R (R Z7820 u35 35) u99 99),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2332,Z3858,(R Z6764 u80 80)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z7059,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,Z1476,(R Z2664 u99 99),(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u76 Z574 76),(R (R (R Z7470 u35 35) u80 80) u99 99),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1833,Z3117,Z6080⟩,⟨⟨Z761,(R (R Z7705 u35 35) u99 99),Z761,Z761⟩,(R Z2131 u107 107),Z3566,Z6472⟩,⟨⟨Z1088,Z7846,Z1088,Z1088⟩,(R u126 Z2377 126),Z3883,(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7136 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1553,(R (R Z2718 u84 84) u120 120),Z5670⟩,⟨⟨Z618,(R Z7512 u28 28),Z618,Z618⟩,(R Z1866 u99 99),(R u126 Z3207 126),Z6216⟩,⟨⟨(R u65 Z851 65),(R (R (R Z7741 u28 28) u35 35) u99 99),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2187,Z3689,Z6584⟩,⟨Z1128,(R (R Z2452 u107 107) u127 127),Z4983,(R (R Z6856 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R (R Z7300 u35 35) u80 80) u99 99),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1654,(R (R Z2874 u117 117) u120 120),(R (R Z5840 u56 56) u120 120)⟩,⟨⟨Z653,Z7541,Z653,Z653⟩,(R (R u38 Z1950 38) u54 54),Z3333,(R Z6300 u80 80)⟩,⟨⟨(R Z915 u90 90),(R (R Z7779 u35 35) u99 99),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2282,Z3763,Z6672⟩,⟨(R u71 Z1167 71),(R u57 Z2509 57),(R (R Z5295 u56 56) u120 120),Z6899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z6985 u35 35) u99 99),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1282 u90 90) u91 91),Z2607,(R (R Z5466 u27 27) u91 91)⟩,⟨⟨(R Z462 u12 12),(R (R (R Z7437 u35 35) u80 80) u99 99),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1758,(R u121 Z2963 121),Z6028⟩,⟨⟨(R u7 Z719 7),Z7623,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2078 u102 102),Z3470,Z6404⟩,⟨⟨(R u53 Z1038 53),(R (R Z7824 u35 35) u99 99),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2345,Z3866,(R Z6782 u80 80)⟩⟩,⟨⟨⟨Z247,Z7066,Z247,Z247⟩,Z1495,(R u20 Z2675 20),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨(R u76 Z587 76),(R Z7483 u80 80),(R u76 Z587 76),(R u76 Z587 76)⟩,Z1837,Z3121,(R Z6112 u80 80)⟩,⟨⟨(R Z781 u12 12),(R (R Z7715 u35 35) u99 99),(R Z781 u12 12),(R Z781 u12 12)⟩,(R Z2157 u58 58),Z3589,Z6492⟩,⟨Z1105,(R u126 Z2390 126),Z4929,Z6817⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7200 u80 80),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1600 u91 91),(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z5699 u56 56) u120 120)⟩,⟨⟨(R Z625 u5 5),Z7518,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u38 Z1876 38),(R u63 Z3231 63),Z6244⟩,⟨⟨Z859,(R (R (R Z7749 u28 28) u35 35) u99 99),Z859,Z859⟩,(R (R u43 Z2212 43) u59 59),Z3710,Z6608⟩,⟨(R u7 Z1137 7),Z2461,(R (R Z5033 u56 56) u120 120),(R (R Z6865 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z7359 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1658 u80 80),(R u57 Z2945 57),(R (R Z5860 u56 56) u120 120)⟩,⟨⟨Z663,Z7561,Z663,Z663⟩,(R u7 Z1992 7),Z3372,(R Z6316 u80 80)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z7788,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u76 Z2286 76),Z3780,Z6708⟩,⟨(R u71 Z1174 71),(R u121 Z2541 121),(R (R Z5310 u56 56) u120 120),Z6927⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17071 ok17071)
