import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s35901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506533) (lf 57349) (lf 57349)) (node (lf 29139809902597) (lf 1116994970222805032) (lf 29139809902597) (lf 29139809902597)) (node (lf 15637995657) (lf 8486484175180238897236) (lf 15637995657) (lf 15637995657)) (node (lf 15906676909) (lf 792708304429301768) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 136348502523944) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686309) (lf 116559775957036) (lf 11879686309) (lf 11879686309)) (node (lf 16040845519) (lf 1130525561388253192) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 7453376395475658784780) (lf 2023543) (lf 2023543))) (node (node (lf 945853788618653843) (lf 1026940568519524363) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 34638307680295) (lf 7822257256844736544822) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101305051) (lf 137999044771866) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 127555698196516) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 102265050841116) (lf 121506572181645) (lf 121506572181645)) (node (lf 860289795624386718) (lf 9150539925943575281722) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603345246266892386) (lf 1103492971191943216) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3424567))) (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 1053958868151468072) (lf 56627600613411) (lf 56627600613411)) (node (lf 120410282221763) (lf 8634103167064992415834) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 7305703361494888349704) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647179) (lf 100059182432267) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 837769590141796404) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 101164466003980) (lf 1745107) (lf 1745107)) (node (lf 141303956299961) (lf 909815090625380374) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10256632915856606773254) (lf 16643981323) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974287311026) (lf 8633995060882726027318) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1576312652513787934) (lf 1130525562998865952) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3162391) (lf 127555698212902) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 8265123215508996046876) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 136351925076026) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777095) (lf 114361558327376) (lf 131407277777095) (lf 131407277777095)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 15704342568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124497688531386380) (lf 136354743648356) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974931) (lf 5682263784414951669772) (lf 974931) (lf 974931))) (node (node (lf 927837191354318982) (lf 918834388602028086) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 35737416622121) (lf 918839882200645684) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832803989) (lf 1130507970007253012) (lf 14832803989) (lf 14832803989)) (node (lf 2056429) (lf 999900282681540634) (lf 2056429) (lf 2056429))) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325107) (lf 8634085132875273601078) (lf 12819325107) (lf 12819325107)) (node (lf 1585320401457315872) (lf 1130517866685792292) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178785) (lf 127556637884486) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516209168) (lf 136349911810076) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14161633475) (lf 8412724209487914467392) (lf 14161633475) (lf 14161633475)) (node (lf 16712016103) (lf 1130517868967493702) (lf 16712016103) (lf 16712016103)) (lf 3178833))) (node (node (node (lf 1122313) (lf 94567060045864) (lf 1122313) (lf 1122313)) (node (lf 15772016803) (lf 7527109346167288709164) (lf 15772016803) (lf 15772016803)) (node (lf 7449747535) (lf 1103472077786349576) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 7010456379322219577356) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 12482723851) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 1008922871206674484) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 138002265882646) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 1044949473497317408) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 7822239228152575868956) (lf 1286173) (lf 1286173)) (node (lf 35738356211759) (lf 8486367067296275890234) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859683) (lf 1103492970520854566) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 1044957173300052048) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 426024) (lf 2617548835) (lf 2617548835)) (node (lf 15369674885) (lf 116561923440716) (lf 15369674885) (lf 15369674885)) (node (lf 9224444023324234498250) (lf 134705745363024) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3440987)))) (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 1026926274868150312) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077577) (lf 8634085149367948017748) (lf 15638077577) (lf 15638077577)) (node (lf 7449960551) (lf 6493974564656153624584) (lf 7449960551) (lf 7449960551))) (node (node (lf 112710479093893) (lf 94561490010123) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611185293) (lf 8412724198492798189612) (lf 11611185293) (lf 11611185293)) (node (lf 12396644407632502292496) (lf 1130534357481406472) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 8781343814799604269076) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 15033491552) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161687) (lf 8486340043499488362550) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305045) (lf 138004279803930) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 7010555472807673069606) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939724) (lf 8412580074508629049372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926223028256) (lf 9150566947541339553850) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638241507) (lf 134701986283568) (lf 15638241507) (lf 15638241507)) (lf 3440955))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1035947767908483112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 126458467762266) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449976913) (lf 1044931879700398088) (lf 7449976913) (lf 7449976913))) (node (node (lf 647215) (lf 112155286732811) (lf 647215) (lf 647215)) (node (lf 1450159) (lf 1026920777309929524) (lf 1450159) (lf 1450159)) (node (lf 1794259) (lf 1130514566540247052) (lf 1794259) (lf 1794259)) (node (lf 1153058410315284664) (lf 101166210138134) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416458889) (lf 918820090991149084) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 8265096208204882935862) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195679) (lf 1130494776941264932) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293463) (lf 1044949473899970598) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 9150566931048665137180) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545776) (lf 8633995066380284166208) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143526567) (lf 138004682702958) (lf 131407143526567) (lf 131407143526567)) (lf 3211591))) (node (node (node (lf 1155205) (lf 9060024331) (lf 1155205) (lf 1155205)) (node (lf 26940786647049) (lf 918828887084269612) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 16845283350) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007667) (lf 6493920523659648335884) (lf 1007667) (lf 1007667))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 3288473613) (lf 3288473613)) (node (lf 4362477613) (lf 1026926274868150324) (lf 4362477613) (lf 4362477613)) (node (lf 135254830104774) (lf 1130525562193559572) (lf 135254830104774) (lf 135254830104774)) (node (lf 2105581) (lf 6493992592248802672672) (lf 2105581) (lf 2105581))) (node (node (lf 120407194837147) (lf 837755296490618908) (lf 120407194837147) (lf 120407194837147)) (node (lf 9224227824150620029082) (lf 8634103147273783115830) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025212065) (lf 1103512761596231716) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326241) (lf 127558248497246) (lf 3326241) (lf 3326241))) (node (node (lf 15100813471) (lf 1053936877918584872) (lf 15100813471) (lf 15100813471)) (node (lf 1876163) (lf 8634103152771341254720) (lf 1876163) (lf 1876163)) (node (lf 61030211084363) (lf 138004280164422) (lf 61030211084363) (lf 61030211084363)) (lf 3342673))) (node (node (node (lf 1188972292932182022) (lf 100059182333963) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 128654538801314) (lf 8412580083304722071596) (lf 128654538801314) (lf 128654538801314)) (node (lf 6375989319) (lf 1103478674856214536) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 1044923083875680268) (lf 2056371) (lf 2056371))) (node (node (lf 14027071633) (lf 12886007872) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 1008926169741606964) (lf 12550856883) (lf 12550856883)) (node (lf 12765696388194831515674) (lf 16443572246) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 8486322014807327686684) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 7822338323837052616762) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913024067) (lf 1130525563401519142) (lf 6913024067) (lf 6913024067)) (lf 3211569)) (node (node (lf 1351843) (lf 981884780365135912) (lf 1351843) (lf 1351843)) (node (lf 12027736546106338197510) (lf 8634085144969901506636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742797) (lf 134705745477726) (lf 7315742797) (lf 7315742797)) (lf 3244383)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 954875276826345512) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829040083011) (lf 125358553464916) (lf 58829040083011) (lf 58829040083011)) (node (lf 7449927727) (lf 7453223270889304653832) (lf 7449927727) (lf 7449927727))) (node (node (lf 918820095555379332) (lf 954857688062918700) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390243469) (lf 8486529189186280128556) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206733) (lf 1130484879725854732) (lf 15101206733) (lf 15101206733)) (node (lf 16577781943) (lf 828753600833699860) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 15301640199) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091763) (lf 7527136373262611120182) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832803997) (lf 1130500274231050272) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 1044931881713664038) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 7822338307344378200092) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421857) (lf 123157785346106) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003074085041039229092) (lf 127555160989744) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244351))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1026943867054456872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053955576194228418) (lf 8634103170363527299168) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 202317522370640) (lf 127555697967112) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1433745) (lf 125351036878859) (lf 1433745) (lf 1433745)) (node (lf 1433767) (lf 864793387331960884) (lf 1433767) (lf 1433767)) (node (lf 14698569875) (lf 1130525561656688652) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 1071953475719790614) (lf 1007707) (lf 1007707))) (node (node (lf 12349341832) (lf 1026906483658653724) (lf 12349341832) (lf 12349341832)) (node (lf 136352328261814) (lf 116560447045686) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070879) (lf 101166076616740) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 101166881636400) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 9150593952646429409308) (lf 1318945) (lf 1318945)) (node (lf 9445602263833815416992) (lf 8412670166292385923136) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266394310) (lf 1130517868430622782) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663))) (node (node (node (lf 1105927) (lf 819740903148535836) (lf 1105927) (lf 1105927)) (node (lf 1333091880732491784) (lf 1053936877918650412) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 15906513101) (lf 138002266234954) (lf 15906513101) (lf 15906513101)) (node (lf 111830139851395718072385586) (lf 7453151215494289850380) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957257) (lf 12214255627) (lf 5435957257) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 954875276826345524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16510599366) (lf 137999446966294) (lf 16510599366) (lf 16510599366)) (node (lf 2007261) (lf 1044926383752790048) (lf 2007261) (lf 2007261))) (node (node (lf 120407194820755) (lf 981870486713958428) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559213) (lf 9150639002936354357302) (lf 12953559213) (lf 12953559213)) (node (lf 123709890896033) (lf 1130500274633703462) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260711) (lf 999903577189843006) (lf 3260711) (lf 3260711))) (node (node (lf 106113677893777) (lf 102258474123304) (lf 106113677893777) (lf 106113677893777)) (node (lf 1745101) (lf 126456722931776) (lf 1745101) (lf 1745101)) (node (lf 13355992209000642732106) (lf 1130517869235929162) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3490133))) (node (node (node (lf 221195) (lf 112159246352424) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 7822338316140471222316) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1130507969201946632) (lf 14027448519) (lf 14027448519)) (node (lf 9224480056518695862450) (lf 1044926382410612748) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 13690830859) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 1035953265466703924) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 1130493676758532122) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 7305703376888051138596) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305586188) (lf 7084387479601361141788) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691372719) (lf 8633995063081749282874) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789603) (lf 1130534359494672422) (lf 15369789603) (lf 15369789603)) (lf 3375413)) (node (node (lf 12013854883) (lf 1053942375476805672) (lf 12013854883) (lf 12013854883)) (node (lf 1695943) (lf 125358016593996) (lf 1695943) (lf 1695943)) (node (lf 892973) (lf 5460866824533992112136) (lf 892973) (lf 892973)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 13690830888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 8486511200076538052698) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 828753600028393480) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385041) (lf 1026915279751708683) (lf 385041) (lf 385041)) (node (lf 8707709976289488437388) (lf 126455380754476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322190992) (lf 1130493675819008012) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 206716307161204) (lf 855765298966937620) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256632915856606773254) (lf 15435874315) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 7822338321638029361206) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034767) (lf 1103490771094913056) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 909828290939273254) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 8412670146501176623132) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 8634112156672061128762) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 104465953677374) (lf 61029808136231) (lf 61029808136231)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 1117018059967332392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 136354475212896) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 127552476348424) (lf 958563) (lf 958563))) (node (node (lf 1695879) (lf 1105972) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1008908577555300404) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486623764) (lf 1130488178797658132) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056379) (lf 15569977366) (lf 2056379) (lf 2056379))) (node (node (lf 50029725442067) (lf 10469310492) (lf 50029725442067) (lf 50029725442067)) (node (lf 11585104751532957909018) (lf 9150566945342316298294) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690018337) (lf 1130512369127571492) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391773) (lf 1071984266475061296) (lf 3391773) (lf 3391773))) (node (node (lf 10625756950164884652048) (lf 9150611967044938924060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1663171) (lf 8265123235300205346880) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 138004280098878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391821))) (node (node (node (lf 581639) (lf 1035913685262712860) (lf 581639) (lf 581639)) (node (lf 12550774947) (lf 7527091331768779194412) (lf 12550774947) (lf 12550774947)) (node (lf 1695823) (lf 1130484879457419272) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 1044916486805815308) (lf 2007251) (lf 2007251))) (node (node (lf 9731940489) (lf 954865384644313146) (lf 9731940489) (lf 9731940489)) (node (lf 105564995961004) (lf 1035940071326974004) (lf 105564995961004) (lf 105564995961004)) (node (lf 189124053827673) (lf 138000520839190) (lf 189124053827673) (lf 189124053827673)) (node (lf 1810621) (lf 7674701306558673305632) (lf 1810621) (lf 1810621))) (node (node (lf 981871590655615122) (lf 1116978477548339228) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564735) (lf 7822284280641524072506) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 138001058676774) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457321) (lf 1044949476047454278) (lf 3457321) (lf 3457321))) (node (node (lf 15101075617) (lf 119852807651368) (lf 15101075617) (lf 15101075617)) (node (lf 1745029) (lf 8265096220299510841420) (lf 1745029) (lf 1745029)) (node (lf 131407411962059) (lf 138004280197194) (lf 131407411962059) (lf 131407411962059)) (lf 3277145))) (node (node (node (lf 80999653353768227677749252) (lf 119855827861544) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351139265060642852) (lf 9150503889449974857772) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 14966972619) (lf 1130514566271811592) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 909828289194442764) (lf 958517) (lf 958517))) (node (node (lf 12013707411) (lf 1117009264881107028) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703188) (lf 15704342580) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029675210) (lf 1130507970409906202) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 1044931881579446308) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 8264979100320919928860) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299327662) (lf 8265096210403906191418) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15772442819) (lf 1103486374122078256) (lf 15772442819) (lf 15772442819)) (lf 3506485)) (node (node (lf 1351717) (lf 954865381221548072) (lf 1351717) (lf 1351717)) (node (lf 1908935) (lf 128656551526476) (lf 1908935) (lf 1908935)) (node (lf 15906726117) (lf 1044912088490803208) (lf 15906726117) (lf 15906726117)) (lf 3539297))))) (node (node (node (node (node (lf 90117) (lf 3539301) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 12482723880) (lf 55528894308389) (lf 55528894308389)) (node (lf 1908945) (lf 8634058127770183745620) (lf 1908945) (lf 1908945)) (node (lf 15906480301) (lf 127552475807752) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479126669) (lf 1105960) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686285) (lf 8412697176895033917484) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092566125297862) (lf 134705744773128) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 127552744783884) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 14630838362) (lf 1220629) (lf 1220629)) (node (lf 34638307680279) (lf 8043618185729653817398) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853205) (lf 1130525562596212762) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 1071946878650351652) (lf 3260681) (lf 3260681))) (node (node (lf 6936696433977169445004) (lf 7822284264148849655836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581121) (lf 116560715481146) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382426148) (lf 1130514568956166192) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3522871))) (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 1117009263874179112) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206375243971) (lf 9150612001129799385178) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407344681134) (lf 7453277314084833198088) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 385031) (lf 102258474123275) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 918834384642424884) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 138001058463756) (lf 14698586323) (lf 14698586323)) (node (lf 141303956185273) (lf 792723697592205334) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805747849) (lf 85765396955164) (lf 10805747849) (lf 10805747849)) (node (lf 1107986675685277862) (lf 9150503894947532996662) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1576312102422429726) (lf 134705744969760) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211543) (lf 1071957877524906022) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 8412697168098940895260) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695665) (lf 7822338327135587500096) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777063) (lf 138002669437008) (lf 131407277777063) (lf 131407277777063)) (lf 3522881))) (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 16643981352) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495254455082893324) (lf 128658296356966) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 974899) (lf 5903624713299868942348) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 918834384642424843) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 954868679756480564) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653364884) (lf 1130514567077117972) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056413) (lf 855768597501820954) (lf 2056413) (lf 2056413))) (node (node (lf 85232590957989897410068490) (lf 8633850931400998748188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 9150593966940080570422) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457250336) (lf 1130525563267301412) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211553) (lf 114361558040656) (lf 3211553) (lf 3211553))) (node (node (lf 10805829789) (lf 819749693805658152) (lf 10805829789) (lf 10805829789)) (node (lf 15235375299) (lf 8634085138372831739968) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 1103503967784779846) (lf 16712016101) (lf 16712016101)) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 94560953106443) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15772115119) (lf 8412553061706957799468) (lf 15772115119) (lf 15772115119)) (node (lf 5302214727) (lf 1130493675550572552) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 7453178237092054122508) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 918839882200645643) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 1026937269984591924) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844703002698) (lf 138002668584982) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141303889002688) (lf 127554086961184) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 18143888236565) (lf 8043600157037493141532) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 8633941019886220738618) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913040483) (lf 1130514568285077542) (lf 6913040483) (lf 6913040483)) (node (lf 3506477) (lf 1071984268622544976) (lf 3506477) (lf 3506477))) (node (node (lf 3422871587) (lf 837769590141796392) (lf 3422871587) (lf 3422871587)) (node (lf 1026937276964814980) (lf 8486484170782192386124) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1941613) (lf 1103512764549021776) (lf 1941613) (lf 1941613)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1053947873035026472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127557309087880) (lf 9150593983432754987092) (lf 127557309087880) (lf 127557309087880)) (node (lf 7449960527) (lf 1044923083607244808) (lf 7449960527) (lf 7449960527))) (node (node (lf 112711552835717) (lf 819749693805658123) (lf 112711552835717) (lf 112711552835717)) (node (lf 12684992653) (lf 8634085127377715462188) (lf 12684992653) (lf 12684992653)) (node (lf 14027448525) (lf 666609718516678668) (lf 14027448525) (lf 14027448525)) (node (lf 2040055) (lf 6125057704176870785044) (lf 2040055) (lf 2040055))) (node (node (lf 46732801122309) (lf 15033171979) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578662) (lf 8633913996089433210934) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305037) (lf 1130534358689366042) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 7305703377987562766374) (lf 3195149) (lf 3195149))) (node (node (lf 8117414155484147122316) (lf 8633941003393546321948) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047604256) (lf 119859250413626) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789605) (lf 96765278355504) (lf 15369789605) (lf 15369789605)) (lf 3473723))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1053962166686400552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 9150639022727563657306) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449976881) (lf 8781442887394336833544) (lf 7449976881) (lf 7449976881))) (node (node (lf 81605370723245044590002182) (lf 116557292929076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 1035927976698888244) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 1103496267310956556) (lf 1728707) (lf 1728707)) (node (lf 1121531563521933496) (lf 101166881308694) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10738630792) (lf 954848888546983964) (lf 10738630792) (lf 10738630792)) (node (lf 136902151184567) (lf 8412670160794827784246) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321423) (lf 1103478676735262756) (lf 15101321423) (lf 15101321423)) (node (lf 3326231) (lf 127554489614374) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 119857237147676) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545760) (lf 9150503900445091135552) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941383) (lf 1103490773108179006) (lf 135805726941383) (lf 135805726941383)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 85770966990876) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732508196) (lf 954857684640104492) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724082829) (lf 137999045009434) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 828743704692031500) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1053942375476805643) (lf 5435957261) (lf 5435957261)) (node (lf 35737416572945) (lf 1053947873035026484) (lf 35737416572945) (lf 35737416572945)) (node (lf 14899888326) (lf 134705744871444) (lf 14899888326) (lf 14899888326)) (node (lf 2105565) (lf 1044925284241145888) (lf 2105565) (lf 2105565))) (node (node (lf 102814874558611) (lf 864776894657495068) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559227) (lf 125356540198966) (lf 12953559227) (lf 12953559227)) (node (lf 141302345490641) (lf 1130534359360454692) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309861) (lf 130857454469230) (lf 3309861) (lf 3309861))) (node (node (lf 10805813393) (lf 1116987273641295912) (lf 10805813393) (lf 10805813393)) (node (lf 14295867587) (lf 9150611986836148224064) (lf 14295867587) (lf 14295867587)) (node (lf 61030076801099) (lf 1103512763877933126) (lf 61030076801099) (lf 61030076801099)) (lf 3375445))) (node (node (node (lf 1122437) (lf 102258474024971) (lf 1122437) (lf 1122437)) (node (lf 128655344124076) (lf 8633941012189639344172) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449731143) (lf 1130500272620437512) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 1044925282898968588) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 12885426187) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 14630469684) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350219) (lf 16846225430) (lf 122610379350219) (lf 122610379350219)) (node (lf 3252619) (lf 747687704002871332) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635348) (lf 8633895967397272535068) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691405495) (lf 8265060181606887161914) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504023779) (lf 134705745018918) (lf 15504023779) (lf 15504023779)) (lf 3244337)) (node (node (lf 12013838499) (lf 1008906378532012072) (lf 12013838499) (lf 12013838499)) (node (lf 1468229558850871302) (lf 123158993305676) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7315742765) (lf 1130534363252768862) (lf 7315742765) (lf 7315742765)) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3506539) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 1008918473160097832) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979623499) (lf 126458065109076) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 738665111585325064) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 918828891648401540) (lf 954857684640038923) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577765) (lf 8634103141776224976940) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432081) (lf 137998104707084) (lf 14027432081) (lf 14027432081)) (node (lf 2023607) (lf 1044926382947483668) (lf 2023607) (lf 2023607))) (node (node (lf 14295474325) (lf 15301927012) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957927) (lf 8265006136212335362102) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832738461) (lf 138001058627616) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 8781442903887011250214) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 8633995046589074866204) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 8634103149472806371386) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 138004279984176) (lf 1892455) (lf 1892455)) (lf 3277119))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360931) (lf 15033172008) (lf 100617059360931) (lf 100617059360931)) (node (lf 1053962173398221003) (lf 125359358771296) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 202317522370608) (lf 1044939576281907208) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1695889) (lf 126452897726516) (lf 1695889) (lf 1695889)) (node (lf 1564847) (lf 918836583665713204) (lf 1564847) (lf 1564847)) (node (lf 1744981) (lf 134705744805900) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 122058139484182) (lf 1007675) (lf 1007675))) (node (node (lf 101165808386184) (lf 1035913683047612444) (lf 101165808386184) (lf 101165808386184)) (node (lf 1531963) (lf 8265123229802647207990) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 138001058660388) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 127555698294832) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293661) (lf 123155772080156) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 8634031095177303195712) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 138001460691006) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195211))) (node (node (node (lf 73735) (lf 837755296490422283) (lf 73735) (lf 73735)) (node (lf 11745468579) (lf 1116987273641361452) (lf 11745468579) (lf 11745468579)) (node (lf 14027432077) (lf 138003608412254) (lf 14027432077) (lf 14027432077)) (node (lf 2023669) (lf 7674512144379207122956) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 864793392096739386) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 981896874993221684) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254830104774) (lf 137999715434518) (lf 135254830104774) (lf 135254830104774)) (node (lf 2007229) (lf 828759099197227040) (lf 2007229) (lf 2007229))) (node (node (lf 120409073901723) (lf 1008892084880834588) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559197) (lf 128655075131446) (lf 12953559197) (lf 12953559197)) (node (lf 141302345375905) (lf 101166210785318) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309863) (lf 127556100227134) (lf 3309863) (lf 3309863))) (node (node (lf 123705863938193) (lf 105557411659816) (lf 123705863938193) (lf 123705863938193)) (node (lf 1876173) (lf 128655746220096) (lf 1876173) (lf 1876173)) (node (lf 13355992207901063921738) (lf 138002265997386) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3539285))) (node (node (node (lf 614411) (lf 112155286634507) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 8265060173910305767468) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1103490769484300296) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 828759097855049740) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 1026937269984591883) (lf 1812111379) (lf 1812111379)) (node (lf 837769598262853778) (lf 1117018059967332404) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245066907) (lf 1130494776270176282) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 7453277329477995986980) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 7527109337371195686940) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309487) (lf 9150503897146556252218) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772475619) (lf 134702523875376) (lf 15772475619) (lf 15772475619)) (lf 3391797)) (node (node (lf 15235080355) (lf 1116992771199516712) (lf 15235080355) (lf 15235080355)) (node (lf 1892551) (lf 8634112166567665778764) (lf 1892551) (lf 1892551)) (node (lf 7315693645) (lf 6493884492663606050824) (lf 7315693645) (lf 7315693645)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 981901273039798312) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 8634085152666482901082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 747672310840082440) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 647185) (lf 1053936877918584843) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 9150638997438796218412) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130494775330652172) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 127553281654804) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1252017190627065862) (lf 15704580202) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 135802505322663) (lf 8043699250522946633782) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034719) (lf 1130512368859136032) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260687) (lf 936849888703545382) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 8486457122796149047324) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744817) (lf 126456320278586) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012121219110) (lf 138001461477438) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 15301640232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 126459138850916) (lf 44535388921869) (lf 44535388921869)) (node (lf 958547) (lf 1071931485487562760) (lf 958547) (lf 958547))) (node (node (lf 1433759) (lf 425995) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 1026922976333217844) (lf 16040583343) (lf 16040583343)) (node (lf 1531287650685304852) (lf 1130491477332590612) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1007725) (lf 130857453862934) (lf 1007725) (lf 1007725))) (node (node (lf 50031738724379) (lf 6715389547731715719196) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414197357163462682) (lf 119858981978166) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 53332689952801) (lf 1130514568150859812) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440925) (lf 909831590682116158) (lf 3440925) (lf 3440925))) (node (node (lf 10625756967207516225564) (lf 125354795368476) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1728707) (lf 8412697187890150195264) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 1130534361105285182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457357))) (node (node (node (lf 1122439) (lf 1053928081825431563) (lf 1122439) (lf 1122439)) (node (lf 15772000419) (lf 8412535047308448284716) (lf 15772000419) (lf 15772000419)) (node (lf 5436465227) (lf 137997836271624) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 8781316788803793485836) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 954865381221548043) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 1053954470104891444) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794139) (lf 16845832214) (lf 1794139) (lf 1794139)) (node (lf 9445858999802391134396) (lf 855771896036704288) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 981886983952629915) (lf 10469408796) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738356244535) (lf 8043645209526441345082) (lf 35738356244535) (lf 35738356244535)) (node (lf 9445746397716005126304) (lf 1130507971215212582) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522857) (lf 1071984267951456326) (lf 3522857) (lf 3522857))) (node (node (lf 123708011454609) (lf 123151745187880) (lf 123708011454609) (lf 123708011454609)) (node (lf 1876101) (lf 8486457149184428113996) (lf 1876101) (lf 1876101)) (node (lf 16040943843) (lf 1103512764146368586) (lf 16040943843) (lf 16040943843)) (lf 3342681))) (node (node (node (lf 81000833945388945089052676) (lf 125353386082344) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351139265060642828) (lf 112161729380396) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 16040714443) (lf 1103496267042521096) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 936849886958714892) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 14227767303) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 16643981364) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029675162) (lf 1130512368456482842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 855785095276511268) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230797) (lf 8412553052910864777244) (lf 121506572230797) (lf 121506572230797)) (node (lf 864796144299327646) (lf 8412670162993851039802) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15772442787) (lf 1130507971886301232) (lf 15772442787) (lf 15772442787)) (lf 3522869)) (node (node (lf 29140078370853) (lf 981886979388424232) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630345) (lf 136353133035596) (lf 1630345) (lf 1630345)) (node (lf 15906726093) (lf 5682263782215928414216) (lf 15906726093) (lf 15906726093)) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 55528088969221) (lf 954868679756480552) (lf 55528088969221) (lf 55528088969221)) (node (lf 1712265) (lf 119860995244116) (lf 1712265) (lf 1712265)) (node (lf 1067481769849749676) (lf 6051252706886319079432) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552868493) (lf 327691) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906250925) (lf 8634058105779951190060) (lf 15906250925) (lf 15906250925)) (node (lf 1712209) (lf 138004279656456) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 1071984264059142156) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465157) (lf 14630469643) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307581975) (lf 8264979114614571089974) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 134705744920602) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 1071984265669754916) (lf 3293449) (lf 3293449))) (node (node (lf 8117288054694580748428) (lf 8043645193033766928412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356162593) (lf 8265123232001670463546) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603345245797105700) (lf 1103496269726875696) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3359035))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 14227767336) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314784459) (lf 125358956118106) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407076245678) (lf 7674638242969750470664) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385055) (lf 105557411659787) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 954863182198259764) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1130507969470382092) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284712) (lf 127554354970646) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12416458901) (lf 819740897712603164) (lf 12416458901) (lf 12416458901)) (node (lf 1107989974287311014) (lf 112162400469046) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15101321435) (lf 1130534359092019232) (lf 15101321435) (lf 15101321435)) (node (lf 3227927) (lf 1044939578295173158) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 8486484144393913319452) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 8412634137495366893632) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608413863) (lf 138003608961118) (lf 128108608413863) (lf 128108608413863)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 819749693805723692) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495254455284244492) (lf 136354877866086) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 1007715) (lf 6051198665889813790732) (lf 1007715) (lf 1007715))) (node (node (lf 1140957193) (lf 954863185621057590) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 981890277923356724) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005383) (lf 1130517865612050452) (lf 14967005383) (lf 14967005383)) (node (lf 2056381) (lf 1044949473094664218) (lf 2056381) (lf 2056381))) (node (node (lf 87421711769747) (lf 94568469331996) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325083) (lf 123157516910646) (lf 12819325083) (lf 12819325083)) (node (lf 1585320401054597152) (lf 134705745002532) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244321) (lf 127557308973136) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910173) (lf 864785690750451752) (lf 106113677910173) (lf 106113677910173)) (node (lf 1679555) (lf 9150593972437638709312) (lf 1679555) (lf 1679555)) (node (lf 136355080093924) (lf 1130525565549002822) (lf 136355080093924) (lf 136355080093924)) (lf 3244369))) (node (node (node (lf 1188959098322862084) (lf 9060122664) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15772115107) (lf 8633913990591875072044) (lf 15772115107) (lf 15772115107)) (node (lf 6375989323) (lf 1103473177297993736) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 7674539165976971395084) (lf 2056419) (lf 2056419))) (node (node (lf 14026940553) (lf 954868683179196480) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 1117009263874179124) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844703002650) (lf 16845045782) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3187075) (lf 1044957170078826528) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 8264961085922410414108) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 9150449853951027707962) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 1103496269055787046) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 127558247759960) (lf 3522861) (lf 3522861))) (node (node (lf 6644097059) (lf 864791188308672552) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 8634058123372137234508) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 1130534362313244752) (lf 893035) (lf 893035)) (lf 3490139)))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 1116998268757737512) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 6493992579054663139336) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552966797) (lf 837764092583575563) (lf 112711552966797) (lf 112711552966797)) (node (lf 15906218125) (lf 9150593961442522431532) (lf 15906218125) (lf 15906218125)) (node (lf 123709085573325) (lf 1103463281961631756) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130743) (lf 6493992585651732906004) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 1035953267681312868) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578646) (lf 9150422830154240180278) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304989) (lf 1130493677161185312) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 7453277330577507614758) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615890572) (lf 9150449837458353291292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175926222913568) (lf 8412724206189379584058) (lf 175926222913568) (lf 175926222913568)) (node (lf 15638241445) (lf 1130525564072607792) (lf 15638241445) (lf 15638241445)) (lf 3506491))) (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120682653817520134) (lf 1117012562409111592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478226456770) (lf 128657491050586) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449747505) (lf 855785093397463048) (lf 7449747505) (lf 7449747505))) (node (node (lf 1187975) (lf 116553870114827) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 1053942375476805684) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 936825696562053132) (lf 1728659) (lf 1728659)) (node (lf 2056315) (lf 891809487940616214) (lf 2056315) (lf 2056315))) (node (node (lf 12349341844) (lf 981870486713860124) (lf 12349341844) (lf 12349341844)) (node (lf 16711622839) (lf 8486457137089800208438) (lf 16711622839) (lf 16711622839)) (node (lf 15101321375) (lf 792723702625468452) (lf 15101321375) (lf 15101321375)) (node (lf 3162395) (lf 1071984265803972646) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 8486511165991677591580) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595480224) (lf 112163071557696) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726941351) (lf 1130512370872401982) (lf 135805726941351) (lf 135805726941351)) (lf 3260743))) (node (node (node (lf 1220741) (lf 774704900767711243) (lf 1220741) (lf 1220741)) (node (lf 1333088032240467976) (lf 1026915279751774252) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14832738507) (lf 137999850315814) (lf 14832738507) (lf 14832738507)) (node (lf 811059) (lf 7010429357724455305228) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 1116992772206690358) (lf 2214731785) (lf 2214731785)) (node (lf 4362477609) (lf 1116998268757737524) (lf 4362477609) (lf 4362477609)) (node (lf 16510599378) (lf 138004279754772) (lf 16510599378) (lf 16510599378)) (node (lf 2105533) (lf 6494001599448057430048) (lf 2105533) (lf 2105533))) (node (node (lf 120407060603027) (lf 918820090991247388) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 8634112154473037873206) (lf 12685107373) (lf 12685107373)) (node (lf 123710025113761) (lf 1103478676869480486) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 936853182003937342) (lf 3162407) (lf 3162407))) (node (node (lf 12953329821) (lf 11543085096) (lf 12953329821) (lf 12953329821)) (node (lf 15369609411) (lf 125357211287616) (lf 15369609411) (lf 15369609411)) (node (lf 109412288176133265261609034) (lf 1130534361642156102) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391829))) (node (node (node (lf 1187977) (lf 105562176487464) (lf 1187977) (lf 1187977)) (node (lf 128655344107682) (lf 9150449846254446313516) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449862223) (lf 101164197568520) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 828753600296828940) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252833928) (lf 1026932874287022156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 1035951066443415604) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350171) (lf 138004682096662) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260675) (lf 1044926384021225508) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635340) (lf 9150404801462079504412) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405487) (lf 8412634134196832010298) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772459235) (lf 138004279902246) (lf 15772459235) (lf 15772459235)) (lf 3260721)) (node (node (lf 15235063971) (lf 1026920777309929512) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 8634103159368411021388) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 893029) (lf 134706148212846) (lf 893029) (lf 893029)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 1053954470104891432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 128657088397396) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833839) (lf 1044925282630533128) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 918828892453707908) (lf 981879282806915083) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577741) (lf 9150611975841031946284) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556881) (lf 1130488178260787212) (lf 123709085556881) (lf 123709085556881)) (node (lf 2039929) (lf 828759098391920660) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 15301640203) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 8412580088802280210486) (lf 105015777091751) (lf 105015777091751)) (node (lf 8265136760400524181660) (lf 855771898385514528) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162383) (lf 855785095410728998) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 9150503880653881835548) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 9150611983537613340730) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808365607) (lf 1103512762401538096) (lf 61029808365607) (lf 61029808365607)) (lf 3309887))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 1035953265466703912) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053962173263995074) (lf 126458870415456) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1657385143260282928) (lf 1044943974328483848) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1302663) (lf 136348502523956) (lf 1302663) (lf 1302663)) (node (lf 1958063) (lf 954865381221548084) (lf 1958063) (lf 1958063)) (node (lf 48933972369429) (lf 1130534357749841932) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056427) (lf 15570763798) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 1053928081825529884) (lf 1269787) (lf 1269787)) (node (lf 34638576115739) (lf 8486484158687564480566) (lf 34638576115739) (lf 34638576115739)) (node (lf 1843297) (lf 1130507971080994852) (lf 1843297) (lf 1843297)) (node (lf 3326235) (lf 1044939578966261808) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293649) (lf 8486529180390187106332) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 9150539929242110165056) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 1130525565012131902) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342667))) (node (node (node (lf 188423) (lf 864776894657298439) (lf 188423) (lf 188423)) (node (lf 12550791341) (lf 11543150636) (lf 12550791341) (lf 12550791341)) (node (lf 14832738445) (lf 16443572347) (lf 14832738445) (lf 14832738445)) (node (lf 2056437) (lf 666609716570521612) (lf 2056437) (lf 2056437))) (node (node (lf 5436088337) (lf 864793387331960843) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 1008918473160097844) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 137999849668630) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 1044931881311010848) (lf 1941725) (lf 1941725))) (node (node (lf 120409073868947) (lf 1035913683047710748) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 136351656640566) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 134702523793446) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326247) (lf 1044946177512521798) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454621) (lf 112155286732840) (lf 123708011454621) (lf 123708011454621)) (node (lf 1679493) (lf 136352327729216) (lf 1679493) (lf 1679493)) (node (lf 131407546245347) (lf 1130525565817438282) (lf 131407546245347) (lf 131407546245347)) (lf 3178841))) (node (node (node (lf 1155085) (lf 116557292929064) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 8412634126500250615852) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040730831) (lf 1130512367248523272) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 7453277316283856453644) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 1035944471588290644) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 15301640244) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 1130500273828397082) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 7674638258362913259556) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397517) (lf 7822257242551085383708) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309471) (lf 112162668904506) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007363) (lf 101166881923120) (lf 15504007363) (lf 15504007363)) (lf 3424565)) (node (node (lf 1466531) (lf 12214255656) (lf 1466531) (lf 1466531)) (node (lf 15503777987) (lf 126457528238156) (lf 15503777987) (lf 15503777987)) (node (lf 7315693613) (lf 7010393326728413020168) (lf 7315693613) (lf 7315693613)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1008922871206674472) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 9150593986731289870426) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407344877774) (lf 1044926382142177288) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 253963) (lf 11543085067) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 128654404042796) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1103478675124649996) (lf 6107603027) (lf 6107603027)) (node (lf 206716307144792) (lf 1071984264596013076) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1252030384766599174) (lf 15704342539) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 855785096552530086) (lf 8265060179407863906358) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12913153249393756454942) (lf 1130514567882424352) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 101166210547750) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 9150539909450900865052) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744801) (lf 9150639005135377612858) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777123) (lf 138001998348358) (lf 131407277777123) (lf 131407277777123)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 15435874344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 9150639028225121796196) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007735) (lf 1071984263790706696) (lf 1007735) (lf 1007735))) (node (node (lf 1695903) (lf 837769590141796363) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 1116994970222805044) (lf 1450033) (lf 1450033)) (node (lf 1531287650886656020) (lf 1130494775867523092) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 208915397509228) (lf 828753601236353050) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819341499) (lf 8412724203990356328502) (lf 12819341499) (lf 12819341499)) (node (lf 53332287299617) (lf 1103496268921569316) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490077) (lf 936853188446388286) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972919820304) (lf 126454307012636) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1859779) (lf 9150566950839874437184) (lf 1859779) (lf 1859779)) (node (lf 136904835916005) (lf 1130514570432561222) (lf 136904835916005) (lf 136904835916005)) (lf 3490125))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 1368199) (lf 1368199)) (node (lf 15772115117) (lf 8633895976193365557292) (lf 15772115117) (lf 15772115117)) (node (lf 5436465223) (lf 1130488177992351752) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 855760899175268364) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 1026922976333217803) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 1117004865827602484) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232909905947) (lf 138001460477974) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018081) (lf 8191210140623480274976) (lf 17249018081) (lf 17249018081))) (node (node (lf 981886983818403986) (lf 6863008536317934354460) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738356244527) (lf 8265006138411358617658) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564843680) (lf 1103490771497566246) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391789) (lf 1071984268219891786) (lf 3391789) (lf 3391789))) (node (node (lf 8265006124671624773776) (lf 125351036878888) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369674957) (lf 8634031101774372962380) (lf 15369674957) (lf 15369674957)) (node (lf 16040943819) (lf 1130534361910591562) (lf 16040943819) (lf 16040943819)) (lf 3359067))) (node (node (node (lf 81000834017446539126980612) (lf 126452897726504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351139264859242508) (lf 8412670155297269645356) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14966972615) (lf 936823497538797576) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 7453340366678639755276) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 14228185172) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461588500) (lf 7084387493895012302902) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956933029609626) (lf 1130514567479771162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 936849888569327652) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 8633913981795782049820) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144299262110) (lf 8486457139288823463994) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8634112179769926238370) (lf 1103490772168654896) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359031)) (node (node (lf 24741763391493) (lf 1035930175722176552) (lf 24741763391493) (lf 24741763391493)) (node (lf 15638077639) (lf 8265123246295321624660) (lf 15638077639) (lf 15638077639)) (node (lf 15906726061) (lf 6124985639985762959368) (lf 15906726061) (lf 15906726061)) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 29140078338053) (lf 981890277923356712) (lf 29140078338053) (lf 29140078338053)) (node (lf 1908873) (lf 8486511196778003169364) (lf 1908873) (lf 1908873)) (node (lf 1957999) (lf 6125039683181291503624) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 94567060111404) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992677) (lf 119858310889516) (lf 12684992677) (lf 12684992677)) (node (lf 6510223437) (lf 1103512759717183496) (lf 6510223437) (lf 6510223437)) (node (lf 7986798647) (lf 7674539170375017906196) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509573) (lf 1053965465221333003) (lf 46731190509573) (lf 46731190509573)) (node (lf 65425170161703) (lf 8412553067204515938358) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832853149) (lf 127553684594714) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 828759099599880230) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939732) (lf 8265006121918684200988) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926223028272) (lf 8634058113476532584506) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603345246266892324) (lf 1130517867491098672) (lf 1603345246266892324) (lf 1603345246266892324)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 1008926169741606952) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410416439491) (lf 9150621008329054142554) (lf 120410416439491) (lf 120410416439491)) (node (lf 1076488969238724782) (lf 792708307113869320) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647199) (lf 112159246352436) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 1008906378532012084) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1130512367516958732) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812360888) (lf 792724797103849494) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416360585) (lf 864776894657396764) (lf 12416360585) (lf 12416360585)) (node (lf 1107989974220161190) (lf 8043735279319965663286) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025195727) (lf 1103473179177041956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 1044946175365038118) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 8634058096983858167836) (lf 12819112095) (lf 12819112095)) (node (lf 7121298999747529801888) (lf 8486421113790339317824) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526599) (lf 16443572408) (lf 131407143526599) (lf 131407143526599)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 864785690750517292) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432139) (lf 136355146301546) (lf 14027432139) (lf 14027432139)) (node (lf 1007699) (lf 6124985642184786214924) (lf 1007699) (lf 1007699))) (node (node (lf 2214731789) (lf 1026920779659116598) (lf 2214731789) (lf 2214731789)) (node (lf 3288703017) (lf 1008911876090232884) (lf 3288703017) (lf 3288703017)) (node (lf 16577716423) (lf 137998642118676) (lf 16577716423) (lf 16577716423)) (node (lf 2105589) (lf 6125057710773940551712) (lf 2105589) (lf 2105589))) (node (node (lf 102815008792731) (lf 819740897712701468) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824091) (lf 8486529194683838267446) (lf 12550824091) (lf 12550824091)) (node (lf 123710025212113) (lf 127554355683364) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 15570763864) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954589) (lf 1026915279751708712) (lf 123705863954589) (lf 123705863954589)) (node (lf 1745091) (lf 123158187999296) (lf 1745091) (lf 1745091)) (node (lf 1925227) (lf 134705745281094) (lf 1925227) (lf 1925227)) (lf 3260753))) (node (node (node (lf 9740061023700435124228) (lf 3489988619) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102266259734690) (lf 102266124582956) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449731147) (lf 1130494775062216712) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 7453205258689818394636) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 1008911876090232839) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 14227767348) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844702937114) (lf 138003608223766) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195139) (lf 1071984265401319456) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 8412535038512355262492) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 105565599039546) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181492323) (lf 1130517866820010022) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 130857453863000) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 954863182198259752) (lf 11208532131) (lf 11208532131)) (node (lf 1468216364241534982) (lf 119860458373196) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 7315742821) (lf 16846225496) (lf 7315742821) (lf 7315742821)) (lf 3539291)))) (node (node (node (node (lf 548875) (lf 3441003) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 12885426216) (lf 125905692565637) (lf 125905692565637)) (node (lf 50032947060803) (lf 8634103163766457532500) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449927759) (lf 828752500516749320) (lf 7449927759) (lf 7449927759))) (node (node (lf 774704907479523460) (lf 918828887084204043) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915728511141) (lf 123156845821996) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101206735) (lf 666609718919331852) (lf 15101206735) (lf 15101206735)) (node (lf 2023655) (lf 6494001592850987663380) (lf 2023655) (lf 2023655))) (node (node (lf 14295408787) (lf 1053967664244621323) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 102266795671606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804045) (lf 1130494776672829472) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 792724799788285990) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 105563585773596) (lf 1302559) (lf 1302559)) (node (lf 106115691421873) (lf 9150593969139103825978) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676901) (lf 134705745100848) (lf 15906676901) (lf 15906676901)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 14630469672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981897982156300482) (lf 136354072559706) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7315529777) (lf 101164197281800) (lf 7315529777) (lf 7315529777))) (node (node (lf 1302673) (lf 125353386082356) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 12214255668) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1130517865075179532) (lf 14698569923) (lf 14698569923)) (node (lf 1007723) (lf 127555160375318) (lf 1007723) (lf 1007723))) (node (node (lf 12349243528) (lf 1008892084880736284) (lf 12349243528) (lf 12349243528)) (node (lf 16711688377) (lf 8634031089679745056822) (lf 16711688377) (lf 16711688377)) (node (lf 14967070927) (lf 1130500274499485732) (lf 14967070927) (lf 14967070927)) (node (lf 3195163) (lf 855785096081817648) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 8634085118581622439964) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933327044768) (lf 8265096213702441074752) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 1130514569895690302) (lf 131407143297191) (lf 131407143297191)) (lf 3293511))) (node (node (node (lf 1351813) (lf 85770967089180) (lf 1351813) (lf 1351813)) (node (lf 1333091880732508168) (lf 1035922479140732972) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 13758980237) (lf 138000521404464) (lf 13758980237) (lf 13758980237)) (node (lf 679987) (lf 7305577262904345001996) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 12214919222) (lf 3288473609) (lf 3288473609)) (node (lf 3288670225) (lf 12885426228) (lf 3288670225) (lf 3288670225)) (node (lf 16510501062) (lf 137999044263958) (lf 16510501062) (lf 16510501062)) (node (lf 2007277) (lf 828753601639006240) (lf 2007277) (lf 2007277))) (node (node (lf 120409073885339) (lf 954848888547082268) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 126456051843126) (lf 12685107357) (lf 12685107357)) (node (lf 141302345490593) (lf 792724802137096230) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227943) (lf 8191291221909447508030) (lf 3227943) (lf 3227943))) (node (node (lf 15100813469) (lf 100059182432296) (lf 15100813469) (lf 15100813469)) (node (lf 15369674947) (lf 9150620994035402981440) (lf 15369674947) (lf 15369674947)) (node (lf 13355992209000642732130) (lf 1103496271471706186) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3424597))) (node (node (node (lf 106507) (lf 105557411561483) (lf 106507) (lf 106507)) (node (lf 128655344124066) (lf 105564659515436) (lf 128655344124066) (lf 128655344124066)) (node (lf 14027448523) (lf 138001058430984) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 747674509863337996) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 1053954470104891403) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 15033172020) (lf 12550824099) (lf 12550824099)) (node (lf 121510733373595) (lf 1130491477735243802) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 828759099465662500) (lf 3285391) (lf 3285391))) (node (node (lf 1279038238836817932) (lf 100066027552796) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405471) (lf 8486421110491804434490) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789635) (lf 1103512761730449446) (lf 15369789635) (lf 15369789635)) (lf 3309873)) (node (node (lf 1368227) (lf 1035927976698888232) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 9150611993433217990732) (lf 1630403) (lf 1630403)) (node (lf 893005) (lf 138004683096174) (lf 893005) (lf 893005)) (lf 3342687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 1117004865827602472) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 136353669906516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503516619794991923246) (lf 6494001586253917896712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253969) (lf 1026915282100977708) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 125355869110316) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206673) (lf 1130491476795719692) (lf 15101206673) (lf 15101206673)) (node (lf 1693419988264583256) (lf 1044931880505704468) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 954848892909928580) (lf 15436144742) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 105565330604086) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 1130507970812559392) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 891813892429758502) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 112160655638556) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744825) (lf 125356808634426) (lf 141300197744825) (lf 141300197744825)) (node (lf 65428391780391) (lf 1130534360165761072) (lf 65428391780391) (lf 65428391780391)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 1053967664244621352) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 128657893703776) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 202317387923504) (lf 1044946173351772168) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1433735) (lf 425991) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 981886979388424244) (lf 12819226791) (lf 12819226791)) (node (lf 1531287650886656082) (lf 137998641578004) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2056411) (lf 127556636950550) (lf 2056411) (lf 2056411))) (node (node (lf 50029859676187) (lf 1116978477548240924) (lf 50029859676187) (lf 50029859676187)) (node (lf 1414197357364863026) (lf 8634058111277509328950) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 53332690018385) (lf 1103490771363348516) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375389) (lf 127555160703024) (lf 3375389) (lf 3375389))) (node (node (lf 10625612834976808796176) (lf 8634103132980131954716) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630403) (lf 116561118134336) (lf 1630403) (lf 1630403)) (node (lf 9076843046387410583718) (lf 134705745215550) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375437))) (node (node (node (lf 319495) (lf 954848891969896476) (lf 319495) (lf 319495)) (node (lf 15772016813) (lf 6863008545114027376684) (lf 15772016813) (lf 15772016813)) (node (lf 8707854109071898132620) (lf 1130480481410842632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 8191020978444014092300) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 918836583665713163) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 1026932871938015284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 189122443157588) (lf 134701985955862) (lf 189122443157588) (lf 189122443157588)) (node (lf 1941693) (lf 127555698163744) (lf 1941693) (lf 1941693))) (node (node (lf 837756402579759250) (lf 1053928081825628188) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 864795044787617948) (lf 7527136375461634375738) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1013431976714698912) (lf 101166210834470) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408169) (lf 8781560015069509140550) (lf 3408169) (lf 3408169))) (node (node (lf 15100813457) (lf 116553870114856) (lf 15100813457) (lf 15100813457)) (node (lf 1876181) (lf 8043735291414593568844) (lf 1876181) (lf 1876181)) (node (lf 15906726091) (lf 134705745313866) (lf 15906726091) (lf 15906726091)) (lf 3227993))) (node (node (node (lf 42334217805837) (lf 116553870016523) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 8633995055385167888428) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198023) (lf 1103492968507588616) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 1044931879968833548) (lf 958549) (lf 958549))) (node (node (lf 10403094675) (lf 1053958868151468043) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703204) (lf 15435874356) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120410684874907) (lf 138001058578458) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 792723700276658212) (lf 3482023) (lf 3482023))) (node (node (lf 103914654638235) (lf 8043618171436002656284) (lf 103914654638235) (lf 103914654638235)) (node (lf 7084410014100092207262) (lf 8043735281518988918842) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007331) (lf 138001058758704) (lf 15504007331) (lf 15504007331)) (lf 3473717)) (node (node (lf 1859747) (lf 918836583665713192) (lf 1859747) (lf 1859747)) (node (lf 1712327) (lf 9150639015030982262860) (lf 1712327) (lf 1712327)) (node (lf 7315497005) (lf 7453115184498247565320) (lf 7315497005) (lf 7315497005)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 1026937269984591912) (lf 30239321546787) (lf 30239321546787)) (node (lf 129206509478091) (lf 123159932829786) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407344877742) (lf 828759097586614280) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 385035) (lf 100064618266676) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 136350985551916) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 1130500272888872972) (lf 5704933443) (lf 5704933443)) (node (lf 141303956300009) (lf 101165404733462) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1252030385236402182) (lf 16644104312) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 9076653869361651925158) (lf 8486421108292781178934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913153249393756454942) (lf 1130517866417356832) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 999900283486847014) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 116558702215196) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171377) (lf 128655343566906) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726957799) (lf 138002266783818) (lf 135805726957799) (lf 135805726957799)) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 1117021358502264872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495254455284244554) (lf 128658162139236) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 974947) (lf 666609712141336588) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 864791188308672523) (lf 1695919) (lf 1695919)) (node (lf 26941189365801) (lf 12482723892) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916693) (lf 1130500273425743892) (lf 14295916693) (lf 14295916693)) (node (lf 2105595) (lf 936849887898239002) (lf 2105595) (lf 2105595))) (node (node (lf 85231410240267290920763402) (lf 8043555121041219354652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559963) (lf 8486511180285328752694) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401457315920) (lf 936838890701586468) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522845) (lf 127556101013566) (lf 3522845) (lf 3522845))) (node (node (lf 10625756967207516225552) (lf 128653330300956) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624729795) (lf 119859653066816) (lf 13624729795) (lf 13624729795)) (node (lf 15638257893) (lf 1103496271203270726) (lf 15638257893) (lf 15638257893)) (lf 3539277))) (node (node (node (lf 1630343) (lf 10469212171) (lf 1630343) (lf 1630343)) (node (lf 12550791331) (lf 100067101294636) (lf 12550791331) (lf 12550791331)) (node (lf 6376005711) (lf 1130491476527284232) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 909804095509020684) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 12482723847) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 13690830900) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909840411) (lf 138001997414422) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 1044943975939096608) (lf 17249018049) (lf 17249018049))) (node (node (lf 981886983952621714) (lf 7527091322972686172188) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738356244511) (lf 8412580091001303466042) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214430625952) (lf 1130512369261789222) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3440941) (lf 127557308186704) (lf 3440941) (lf 3440941))) (node (node (lf 1335331) (lf 136347495333928) (lf 1335331) (lf 1335331)) (node (lf 15369609349) (lf 9150539935839179931724) (lf 15369609349) (lf 15369609349)) (node (lf 15772442827) (lf 1130525566220091472) (lf 15772442827) (lf 15772442827)) (lf 3391835))) (node (node (node (lf 81000834017453136398098442) (lf 126450682626059) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068532859376786243596) (lf 8634031084182186917932) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 1130517864806744072) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 855760900920426508) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 14227767307) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 7527109351664846848054) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 1130517866014703642) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 101166076330020) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 9150422815860589019164) (lf 121506840682637) (lf 121506840682637)) (node (lf 864796144030826654) (lf 8634031091878768312378) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 1130512369932877872) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 55528357437477) (lf 1053944574500093992) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027382921) (lf 8412697198885266473044) (lf 14027382921) (lf 14027382921)) (node (lf 15906676941) (lf 1044916486537379848) (lf 15906676941) (lf 15906676941)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p35901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18a816c6b90cd219740d3902d06460e02857cd630b3236f2856c8370e153e1e32886bd1f0e2082855c609185942a6023808ea0e341c43a750a783220594055807b214b1c5441a8708a1471ae45cd46e580621bc4033822b0dfa005437287a707d1419e233846b1b791bce3d880ab0de61c7a378c74d0ea61b9437886fd0f5e419a850c7190155427e05587150e321b9437586fd0f56419e8338066a13b20943d5509b80ae01646af509983be09ba84bc5992125425636286bf0d7219a432e832307620de2849c3b507d942467fb908f85664236013826ea117015c35c86b50452077c844c2b304dd421635c82ff210a0de2843d04d1a2142161ca8d76a1071adc35a846708d642066c18fc31afd41fe7e18dc4a0fb33ec7e18cfca0f7018c0028118a0f318b46d1476980f20b4438588370ed141de23780c0a0e741cc0555075904a1c92839c72520e3209438c506f81561c643758725024141b63168c7e8edf1bc43b7506b8c5a338a834c62d19fd419e00483e8a0cb035c0678c7ea0c70adc82c506199ea066466c4205906a1c82100c20314a907f60fe820504022932815c0552055417e03190098156402437e4733902e1cca82ec6b51481416635c86b520b1416e35c86b5201a0adc82cc1ef04dd415e1c181b6a0a70c541bc500da0a6352c333865d1ae240341228c891bde406620084cea01b414c6a58d7103c2015c80b82710d72406404b80a5031e4034692903b1b2e0acc1c0837d20830bfc1c18fc0a033406480b90410506365a377c7510dde1c9c08c5041a0a6352c6b881e1202e09c435c86b5056609bc01390251a1601c4820905501a634948168da8a0831ae415986b504de008c8208459200603040d78deaa0ab0a7402b86b90156402c38c83830dd60de43a782ff0451414e80c8289202d406e80d874ca0a3066408c504f856e0c8a826c175205d412e372872102353f061688fc10451412641a874c8e5f20dc3975019996a405c823903b1a4a031c80682ad00de09c435c86b70d6a0a041378d4b004e00ac01c90251a16059403c87090dca1cb480c837d017a06bc21b8deb19da377407a84df0281406680b9019208f1b1436086b90d6a0a641599042a083405c36286c10d721ad405780b106fa0b5482090458532410e0f4826ea083405c35c80af01620df416a8d9707063ff405982710d8a1afc35b86b5010a037c06d80d90866379469283b119123774806831500a601cc6b8829d048e401a81fc8350f4d40f605587190dd61eac1f3503b834e1ae4156903987320df281bc6e5206b1d040dc503381a606dc0559031a0121d02817c6b90d6e056a7ffc6690cba01741918ffea05b1ae40d3839506f940ae07a902981561c64813c6eb0e4a046a812c1ab1fed408e08c822920431c9c40b8750a03f0464031901d8e42406e41a86fca0330e4c6d450178d721ad410d50158de21d4a809cfc309a540460948c88901b20f4406500f8ea602ac378871c84370acc13542138426007410d500d832633b2805c2d101561d9c804c8350e29401e35b86b501ae0b443b386e50e2a02ac22d845d20014016022808ea0071adc35a846908ca40066e68fc31bb93ffe35c80b5016e0e027fec6b91ff702bc05883809ff3017415b81e70471207631986f78dee207241cc8390d793fde35c86b702bd0dee333865d099d0de61bd80bb06f11e0e349832905d60c8237cc6f90f051bee19c87850df6209c34c4fe39fc61e120f8c1f103e619c27e7c3530a263f3a7fac13b02d53fce4148773907a1dca37ac82b0dea1e741c34fe98d7a150c7f4883a9fe33ea40164fef8df61e627f6c6fb0f320e22186c389061a3fae3cc877d908e1df27f4c83d0fe13f9e0d983889fcb19fc25085110226130a7f1c8470ee13eae17c87758d7a3eac3ba4fe185c6089418547cf905a1f3a7efc7e50fee1e323eec8470fb93f760ea855e9fb71ae41a482ef04d13f567ea86709fb31cec7ebc82d0ee93f5601380290af93f4e289808303a606227e8c1f7056a09a27e7c1d1010606227e6c3530db53f2e15982669f930ac413447f3905620b43f94fc7869207a47e2c2b304d10a1e0f4828704cd13461df84d09f8711dc1df84369f831d3441a87669f7f02bc05985329f7b1a2c3554fbb86a21b6a000c009000a000422e83e702363ee63d68fb7902e1c9a7dac1a90a653ece05c802c9f6317b47d7c6750b0e3eb635e87fd1f5720b441f4fa983d607b43384fa788f210da7d2c68b0d493e8e28584569f43197c33584cc9f3f1a243554b6594da0d345b24f9d8d6a1ae45cf4f9b89121e9c41a87c08aa70abc31244d188ee10ba265c4d10cc2132a2a8c6bf0d86157a2a5c5530aa21b6a2a3c54b0a8e1b6a7cccc7909be32027cbc3f709953e4e1dc8f929f2b06a42a684730a653e4e223846f085d3e4635e8387107620f43cd4f8f8a260d5436d4f8d8a261b6a7c5c6b1082617a42718f898d7a1f747c3c84710713e160f782669f0719cc34c85831f0320a43fdc83d0ff53dfe13c8f7d8d7a1d8440f88409ef7199c32c86031ef3142c36d4f778d62104c2744f7581f603fc0c3448f891e125c060469b81fe0562253c6730d0a1a6a252c4a5094e00b27b9c60b0c1a02aa7b8c5f1059218da7b7c6b305ce0d6c19b4f6d83de0ac41204f6b8bde10fa7b4c2c90be209e234bc6730d2d) (ReplayFast.packedGroup 6 0xa6c8b3516987260b728b3c6b50d720a0c13551658d6a11648668d7122c70abc3115161a14a02aa8afc047051245760f48210a2b71c5c05550fd819a031468790fd193545660788cd4a0a71ae48295157a0b20e328aac6b50d720a04136515382c206da8a8c053018a01e4032914fa1621c328a6c0f50231452e35c81ab22930ab41be51478eb220ba892d12501551e1635a8af90d6a1ae45cf87850df619a432e86ad218a0d648a08326a0bb09c487f47859236417435a81f90f0a06947fb904d004e451c57c81fb1539451e36286c10d6a1ae48a2c29922870aa413751418d6a1ae462547858d5a018435a86b9173e2be41729141108e1e1419d51418cf21dc417c810302551e1e41e8786a277014c0668193036e0464884d0750e8932e615b837c959702bc16e491ba0ba246c65c8acb19ea442462e8249048e33c46848cf30096079c897c58d042d44260938cf695972b2c884912ea263039c16e510b8f921c4e3cb8712a1c31bf441a8721023d2b2e565865d0d72199c156837d035e1332565cacb2262442a565cd010d861afc35a80eb01ce33fc677855f0a7a30da4abccf101ba0a4416b491b8df60bfc82e810319ee0ca44ab8129199e317402a8033123633e4885819f21c21c8441a86fd159633d4073913185560b72565c0cf00c9246e18a903b1235255e4ab8cf5159644be89886fb19ee0ca48854acb92ae33d436286c30206061c67b86fb06522b2c87580dd055a0a0c16b4acb8d6a26fa4abc6c50d86040c0c38cef0df633dc194905d0d5a1ad435c8acb12ae262c4be8385218a33e4121831519e52b2e36181030df633dc194905d0caa1ad433384c3059a2b2c0848bb2a153037414890a8a25b40ec67a5127839a061a88ec1d90abd4166415879c989707bc158826e923733cc1238cf48df71b1489781b10d86312c37d81870d6a26fc65c86550cce44b237dd05d0df6312c89786b516a6449c48d80bb223a416466a511da24e246c05780bb0d7e1b14883911306b206c41d686c30d6e1ad435c8225188644740ae818d22761afc362910722260d640d883ad227f0a4416d511d815e32dc35a801b028a44ec4df816919260a44047491ba24e1afc362910722260d640d883ad12361ad47fb8027227a33541128c43223a44ee35a8cd315f2080c61f85bf19d5449e35f86c5220e444c1ac81b1075a0eac48d83050612449c7fb8027227644f61558238a27706c436286c30d6e1ae40ad818d0d6a1ab4626832f15f244746238d2903f62a740468bf90bde44e634c91378d7a20a441e883aa26b06dc8138744a2671ddc3acc81f0eb144be37d910722260d6436286bf216644bc1d68cd1060a343c898c2ab20b144be62586fb123644bc65c81a51fee32dc0138305197a0ac411c512f8df6312c88391130d86195435a8667039a26fc896caf9098644ae0848c14a253197433384d29897312c07b8ff7224f06b485a5125902e1c6a85ac65d0cce1332625c6fb220e444c667810319ee0cbc625491b8d6a246a625c6b516a6312c7ce86fb0d6a0b9c1848af9188e42d417c51238d8a1afc0918127075544863118cec8df71bec7ce511b8d8a1b0c05d80af034a446c16b511f8d720e4c1bc46fb8d6a1bec5a9511d8d6e1ae40af815b0d8a1b0c013801b01ee084488dc29103192ab63758d508fbf20f43ef46fb85ce1ab435a8aad188e19cc34286fa955b0b9c35a8af90cf21ad45568bd320ba1ab435c83390f0a211c3b8832f1b3633dc0d58381056e0ab457c8d591aee090c17b4aada0ba1ab455682e722352ab635a905d0d5a2ab4172911b86721e663c288470f32446616683869fdb3fb43c2482b905a20aa88bc71d01551f3641e87cca22b19e417282f8a20f0e0c8838f9ca2271ad435c910716c5444602b910f8d6a1ae4886d0990451442e6798cf90cd2197435a86b9199e0c9c1829107161544261c98cf6a20f1ad4859835b17a53fbe1c38fef0f09441617282f6a20736bc2338dbaa1ff1ad435c90fea20306ac1c050ff84da09ac01380bb1fed43f60d2904ca1f31adc35c90f8a1f71adc35c80310066329466090f981ee05e40ae50f78d6a0aec87ac4750c453e667cc8c5ca19711a423290caa1e7092469450f1857643be35a8622a1db03dc8125005815e4012875d0eb21da32440b18c94a1db05a40b28cb8a1d732ec6778167192d439635c90e4a18b19e486250e98d6a187a873c0bd0c4543961c0832906f9438e68e819319c1431617290c4a1c3046407a80f1197142f6235846708c2116485e906707fe374286fd0bd0062018a82ac2b30d721ad4135826f04e2077c82a50dd8d6e1ad421990bd087200c403d50db904a1d3a86cc0cf0192315a86bc243048e318a86ac62d1a3d434e3a290b1904a1c02848c057048e42c2375d0632122432482d86b719aa1bac0c981a11a1e35a47ca90d18c5a359a848c6b90d6a01c467981ab2121432606990c91a1d1bae8318cd500aa416c86682a101561c6437587252182433e02a811aa19b1adc35a846708d6432e6b18fc31abd41be02a906ea193033c0948c66a18303bc07a90c0a18f035c05550c585ee3f8c19c50c3908e1e126e4c5991b9143068128cf2a17f02f41c050bd8d6e1ad47e18433194e112c6e050bb81a6033c62f50b98d6a2f4a85bc67905ee42d67f98698a1671ad45a950b18066)) (q (ReplayFast.packedGroup 6 0x409e05e80bb21dd1dae138805322ce0a246a88d29053e092401a82d100c642c43b54363a1fa326c2088cf3058203340c780bb00a61ad435c81b7204e1d1c1b188170eda09bc135916703d209c46a88d2904920b4287ec41119e601c416080cd031e02ec35a86b902ca06dc3a388170e1e09ac138803100f1409e07a8071204d0b5e20880cd031e014c1828cf901ea0b5c0b0913485af10441828cf900e203340c780af00a645ac6d8917b005e00c401a8ca51a6a023c04890a904e2113c88d8daf048e0a7422d900a85830334208818f015e014c35c838305820bfc1bc82d7060a33e403890fd22d636c48bd802f006200d46528d35012242a4227911b1b5e091c14e845b20134024034517b882233e407a80cd031e014c8bd516b882233e407a80cd031e014c8b5917b80ca412e82586fca2d702bc017803122b232928b2c0bb0d6a1ae484c515988a6024287ec4110d720bfc1bc830519f203d40c7805302361c8441a86fd0d8a1b0c0d8841103121ae417f8379019a014c034824722b2446a16bc3830d720b0417f83790822063c0298cf31ab601c407a835b05ae0584813c13f204e1cc216bc41119e606c405786c30d7e1ae44c0816302ca06cc65e8c9b1722011404884530abd0b061c180cd0822063c05780bb00a643f44ab8cf300e245343908727106a205c38486fd0e36459405582c11a5200d403182491aa20b5c8b5827122f6326a160c0cd015e014c1608063005e00c464d8289011d0b062088cf300e20e0c06680af01760b046a890a905ae326c1389187806245ea8b2d0cb1ad206bc6ad838522ca35424abc411031e02bc05d918512ae0b7467a4957831e46144ab80cd00a6453439088350dfa415c64f910d006209140315185819a091c14e901ea2f7059403c5173a2aa352a886c0bb1a5d43f61c190fd0d8a1b0c0d884110312255e029818f12ae453439088350dfa44341228247017634bc8acc0bb22cd4436066818f0176014c80f8063053a00d48b38d2e92af0334208818f0176255c80f829d22ce33d24abc4110176091c122895719e943f636286c3036210440c48161019a063c05e80530d6e1ad4679807101ea45343938725102e209438d8731027e050487e8d63089e10ca87ec071031e19a432e84df1ad206bc1938d5b220e0d7420a80aa8823063c05e80bb0d6e1ad435c81ab034a1044886917b228243f46ad8d0f221e43fc1378271004e00ac0ae843702c2358c0399159070a35448b99167102e326c3878078a2b3443c87e81b722761d1c8ac8817197a1c3c87c8079193545ee20881ad22f645046b4517b882206940d5818f017a02ec02986b70d6a1ae48a090fd1ab6343c865910f21fe09bc1388027005607a40ae84371a5205846b1807322f620dc38580791936459c6a88385053e460e124900aa2f71c5c3a180ab06c206da8bcc6231ae1443e0188033193643e465e50cb8d6e1ad4865510d8822450466a50e18d6e1ad486ec3b9086d22fe0c780af01760d9c1c182dc882306940d681ab031e02ec029841121ba334466e8ce7019a0a8c8bc88bf22f602ac38c88250e9e41ec1228cb7a2aa334a45fc1ab21ba337415181a519a2033420886690cba087419380530d8a1afc1d68cd9048e0e1445f8cb6a1bb069403090dd21c2033485d8d10a1c3437405d90e1048e091469750e18822063c87082a3203d41ee05d910ea03f014c83d87ed0ea608a40088007203d4376208818f0176014c35a86b921ba4384151918320f61fb43a9910ca0f7014c382872920f5460e0d280bb019a03148b38c96a00711b48015071a0e208ba870c411035606940c7805321f6345c06690e100c5437605d80af21ba0b728c0c6b71675346e68e8fc31a3545ce393818f227f014c08f50dd834a091489f8411035a063c05e80bb00a61ad435c838321ba0a8c8aa8d4322ce09bc64c81df00de45ca8bfd1551a1944fe05780bb019a0314686913f192d45f63118d24a1bb06ac8be44118356104418290dd048e09146bd917da2aa34d2818c0ab206206fa82bc0af01760b72208c1a50356014c36286bf19a2337406682a308220eb488d8247070a23ac65bc1a519a206ac66e8385035a339c8bc818f20ba402a208d057192600c40d68ce722f206ac66e82a3034a3344066818f00a602ec8bd80ab0e2e20dc3738715106a1d0437e8709026a1e1405786b70d72018c10f841102ba05840db8079070609c416b4411834a334405e86b70d6a00a407780f7086e005c65b8ce1082205a403d5057835a339c8bc81ab19ba0a8c0d28cd1019a063c02980bb22f602ac38a88350e821bf487c8cb70066018c1228cd320ae42a28bdc06f22ce324a8bcc6b70d6a11942348ce11f86337a86ec1a5035602ec02986b70d6a1ae418290fb1a2e033403186fd0dfe20d441b87150e421c2c86e809f053a35ec87f916704de09c4652802700f205840ae50dd8356063c02990dd198203c408d517788ca02aa86ec1ab034a345c06681ad1b6a063c05e80530d6e1ae487c80f7194a057403781610156119422f846921ba36ba88dcd7b060a336282bc161034a063c6698cd120ae446a8bac6b9055a4402821d0750e6134be35a86b9208634ba8b9c3670d6a1e443ca88250fda1d3c38e82310156164c236900322e30abc313515583d245528b7c4371b0545b63cb87b0a2d7) (q (ReplayFast.packedGroup 6 0x419e88884df1bba400c0ce807100a61ad435c914104de358c0f482a520cd44d622d805321250fa602983e8a243164c30f504b80a61ad435c914104de35a40f482a32096350a64fc0cf018a327a888c2b50d6a188c886c65d0cce11fc26950b98d6a1ae413780230d8a1b0435a86b904d609bc06081e9217143f602983eaa1df009406050df8046432e05b826ea1830aec31150b981be0a6285ac6b90d6a0ad4137802b0d6e11ec21b507b80a61ad435c8dd122820ad4068907aa1530a6c311509f88ea41fe35a907d856a188a83dc26f1ac607a415190679a76412e0558245006a1c6485880668e3f1c7c055502d99ce137c67050239bd6137c800500f99da119c6705005904a1ba2800c6b70d6a40027b9c53b0a3d34ce029811a9a3702bc05d82da824345040904d1387ca44a2680c2ff047132de029909e86131bcc1f5430386120c0c7c349579f863752411c2c70592283a388d0671b9a118c6ee47018e2a02aa377c6b70d6a1194234907c8c271adc35a846508d236bc7e18dac8823104415282a71ab510466b882a31b750d9e83f8dd485830e145df4121824242d2111d00f045504860908cd50446091c1228cb719b1088e0908cd5035e33740d48cd10cd2197419380bd01761ad4111910706c644848b28411199e01c415180cd031e02f402982c10ea61fb438e870501561054230846b21be3382160c2a30d7208a41ad8a028447048466a91650822333c03881af19ba0a8c0d48cd1019a19a432e8327031e02f405d80530d6e1ad4160822b0b260d9c3138cd919da166466f8fc319c2119c0558715106a1c241114367a2ca1044667807119ba063c36286bf057a0eb4889902719da184c68942c180a604840d78cdd0822333c0d48cd1019a01c4334865d064e063c05e80bb0d8a1afc35a87530fda1c7416083ad22263dcc89042c182421d4c3f687110447104466780710352334406680bb0d6a1ae4135916704e2461c649421f8d6e1ad4233846b1a35048610f822302420b0418286690cba0d6419386ef0546063c05d91110e9e20943c883668ddf091412386ef22fe3442377c245048e0c1405d8d2f0dde0e8458b46efa2aa34ca160c223043e1bbc68b82c1048e366c6bd83a110450b0620886ef19f2087c68b82230176255c16081210e02366c6809005204e36ea809c0bb0c4540162088cf900e245940c780bb00a60a942368d132236401411587530fda1c7405580c522ce3292802c6b70d6a16646d68fc31b5e137c5034d13854a014c06780ab0e3220943a7822b0c1242e2680c41119f201c40c780bb00a61ad435c83a12236033c14e90271b7611b4805827104d51bbe05d821f12ae0b041118411205a33bc68086ef082233bc038818f017a02ec35a8d1307263444067917d1a2211b482a4d01815e02ec1238d1322d23442090c21f024242d44abc1a9035e345a411c0af01760b746bd4727907a208c3284701a2ca03d40c78053204602f405d86b5054a188c6dd46ef8446087c05e80bb0d6a1ae4816837905fe1bbc152917c8ddf014c07a818f0dde41ea160cdb5205a3482090c3830446087c20886690cba0d64182832705821bac09089f5015e02ec12382dd1b19048618282a3035203d40c780af0176014c0908727102e1d4483d824705ba3442375cd03035233ba160c5172169088e10f841101761adc334865d0d6a199c6798d0f205a06a41938d5b1ad2088c16083638d6e1ae48c0835b1715088e05d80bd0d6a088c8bc42d78d6e2efa160c4df2026358a111c21f1a1e06a46b480bb205a356c15390cb082233cc038818f017a014c35b86b50d7209bc135802b03d209c421b8d291ac6137c5df8d59074235440679182843f0b0416b821f04460d8c17f911f1ab10d8e11182c105ae087c860841119e602ec89d816522ce326a111c2d70582087c0d880bd01761ad46a890950c461baa10fc1af019a10440c780bd00a61adc35a836312ae34043a28747104a205c37487010e4a1c6c8028063048e088c10f8cf51b1a01c407a80ab002e11941d9916ea00b063c0298005023534064ab8363035e03340c78053037e06dc0b08d010e421c9c41a88170dfa1d9c38d8751200a018c0178003000e00c48548d8d0a76412a854c18f017a02bc05d86b5053a0b44055822b04e2183c04786231969412e0578c9f22b2361a802c1af019a10440c78053048e088c67a8d8d00e214ec0558d87210643dc6cb4d01831e03340df81af0822014c8028d030a723402802c18f197b03d408d495786c60bfc0668411031e014c88f8cf701ea4554699904b19450d8e208818f230a0d8c67a8cf70726255a1b1c18f230a033402980f5229a44ec390816102ca20d44ab86fd194644341c983629947014c1228b37806a018a1b1cca3215234ca16bc2c1019a10440c7805305ae0d8c8c28b3719f235ec07a914d22761c840b08165106a329437e8065215200d469a4b3786c6063c16b80cd0546407c12291850cd2197419382c108222cdc67a915519e12cde0c780cd0546407c12281b1017a02ec02986c50d6e1afc35a807101ea453489d87270e4a205c41289570e361e441d680ab06ca188c09d91730ed7182c59b436385ae104416080cd017633cc6ad80f521fa44ec3b58c9a85af104416080cd01760b5c6798d5b21fa326c1b1876b82c2058c65e876b2009) (ReplayFast.packedGroup 6 0x16ec8ac4137a28204e40f1830100e2048402984dd1b7611ac6d1916b19621eac41287190156064409b85951a3a345c4bec2ad21dd165635b8f95207636c209bc1e3027213746dd846b00e204846d1916b00a60c0465887ab104a1c640558137027a06443d388350e1204d436286c30d6e1ad435c917f00ea00c403d84130b2a25f47ca8188996311ac1f2805319620ecc1da916f215e0faa8b7c6b70d6a10da8b5c6b905360a94208837d1ace0e4c0758fff9ffe0302658c46b1961368e0f1813909ba36ec8b5916f00a604e418086b7024214cc29a81e307ca13746dd916b085a11ac32e86650b7601c46d190a2a2df0f9435b86b50d7242bc21b802b228510b623583e50d6e1ad438a8719106a20943e087ab09120f9c1f58439076610b4857516b83c604e426e8dbb08d61adc18081210a6614d40388053076a0f9c3d387ab106a20943e087190912104c7ce8da3827a02ac14d82a522d504e60f1830108fa12046dd8139230e368c3168d7e9b47048405f86b903c60c0423e916f0273078c18084811b7611f423986650cba04e46d88da31b0e418c6b385bb0b32091c51e4da3824202fc35c81e3060211cc09c8db106fa0e4c6d1518fa0c646363168d7aa3131c6441287ab209504e68a08301090204e40f18dbb08f211f422c86650cba16ec207813d22b3428c2cc862d1aa1103e86e840f22b1437615082a51aa104e68a081e3060212046dd847908fa11cc332865d0b76462486e918b066a078c65281392076064464b518b8d861b0403a843b08ae1ae45ba518988b201c409e813b2316462419a813983c60c042408dbb08f2116409c8c9aa317078c18084811b7611e422c8d6302730a9409c518980620ed421d807b0e1a20943d58cb083c70c040f180cd019e0314068917f2301461e239847d1b81460e02e82ab0181460635b8d111f2a361a8bfc6b7195e3e5419a8c96995f0cd4657517b866a32d22cac3e50cca197435a86b90b2a359a8b3c06921a606fa8b1c6b5173132f60298cbd19d90c1e0cd8071060d4536059913b817e0b6a86ed0af214531262408b98961711cc2408de483c70c0435b86b51616078a59bc6b70d6a2c2e23c90dc83c7066c18081210d6e1e4c58581e30e221184233805f1ba245048078f95219a0c1468e91851b060aa464c41e3a2822c2c15380710336014c0558719104a1c9409c81e503c60c1c67041e383360a9c038805301561c64412872503ca13840f141e580a632f466a41e3854e014c0558719104a1d3c3928715106a1d9c1ac86690cba1ab435a86b9064e44441238b3704da09c416891070c12088c11781e3060a31240f24b378e3220943a78715106a1bf402981df03d208a41828b3719a54446029911b023e3362207c07100a602ac38c88250f560ed41f3413980e2014c055830102421ad435c82a922aa0cd4135826f04e2008c0ef81391932103c6de4c998d861adc35f847d0a66030407580e70abd103e38b88370dce1c5441a870900e2014c69c8ca7006a103a09cc07100a602ac38b88370dce1c5441a8709193200d48888d6319360ed409c511180a61664122822299331c5c41b86e70e2a20d4384807100a634ec64c83b5006204e609c807896170c043c983590d6e19a432e86b50d7237748a08d712222116c20a8de5064e33b47ca910701ea0c146928b0b027644ea888d1411ae20d64208907b833601c41838ceca0970ed4658c05307cd314e38a88350dfa45046b88ca322e52e6615c86228f27120483f4753848e1d36182901e8e3b0a7c1518d508c57014c35a86b91abe35fc15a826f048e077c1154597a13e41ea26ec6b522c50c1e07a830520dd0c0688884dd1bd61ad435b83011f8637142358071228235a415285990c560c1c6da819b0b2d18ae26e8301019e45341548d8c8b2f45046b486b50d6e3f0c6e28597196e091c6c645978552412a180c4dd0602033c0628d8d066a32c22cac5bb0b322e6219ac2a922cd0c0688884dd1bd6375423383011b6a0c1e038812100a61ad435c91410566405c6b4826f07020df413882a503be07a417f83831a86091411487530e9a1fb441a871d0ece02ac16881911b1a40ec6904301a28213746b491111bd6119c038819b00a60a9c055871b102e1e4c2708c530d5a45ec6c682470c560cd41b48f9d060e0c042e58f86866b18ac038819b054e0cd40f285970b2a3e1a8bec719104a1eac84b517b8e2e20dc3738715106a1c2426e807100a61ad435c82a922ce09ac1378cb104e2077c018840fa0ce01e420781398272005a8bcc44f086943be877903b1a3d2ab65568d58a2df36b41be83931b3945ae09086b91ab645ac1be50ef8d6e1ad423780eb21de10da26ec6b50d6e13747e19128a2d70e4c6ac4dbba0b636ea628c6b518a1453609086b50d72030c06780c501a209bc01180c108de361c8b38caea0cf00c403e4c51937e18244de44dda0ce0a6c88884df200606740388053056645041548daf1ac6360c06780ab0e36205c3c984dd06d20c1481644dda222400c038819d20ce0a6c02984df0552360c06791411ac6091c6ee82b31b5e453462884dd0d5a0cd40f283f7215d07960558719104a1d3c111822f03ca0c1c3158f86a2d302cc16e506789be419c06780c51b06459c654514da222137c8a68dd11bba0aa48acc62d1b05453626f8dd101a2)))) (q (q (ReplayFast.packedGroup 6 0x43a48058593048e44d46b1500f824202fc35c838105fe35446978245211504e623d80bf03c601c402986b50d7209bc0f481391ab635ec69a829d048e00d482f413983c601c4029871d027202aa0f1d14103c5367623f8d9c9b7b44240df4cbd833606746da41e3824219a432e86b92146078a3d8c6b7196d1dae29d8c1e8e2741c405541e383c61c4c6d880eb026e04843b584dd0f6236b44abc05f1b451ec66dd8fff1ab51dae0f187131b62356c09b86b70cca197423884751b5a16ec65b8dba8e27078c09b81210d6e19a432e86b503361c4c22c87b10a66137429a895718a63f0c193900f06c632f486683050ed532f635b8de5197a3e543908d25106a4562629c6b70e223e4c6e049578d6e0f9423587111f2637923d8c6b70d6a1ec48018deb08d6119c4ab90aa8f63116426e47138336078c03880530e261ec426e841101561c64412872503ca1c4c0f187b1033601c40298121026e137420880ab0e2a20d43a086b70a6614d4334865d060e338c7ca832719a20d8c0df47b1826e1adc332865d08e611f42408b0b230e36f46b3471383c604dc09086b70e261ec46b380eb1206368a3d8c19b00e2014c0f1871309ba1044055871b102e1fac3d8805f0242314c6ef909581d6368a629c19b026e148a3d8c1370d6e199432e85bb215632dc62947138336078c03880530e2610440558715106a1bf43d88d3908e2359c8aa8ca31a811ec60cd807100a602ac38d88170fd604dc332865d07ca16ec85481370d6e1ec465bc59918511ec60cd807100a6314c0554713817e066c0f1807100a611ec23a847f1ba2359c6e083b5054602ac38c88250f560fb4216c6b52241078e65b87131ab6078c03880530f621374208842c9fff1adc332865d07ca36f62cc85bb18511ec609b807108fa120423c8dad1b7636bc2cc83b50f6244d23d9c8370f651c4e3898cb788b21174230845b09ba4002389c1e3090a048436186b70d7e1c4c29984dd082232dc02f90ef0abd368e15480c0996f1374038819b00a602ac38c88250f560c246af830719bd0c2602983088e27066c0f1807100a611f42408479082202ac38c88250f561c4c6af904b1ac51c4e038819b00a602ac38b88370f661c5441a86fd090211f423c81370e2636f47ff8da3082d1c4e038819b00a602ac38c88250f56314c2cc9155196e44d41228d3a83c704dc03880530d6e1ad40f1909522d643946da8dad033a3f0c6d784dd082202ac38b8719106e20943d987250e26004c08d8cdca2d71adc35a845f08b60d9a872c19b212a078c09b80710242014c26e841101561c6c40b87eb2156017c8728d690a3e14ec68790ef8552039c06050e580e2066c02980ab0e36205c3f5813721dd42ae35b86650cba1ad46e685bb215630a284ac1e3026e01c402986b70d6a02fc22c90951b6a36b40ce8fc308fe36bc20880ab0e2a1c5c41a88370e121ecc38980090d6a1ae419a826b194a09c421d807ca12b078c0298137212a1164038819b082202ac38d88170fd643940cd845921df0c1c2918ce6a1cb066c22c90a98a4635a269cc1370d6e357c8aa8d39048a28ba84ac19b08b202fc03886b50d7211ec23f8dbd1abe0a8c05587150e2e20d441b87090f663ffc20b8009066a09ac653827100f93ffe21d8335194d368e029800900ce09148aa8d3883c701c4029845d03c613742088fff1b6a06746d14fff83c61374208845d00e2014c0cd8da381561c6441287ab061132c619a8c9a86130f941f383eb07660ed48b790af1bb9078e22e807100a6078c6da8d5b033a32c46dd84110b320c22658c0bf08ba04dc03886b508f636bc1da87b113fb448489a47b18f5220dc3d98713882e10ec2cbc3351949078e22e807100a6066c0f1841101561c6441287ab0e2a20d437e845d0603014c4fe41e388f6066c05f845d00e2014c35a86b9027202ac1518597076a0cd413583e7193609c43d8843b0e26419a09cc0530e3220943d583e7033601c41da8596826f048435c830103c604dc06180cd019e03442ca9181055a40ec1be8d1f072611cc7ff4137a28204e409b86b70602368c65890a921de3e548729094a2b31d040df50e58566048487250ef80e21adc35a8d671b0e370467182471f8606646e8846720a942a66589085824242a2658cda30c0e04dc0f186b70d6a36b46588fc32205368e0f18da31b7504f68788dba8273450424286b70602048409c853303c61b0c35f813d1b76118465890a921ba157c3168071026a418466c80f5210a41ba658c411196142a6334865d0d72428e156837d070240261c983229963078c0388053085b337407a8199205104f609c86b52152078c09c84dd026e1adc35a90f11b5a04f47e1845b1b5d04f60f1807100a6356c6bd824719ba06648044137860204e40f1807100a604dc216813d22c636ec831846b1af61654150819101561c5438c8835104a1bf43d589fd80ca00241f3413d885a04dc1f2813903c60c0403880530d6e199432e86b91b4636ec2dd846b196243743d588250e3202ac0c8813d2302428c7ca8d0f0b32091c4fe50a38cba0f9433285bb1ace166485145958d6e16526d1c13920fd16566d88f951a2d10b609b813903c610b48b1918f1b7510b622e81370d6e0c0409081390a6614d40f1807100a641fc6dd90dd0b2a04f405591890859165632e83e50cca) (ReplayFast.packedGroup 6 0x10dc23c84d2845f42d4870806708de11e465e8cfe83c745040f1862b0d6e08bc0cf8195061233646768cd11f2a41aa117c62b03c61bcc20887130dca08bc3a98138845f078c208862b0e2619a432e832700ce1e14117879308ca119c20a845b140e3792117d0ff04e201cc35b86b90242057c077902f02c21b9402980ab0e2a1c6441a88250e121bf43928fff193e08bc88780791936018c14490f2845f01cc02980ab0e3220943a78715106a1c2413880670f0a091c805860906c6088c1178413000e0784182807d19a60a246494c9f80a633646c98d508e27019c6858cf519fa33cc03984670e26067c6674713848e033c033878500a6333c18286090e2532661c281b683c7078c83f4c538e9a337a3a9cd630ea63382372c121019a033c8438c9e8c5718ac15487b08c574504315806702421adc35a86b90de61b947e1843719f600a40af46e58de632bc208862b0242314c15486e498a7019c3c2812100a633ec6858cf319fa017c039846722aa0cd41548c9919e2325418481e1048a031430482228de70f941bd46e58d8a1b0c35b86b918a518ae03386e50de602fc09086b70d6a1ae4689862b19fe11c467d46f3817e019c09086b70d6a1ae4239862b19fd1b968a086e50de60c2465784111f811bce05f80b9024232643794fc1817e048435b86b50d7218ac7e04fff80a633b46c98d709f83034422c80bf00ce014c35b86b50d7233ec7e18cfd22aa0cd4135807319e2325413880ab006a10ec852807c8dcb02fc65781210d6e1ad435c862b0dc9367635c80bf0d6a1adc090862a9b270c1408c4d3999c234be1828b4e8dcb45040338d0b054e034422c8cf30b32019c0299155066a33c464a82450dc932f60338d0b19e616641f2865d0cca16ec15380d108b2014c184891901561c6441287ab21f932be35a82af03c6188a629d02f02be008407b80c101ba039c0c64a29a07e1bf24fec47509b91ec603381210d6e1ad435c862b19f11bce03381210d6e1ad435c8cfb0c5742340af4309833e068c67341e580a601cc3799134826f1e943d1838c80cf04dc03380cf018a034418481e50c5645044fe8d7f00ce033c514462ba282019c0628cb1061245ec0908137018618ac7ff8957215518ae09b8067019e0314068830903ca199432e84710b761ec469c430980ce034406781210c5611d426e830894530ff46c947a78e5e1ea2315c06701a2031406781e5995e361a0f1c4812219019e09b81e303ca019c315905b20c61e4c3d390cc86cf0c9c16bc36305ad019e0f2806703c604dc36286b70d7e1ad431590030f2628a4503846b08ce0d9c7ca8c53075a087c7e18daf155b0e1416b43678d6e1ad41b34a078d8a1adc35f8dbb1bd645047ca8d71075a34941238385140d28a60f280670d6e1ad46f2846b08ce314c7e18dd08f27420c6cb462b83ca103e22c907e8613361c15a90b883cb078c09b830903ca18ac831840f0d6e28ba315c30900ce079415d90f702421ae41c082ff06fa0e0c02986b52282405c1378d6704e2077c123829d1f8107968a080670f2601c4029862b082202ac38c88250e4a079418481370f4f1adc1238a2e8ecf02ac38a88350ece1ad435c871304460bfc0ef836304da09c41684793833606442ca8cbc8c57427c18480670d6a1ae46b38db105460ad4137826b0336077c138862a8613019c0f181370242361c18487930f4e35fc23882b321711e9e8318d511b2e1adc332865d07ca16642dd8a29048a0acc697479386120d6403381e31b0e181c23a813c8613078c03880531af6066c1848d97054e02ac38c88250e4a45046bd819b22223542184c06703c6427c6c3406780ce1174230845b22d61e4c80041398d6e1ad4840406780ce04e4831900d0c5a0c22207c24715590c260f180670272418c2078071026a014c6a8830920c202aa184c12100a61ad435c8719104a1d3c159826f070234bc0ef82ff048a08a209cd14100ce0c2409c83090c5a019c208907b1ae118ae038805301561c64412874f026e091c805822905fe0d8a184c1e300ce01c40298d7b1b2e066c15391410156354438c88250e4a4442033c06702421ae418482bb070218ac8b183151b3918ae0f1862b21e201c4240847f1abe3714123819d20a918ae6bf847f21e10c268a0806720fe078c03880530d6a02fc240847f197a357c6d682a301561c64412874f224218aa033c1e3026e1adc332865d07ca1e9c0339063201a16ec3168cb71aa1019e8a081e30f4e019c038805308220c24055819b231a36ea184c719104a1eac18449fd87ca197433285bb0d6e354465b8d968f4f41fc033d14100cd04e63168dba80cf078c033840f0272066c6dd862d1af602fc0298d511a5e403c2cc82450de104e60f180670272103e20890dd201904e636086c503c61ad405f86b900ce09ac13781e9053200ac038805301561c6441287ab0272103c8258ddc82731adc35a917880cf02fc0f1812100a61ae42408067014a067465e8d691b1a0df41c0824707060bfc05f86b50d7209bc13581df04e23f02033c6b9017e04e423d81e300e2014c35a826f03d241c4845829d1ac634a401a824900ce1bf441a87a713f9422e05f81e300a635446c18d2f076a00d412280670dfa20d43d383e6a0e31ad405f86b902420df41c1826b04e211ec02980ab0e3220943d5874f201e)) (q (ReplayFast.packedGroup 6 0x1c40cd871d0b2e1c64412874f0d7e1b141d686690cba0c9c16b84df027a350c1218228966b019c6338c5f2176435c02b838520151dae03386c30d6e1afc6358d111b1a036426f80c108ea156c3b58d86963f04a46cf47118cca197435a83ff08121c42503c1291b491bae0338c6b0dd636324bec30719a125ce0de898b130a1d1c20a912490ff1c6c05547b18cd219746c6836789be0d9a3c2c45b218d1c462db861c8de70c1c64946eb89be04a4372c6c50cd2197435f831f07520b5a315c55f0a65165e2ca8d871a3e377c06991768b2b116c05580d701aa344226ec3850823137c29d8bb88613197435a86b90cce1b9405d818f061233e467e8cf300e6015c15190271a16455419a826b08ce33c464a8271007210440f180c70dd6145c266441180ce317421d840519fd0c2603384dd06121ec4638430989ba019c1848c7908023762184c62b0822137437286c50d8619a432e83270b2a06a48aa833503120c241ff807100ce1adc35a8c6718b6322462f8c6318ae015c182846700720594063896b214e104c4b143098d721b9405d86b504d609c436286c30b2a06a419a818922aa19a432e83270c561374038818f0cca1b041848457080216cc6f78b370de6165c1828d67231632c2379c6c50d860624628813b21d6448c16b45958cd21974193862b09ba1b940c780bb0d6a1ae48aa833504d609c42ca83ff0dcf019c35b8c6718b63e641828b3a8b2b0f9403886650cba0c2420085b30b2918ae81386e48b2f1ae46688ce31926059421d897289bb01c437280bd21361374388862b1b5e356c6dd8dad22ca0ed42cc8cdd01ea165c8aa8d3500721b9a315c65d0dca02f426e86650b7619a43c286f30dca02f426e865d0cca16ec84d807101761b1436186690d6a1ae41939129035221fc8aa833504d609bc0c4827103be25f45038d5f19aa343c6588d29076a03d40b28039018e005c3158078940f019c1828c5b081233aa4bec06712fa319c2048d6c92fb281c4be84091b91281e35b86b916122cd409d896892fb019c63a8c5718be16640b2896890ff019c64484091bdd1bce32e86e5017a137433285bb0cd21bcc3c2cd631bba42bc1938d388de71b9405e84dd082219743348327225206a419a865d0cca16ec388909b0d8a1b0c360845703121bcc3c28d671936343c21d8165132d1e1636086c308ae25f443f87848de701c46f2917b22e6349421d80cb0072429a372c0670dca317437984011a111bce3728caf1a1633cc67c86690cca19742dd8cfb0b320c9c6978cce8dcb019c3728c710de61ec62008db88de71b942cb91551a6a00e46ad8057195e440c6dd8daf00e21ae435a82a904de077c6d683b50b32337407a86e7802e1b9c41b87a921251b960388caf0d721ad4154826f004609ac138833522aa066c37287b10de6281a2cac6c10d86115c2ca8b1f166e0c146b64b378f0a18248594b1f9ae20c1435b8de522f6408c21d8b1a940f019c1848c788f6303ac23880c08de71ae435a82a904de008c37280e307e20302184c0671912119c633805706111b9665784110d721ad4154826f00460cd4334865d0e220c9c89487530dca358c6708dd11952032c18346e58d821b0c19a845722aa0aa435a86b904d609c4137802300e2066c379865d0cca16ec388909b03be1b943d8897d1962359c694843b019600e46ac90a70252343a4bec6c10d86115c1828ce31926337c21d859917e91ec619a878510fe32c43d88d668f0b1adc35a8785166921fe2cc8dc1194e1ec621d8b248f0b2d342098b1e8dcb01c46768de522f645cc6e680f50dc91bce388909b00ce31e418486f30ea703ac389c47301811bce32e86650b76019c35b8c67191231d47cc8cb68dcb0ed401c843b019601f400b862ba00a1c322cac6c10d86115c35b902d19c6324c21d8be68613019c6338c7f18c6315c15180390876032c0f1d16100f904f626f902d060a35a209cc06718be035463f412189be3692033d1410272048435b86b50d72019c847815e80cf078c09e8097014a04e4033812100a61ad435c8cf319ea091c80b82b304de09c41be838103be410209ec13d061245042ca43098272048406680d1061225f43724595827a048435b86b50d7216540af80291b3a10da2cac13d03c61ad435b8fc30272019c332865d19e633ec67a8247216a416c2dd846b0b3221fc82a413da28204e4334865d027a0c243728363a29640248ba4309819e033409c8067225a33ba09ec13d02720acc35b86b90242057c01386b504dd04f60f1813906b2019c67a8cfd19e60c2422c846702790c26123806719fa01cc82a813883c7421409cc06702421adc35a86b9027233e40af802903c636bc21b80bf0f61078e09c81e32282356a117c0530156014c38c88250e4a340408c41e380e6019c09c8cdd19f21adc35c812102be03dc660902f02c218ac37290fb1af6424437f88370e16078c0d081931b6a345c2ca904d194a10ec03d41e38c5604e46bd806719ba33e435b86b90242057c07b8cc10dca424437e88350e4203bc69941398c56078c09c822f0d6a1adc7e181210cba1ae4333836321c2019c6858cf508de41a2117c47b22c504e60f18139166e0c2209cc62b0e3a1ad435b81e31f86103411781391abe033c1238c52845f078c35a86b71f86048432e86b90cce08bc1b1c15f0052) (q (ReplayFast.packedGroup 6 0x10243528330823709ac38e80730b2e067c2ca87150e3220d441287c10e4a172c0d6811b02c217240788cbf198a331c66485370912034c65d411b833e09ac35b86b902ba03bc08d45cb84d61adc35c902f02be058407785c88b2b01cc2ca80ab1b0e034c68f45c9833e1c5438c8835104a1d043928119060a354468790c91931165e6688cd9032a034c1c280ab0e2a20d43a081bf036e339429c816119ce06b4817455b85ae04d437d841500e61c7413580670d6e1ae46338c6b2176316c62f8305033e0e1405587150e3220d441287410e4a138462c80f722a60572270c0f1023104e68a0813889bb037416e446780520f8a216c32905b910460d68752827304f435b86b9027206940af80270d6a1ae48a1436786ce0b5a184c30919b5103e0338c6e827304f409c806718e21b1436186b70d6a1ae419a82a904de009c0ae818d024e366a1bdc37b05ad04e609e86690cba0c9c09c80e30d8a1b0c35b86b50d720cd4154826f004e05740c6912305b90ffe1ff84ce86f7104c66d830916490d9e2098b2486130c146ac426b80aa015c66a4139826a1bec03386b718ce31e462f8c5b00ae0a8c0398195060a04e4644846721fe455419a827118c6315c063803903c6104c59d413980e6015c03386b50d720abc4fe8c7f0272116c0558719104a1d3c1359099046109ae157842c827b450409e421f83ce085a0efc3f3099d04f60ef813d19ee019c0948c5c83bf04f467e830919f21c7467a86c50d7e0eb467781df043e09ac685906919e9087e67c8cf31236087c20a8aac843f034c0ca805700e602ac38c88250f56120435a861d1a12164c2d0909319f5077e184813d19f233cc38e8cf519de034c67e8073032a015c68186ef01561c5441a8741070a019c62e821f03bd09ae0338c5d043f102468441df9a0633bc0698cff0a7606fa09ec13d03be366c033812918e1077e09e83091b5e077c6dc806718e210246dd8d7b0c5a36c20efcd5b00ce31c40ef826b043d0b0615a862684d71204388421f89021ad480986c30d6e1afc31541dfa13e345c0c880711af6034c02b829d1b6a1194055871b102e1fac26f8f731b6104f609e83090d6e077c1358f95043e0b0483c8309027a077c35b826b1f2a0d9a160c2c11aed087e10f8da886cf087c160812900ce41b2135c1df04d6019c207426b84d6077c03384dd140e3202181c60918510b06033812918d509ae35f83090d8a0ea40ef86690cba0c9c09486e6843f019c80841df86121b14334865d0d7e0eb40ef8d631b0634741c2832719c20c1458b41df83be02ec35f86c506120eb409e86690cba1ad435c821f0a2e0c9c135859705120b046878d1119a23434182824313e90b0613886690cba0c9c16b84e10e3a066c03886ad05820e140699113082a0d9c2e585c906f6313466a8303162d0dee02b900b04862c5c1828cd286cf35c46a580570486402a160c6690cba0c9c16b84e10d723544627911b162e441c7c58b0f05ae04ec4b7808d1649087e35f86c506120eb416087b083bf1afc3628309075a04f438e819b00e2019c35b821f18f2358c6c18ddd1a3a015c1c280d306ce37540ef807506f614cc2088747102e1c6c85e80aa86f711642ad41df9a3a1b143618ca90312077a1b3cd1d033601c435b86b9200602ac5df8b670e2a04ec41a8741036d087e35f86c506120eb409e80670d861adc37282c1043e0d9c62f8d2506f611cc86a43678e3a066c03886b7070a034c1b38d71219a1bac29984110e8e205c38d80ab00aa3352375cd7108e643421b3c0d3070a066c03886b700ae0d9c23380ab0e2a20d43a0855b082214ca2adc0570d6a1ae405f847304d609c4144862d2016090c6a0436780ae034c1c2819b00e21adc1b3853308221d14412872519da03d46c944118a6a06fa1b3c0570d6a1ae405f8b0b04d609c414490070486352a10fc71d0d8a1b0c35b81890b2e02fc299853506ce343c692821f192e03244be4367833601c41c280d30822326c0b2885506cd10460cd807100ae0d9c0b28cb508ce1bca1b3c6b70d6a25ca160c6bf0d8a0c241d6813d05820d9c20884dd1ad10d9e35f86c5075a19a432e83671a41104635f86c5075a156c0cd807101a6015c38e846701561c6441287ab0d7e1b141d684dd0dd60ffc20846eb88ce015c84b8dc48ab737ac26f8aac8583019c35b8c5f1f320b02208c6bf0d8a0eb4361855b082243546924411870a104426e862d1bbd104635b8de5082237aa372c6bf0d8a0eb438e819b00e2019c36186b718d635443c98d9709ba3634372837b8a66157c1ff837a8dcb015c239847d1b0e35fc8be85948b2f1b1436086b50d72411413544dd8cd219741b341df82ca263a09ec067027a409c0ef840f963e31e20efc6c10d8a0c2435a82b50d7209ac13781e9053204f406d80230e3a066c038840f018211d4240847f21361bac0ef812902421b920efc6b9056a1ad413781e900ce319c7cc906521ae44843b3413d8d720ad435a826f03d209ac13883090e3a066c038813d1ac6360c69d8d1d00ae090c1c280d3081e402a09ec3090d6a0ad487386c10d8a1ad415a86b904d609bc0f4829903be008c138871d033601c4033840f027a120406080d9166a31aa09ec6bf0d8a0eb438e819b00e21b0c35b876b166a0364060847508fe156c84d813d1ace343c26e8d68827b) (ReplayFast.packedGroup 6 0x28a40314c6f835203a43894c6b80aa1ec47dc811898cf00dc02a80c718c61384102870898c705a403c4365853e0e141b24c5f8cfa085a62ec5730b95316e14f8385222e09ac1b24c598a1a063262bca2900c9314e01e809098a314bc25484f889e713cc34d455d8ae6188a2abc55d0d96155a3a1c0790e8606e2627c4a90a02149427c4c4d81ee06940b981568b5700d4031437b8af60dea2d3c5a70b5619c25a6c2ad07262c7a59bc49d09c52cd60f08ca3203608a258fc0eb05b92c2e22f8700873f0e7c36d4acb9fd60e1a3ddc4690f752ab615782da940f15340ee49fd86de03024bec2ad035e1d4a4b9c53d09111d0e8568742906b120441a491b8ae616da42ac2e5066d211e17f8376908b0bdc3b9879b070d210e29e81b89083433c81082308fef01a43fb86fc907f1c0438f86fd22da018c41ec00907cd20ee3809034906f058408b483585761892416c0230421209619983768fa31f440344821866604fa40fcfa90431205e0cc80f5219d20562f686ac90230aec1be480b8f821222404c5fb0db520167d685828fff01e438687fda162018a3fbc2050f2d1fd606f845301251fbe83a90ce8fdb1af43b083888fd70ef43f2c3bb0ce11f6e0ce87008fb3018c80e86a48faf0aec1bf47d18dfa08148674769819200e413987688f931c8437247bd893a12da19ac27106690c963498326863b0c743318324845f017411747bb833a40aa1d3c053074d1da6037876883c701bc0f1422380ae088a3dcc0c7214d079623181e48de3016437847b588da148a183c2a3060d1ec623290928f5701bc8a847a58cf63ef23d1c6b91f8d13860c984e08f2f064c6994795832646121f4c45d07d11e4e03790668f231acc862406380a6018a032c05300c901a602980688ba31abc2e845d38d5e174a2e7c6af0b9d173635785cc89cf1ac427344e38d62138a2c2c6750b0904fe038813e8453015c114407d80de01f20a0c0710281050e038814280f301bc03c441980e610621f3c05907cd0fb602c83ec87d701641f5422d80ae08b2118c057046108ae02b822a823b015408e411f80aa047a08cc0550231105e039841680f701bc03d407f80de01fa3c7c4871ed50bee33c82fa85f319e417c42fd8cf20bf225ec677097912ee33b84ba897319dc25c42f78cf20bda20dc07308351a663398698866f1acc19b44e98d6213a2272c6b109c90cee359833a86731acc19c469d8ce61a7225bc677096d161e33a85868b0319d42c045838cea160a3c2c67b1f491e0641687808ef720b43fe46ad907a1ab23b5c83d0f711d7641e875c8e7320f439c46a7904a1a9a3b3c8250fad1c0641a87008ecb20d440a47618f4a1e8a3adc7a50f1d1d3e3d2877a8e971e943b247478f4a1d6a39fc7a50e7d1cf63fb87f48e5b1fdc3f247258fee1f42390c7f70f791c763fb873c8e37207c4084719903e202238bc81f0f751c5640f87fe8ca3211c3284711908e202a385c84710091bee3cb87ee8de71e5c3ed46ef8f2e1f22376c7ed0e951bae40b87ea8dd3205c3ec46e7902e1d1a35ec8450d791b9642186bc8d5b20ec35e46ab90821af2354c83f0d7919464108650802f1bb400b46a78dd2005a352c0f500aa414232ac05d227918ae33c91048c2719ec7cf45918cfa164211cc05d0471090602e8240847b017411e423b80ba08ea11fc05d047d0d2635c83488bc319ec35244c38cfe130a27dc6b709f513f635b84fc89ff1adc27f44f98d6e13e22e5c6b50bc1172633d86a68b6719ec35545978cf61aa2090c40d0241165602e8f6c8ab7019c63c441580ce31aa1d7c06719090ea62ff86da874f14f48b3437b8af200b21b3c6e30db50d8e3bb8185903e1d820c1c1850db2060a19ac29f01a60e141684309a0ea1e42181c533095213fa135c7ed0f2904f61d786cd074d048605586690cba0d8c055903b0d8a1b0c19a818902420c2448d4121815609ac15686b9070202f435a90170c4601cc81d818f035e455419a8271027a0d9c82d86b702420c0a09ec067027a316a090c0ab055a1ae41358381035e447c09043678cca19742d984010b7509ae334865d04d60c8a090c12119ed0c2635b86b5185a3e7435a813b137d0b5e3cb87b484d702ac35c82ad07262b2c1be413d80ce317462f8f9918c6315c07a803902ca031c03c81410e1204e641a872c815702ac6cf81390156366a09cd141027a04d4334865d01560c8437d86bf02721b141d4826b0d6e069482686c30d82199c184836708ae3e54266426b8156366c09e81390156103c13581350cd2197419086fb0d7e1b141d4914106f509ae09e80ab04d643e4096426b8d861b042028456823701bc0648273007201e2055c139027a019c08d812918f231c403981a5205e05cc0b0904d00ce1adc6358c5b21b2315c62c829f00aa067c01b905d00f21c2c41b87170f0a02ac63f84651f2a320208dd141027204f4033826b023633746388daf1ab6345c6bd8193024e01cc069829d198203c416b902f035a36d4309902885af199c6d98d171ab60a740338c71032609ac32e816105ae0ffc6d842d781a601cc3c2853d206e1c5208dc26b0272019c08d8c791ac6360c8718d1d19c2049c18280d3070a330c27087211ba620d43a081bf0a7a10146e8411b827a04e4334865d064e1afc36283ad05ae04d437d84150ab6049c20986550236))))) (q (q (q (ReplayFast.packedGroup 6 0x458e0c981be8ab737bc82641218242156a8b0c14f05d20d228acc64305f145563d6909d1f6e428400590cea2a715942f38582a2a315ac2c8514b8cd6197c26750f7a1ee38728a1c4f50a651ee603887b8a27b158c2c0474d85461d322dcc68f220116d62dc865f0b6944b61028118a25310942e54417876a105a815c1992055449641491238ee60bda890c2030c55417682e869ca23708242fa858698eb00540038c74a1e70d3c87951138dfa40fc1f347a98f5201ea888c6010db521161718844a21f1dcc3cd910d859a0e32884c05f099d243646382251219389e12182451c4d441e69a9105a0a20bda87dc0b9016a017c87d51038d16440602f90fd8942133a87dc4cf095214ca2aec5b70aba16e287ccd93017202d402f85330d1612a426750f7848638a269dc3551a7543ce283814f030d43c63b982f8a1df02dc05682dca1d7141c36d50e9a01e4452873c247048a3bba872c01507d9438e02f805d21c315ac2db46f18032008c10b43018e061eb41804365832a0d92186c6f10455066e0cc819b061943767f58388a1b309bc13490d585d243461a68348a19b0784864c2a504551ff624487fd0f89431e05980b10c4d431622790bd877210ba85dc1f104713e361a78f8ca173137c0a150b380aa068488b408f81b605d404743c389560f0c33850af815a0ee4026802ca157067c08c50a98a0a107462850a783a61a72852c5d90ce1428e1aa818918b2427e07b815e8bb311ec2ec83c308611f8e38d87e2a137016c0ec812aa13320a43fd8580a12f1ae41a586daa1271284848c6930ce13eee3708fbaa11f15942c050118c82190c808508da11a1c542c1863f0c9a1a647f982faa11b1ddc41782fb2117190c34c5087834e35ea842c64b0b05420e40d8636a1031b5c36a907f8312061c0228092850f15b414385caa0f71c8440050798d561c5c22250738d2613223e4c7c90f1d173630485670b9941c61e483db0059119e00d846684ff17d40ff82c504fd41b60248094a06f19e481b4f2f8ad60fcc2db4eab9d563c1c1828f2e9f0f1a1c2b38f86a0d7158c33a8f869aff35fc2a0506983b204b2833c1d907614196248855ea0c71c9425b50618a26115a82ec8290ee6445282dc2f90e9e20cc34b505582063372828c7150eed413617182f8a0971a3c0ef504583f6410617190b6a077142467b4d1d9a3a1af281bc7750c5540d6342902f8ce644e2816c82b0d31337633984d50dca1aa43928cdca0531ac435e502788261732271c41309c5408e24e84b8a04312843459017899e0fe42f050138826174a808c4b905f2403e3a787d2a01b145c272459d8b3a19c2805c6ab0dee18c240ec81d0d55402635587150b01401e2b58670a00b33042e750038d561bdc31a4e998d661ab273fce9902ce39fa800c5ef0dc937be3a78dee9fff127426a84a71f8f20a43e684b68df31be44194fc185ca3eaa7dec4a909fd3ee60188065229e1e4a1d5c1cd07553e9624e91151f3f1de439284ba9f3b1a2c2cb4f998dee1aaa7c0cd0d096d3dce35886ac9edb1fec35686450b053dae34586df0b2d37be41986989bd70ac46f2c1ef0475374e1558dd29bbf01240494337a1860cda6eec6c70d7e37660fa8dd583ee19c26e9c1e7047537466888355012137361dd84a10b7e0f8a6e4c59907d5119603984650e01371615181a32141370606780d11de936ee0d5834502ad36e607381a7018136d60738db3835203026d8c2a905b536be15482811b5b07a41334d358bda34d26d4c49d09c936962c38f810d31367e2b285829b3b0b247c84d9b8c66365e37b882e98af315c1f34d9380be132a6c6c0e901b6394a638c45d18e20faa6c3c031087601ea6c1c49d1f1535fe39e86e49af70acc0604d77856e08e26b8c53509ad35b61a183789ad303c407a8e409acf03f40af4d6380aa40a23f7c04f225d04fe0cc87ef0e6204fa6afc04f0059356e05980b10c4535460c99073023d352e0d5834505660dda6a1c3451f950b7e06e809285b30b7c05882d89a833f5c3ce4d3b8a2602340c64d39855a0e024bec3b112fa157a69ac5630b0534ce28685589a5f03dc0ab4d298b861e12692c5f308853486159837e850f0ad41434d1f81be126268ec73f02dd345e33c86aa9a271aac37b86369a23037c0494d0f85c61d3c17b4d0d8e4a1b92684c5030946130a681c5e7192d34063e687fb0b02192c25b4ca58bde329267fc14f031517462f588390e22174267cc6ab0e36174a67bc4a1098533d63c48fd7222933c6349832099df15b42e54ced83aa0eaa675c505084a13e2671c50719c5339e38e86e499cb1a4c2664ce3829e13ea670c2b306f9337e414869699bb20ac25c86410d2d336e24385ef088133662b8856f0059335626a84b699a7128c27c4cd1829e333e25484fa99930d3436d41d3a0b20e220e3c1d3038e0302663c11309853316164827a998704240b74cc18e361aaa65fc359071132f635e863d0d2d32ee41c8cb785ca430c19d4cb58e2e1f8a658c2e5067532be0f48268994b01cc0378ca4992f01cc64b4ca7a26e1a5a652c4870881327e038806f193706cc0b64c978aca174a64ac49d09d1324e159834522011ebe02b87af213a4054850800d0455322606d80c0990b006c1084c818a0a13fa63fc049012131e60258216940f03a450347a9a15a1ea263ac3ed18e3) (ReplayFast.packedGroup 6 0xd2c174836b06912fb65f685f50be629da5f6ca930bee2fb2945c5eb0bd229d2944c4d5250f04248085285808e0242941c1b30fd94a061018a42a4ff49f417d520589aa40468089204a4fb193c25d527b88de10c293cc075053149de3bc874f0e4a1af432384baa4eb17cc84c5273821249c690184baa4df19e465352358bd248d2936c3bf08ee10c2935c5e70d5949a609a84e6900b1abc2b285e7100944961719124a4cf1a3c3384cc98d723322583d11505f20b8c58347f38a821fcc34b5265901e1dec84752638ce619d45794cb1827632c2930c027005209bc05f8436a49f02ec05e924ea4bf06ac1be525d826a32c292dc4d50bda44da66ac4d519aa1a7292cd02d101d124e24980c0a4af06c41c452558cf61b7436d5253895600b28abd1570d2d070e0e180c0a48f051c0c44cd590521f3466a51fb8d1e16ea7e0c6af0ace1a0c39392468fc71acc31dc6791f8118e68fd86390c76174c3f184e8a3f720e467c87dd23f549467c48c9483ef07dc0f48590a49f09bc0158436a49b12b401652058d2e20a43b987cd2409492e32784b8a493449434e524790521a62922c6ad0d5220a47eb9159a2b21a6291dc5bd0ad648ea921c1b302e149062b1923f8bda402291ec10905f9343668684baa4771a242d852399fae0bf291bc2cd127148d62b38cf8a45b04249165233805a0bc4918c4ad0ce148be2568100a45b06cc914522b821248a682692279a820e3282cc38d20b21a62912c01f042d488e26a84bca4430b5414c521f8fe61a7290eccb11fc618aa90dc60918254866317838ca42f3f5c17c52158ce619dc57252138c9a0cea6a8c0551aa133e63578cf8a4230b34689520f85520b72906c67523fd482e0d9816aa41303dc08b520783d2085a8ffc6af0bce47fa902c4b92407193c17c4cbb8d6632ea8ffc56519f147e62f68c3ca26f44dc34e51e98d0a2aba8f0c6af15f10e8e7b583a28ffb03443fe50a38a1a428a3a1c0c70e850e9e06883a686030344180508d8bda42326e2c0571b8946fe06681b898e303446384c6b834231aa0f2c0d103c946862f691e8a317039c8f0517f807245fa143c6d7050d42e60ce90b8a12719fc8494d33839e34ca6e4c46b1b9136e61568db8827f03d409f4c63806e318a3dac1a30f691ec602c87b08f5700c43d551438a0e47e264bc503192d42d602791be9ba306b48a14d0b835a46a267ed03b234133ee01b918a8b9b17942e647d7835e1f5a679c0df1ba133462838cd0940f06a450344e180aa13823c9c0c50f251efe03886b50d6e01cc67e8fc319f6450467990b51a16199432e87bea1971adc35c815d00521ad40ad80bd086e06ac0554f6b8d72008c35a90ca99df17e4677432f865e3daa279c1ad09e53f462ed8fd09f0b0ac47c251f1a3e247fc0495201877210c28ffc01d003e09a405f8430a3fb166418651fb8c9613a28fcc14f09f947de0388cb0a3e302c40598269005610c2779c4811c470ad40604e119c4638441238ef29c47090c1228e228f7f16642dd89188ebf121c29f45d19176178c3af85d10bfa17e4039806f0f7e110a2e8c5d112391efe3df874b23e147d63588904a3e719e435986aaa3e301bc44e890f122947b60ec8558921f082413e489b921e22642fc889a921f18042fe890e9983040c17e4c97829e46f22e8c5e30ebe17446608c9723d947be0f38238a3db227430089149983178c35788738cf233022e8c6af0cf201cc2e8807300de3df413d862d0d561c5c220475f8ebe17fc47848639efa09ea3afc9150bc61d7c43185fd0c0623bc64b8565101e1dec8f488728ebf178c037820904fa1d7c7eb874b0cf20bdc32486bc90c7178c44785fb1136325c2b2880f0ef647a443151eb85d20c7a8f4c2030b05479e7cb8554a3cb0aac11f51e3804e006c10b51e1874207728efc1e70479477600783e6a3b717b42c051d98ada17e42c851d781520faa8eac6371b2e1a728e9c0cf06194746337832298eb1bf4032462188f60ad42ee8620861b31d418651cf890247360d78532a397012c08b51c98bca17bc2f68bec9d8717c453f4e7f9cfe3b0a8e3c50909854716348856b0b61470e07182dca3830a043d147ff80621ffa629c0d918a546fe140858d042b07a410a51bd894613ea8ddc1ad1a5d46e633887eb236f15dc0164fc983de3f223ffc0c50ffd13de07f84f702bd450e23c9142884717ec2bc84230b9546d606780628c3f1a3c2d8461d8c3a02fc30f51b3855608ea821d043028546c62f98580a1331a0c2b190990d3143262cc90c8a35f144c0c651ad82ea02428d5c103207546a627a8158a34f196432984d2a34b0bfc6a551a390ea212c0848864a343017c26580b9016a3424299519f8cc219bc1934227806e01bc07881932316031c386870920ea1a9c38082270231467607890cea33706848675199a0b21a728cbc1a102314656164838c851f0a3c4165193833e1d328c8c5ed0d79463e1408210a31b141422b482d803220b28c5c169018e01ea8c4c51119ed461e17f811ea30b0c143ca51818d1e134a8bfc27300f945f6417869c874743bc1cfc3a3073d45ee0f082288a43433c39586fb0a4145e6337866309a545de34c8ff39fe60be28bac0cf048e0a748b9c7011ac61bf40028062a2d70bf48b3d0510b0d45961528b35848a2cd2436c861059221b2472c2c911c9)) (q (ReplayFast.packedGroup 6 0x6c484080b106fe3f6a995c6af188d4ca61a7814f05d23f14254869324fd4c9e96f8c38a64b11e421852df869e04fc0a7850707a63f9433e86b90dc61b6c993932906b24c9453b86791502305496f8bb6a6530d3c0a7834905de0bc47ed80b720e14c9e1a7814f0cf229cc5e38c37151e1abc16486ad1f221e6c1ac838d1fb606c40589080a64b1354808810326324c8e024818a94a31abc356413f827e2bac09f8a5115f549a62b5926894a304fc7f28aef15ce13547f283d3027e29445734ea18f460bbc1789070827f0f4c09f8ea1185d4c5e30f928f857208e291ac3f30815421e1718faa9d433a846238679069e30ac91d86e50e5a4c5c09a8bfb082648d48438c449d433f9460b413f87a604fc60f8ea109aa29dc33c92f9251e1904653528f94ee135497c8f809d433f94602413f87a604fc7508a77251d4c861948cf0a4d30fcc30f5087a60a16fc1f9868f1f9216da750c6b10cf229cc61b8beb082633e431f82fb8cf244e209fcfe51f121ac433c813f15022cc417186a91fae0bdc0fd8a24827f4c8c9908fe51f121ac433c834f05d2305420988fd0dca1cb43499325027e126c93f8ce51f8a145c934413f882619e41a7816106663e2c7bb85170a7204d409f82fb09960d2475083f10396421a992c6b1082619e4937863f19f14c8e7f28be0a6433f94606531f8d5e4bca98ec7cd0f794a3e26a92ba9f133e242fb85e914fd3e265ee85eb14e12b6e7c48da894a34aec9478adb14a14c6e64a8adf08262be298ac32926294c660c3818b01b6024a98bcc9517f6104c62353159f9247ae1b591eaa62712747bb53118d621abc60d530f8c823e023d1d3050f461642803c67d200d4be635792f8997b32f43a782f70c92190c6534a73a61e17a42f58a72a61f2fa42fb8a8a9dbb192417b456f8ae215bc76e530d869e4c142ff8591079a07a476e4c038d621abc601530b8d0a1a0c5964ec38bca3b0a984c2c704f13f1e7e3869ca60f0b8c342830aa60b19b42b88fc4a6071a0c57b5301858a0e1a7b2cf5f1dc614ec7b252ff8046097c06052f18d0a1a0c5a751378ce61ab27a8c68525a518c624386309e9f19cc89b4adb8bee2b6a7a6d2eb06913b761a792eb005a052c7e24ed99db23d3c29e8edc9db314e429b8ed89db73b6c7a6853b1ea14bae17782f100594b960e5818d01b204aa7d5c6791f554b7e3578d9c98571ac43578c2a997b20cc65e4fd19fa219c295fc8390fba3dda93fc67d0d720bbc2b88670a49717949755203a406139291dd23b0bd217ac53c523b953617dc5fb4a778bca29da8f5c69323d5325e08992be8e2f07ec17b432b817606bc7ed42fb8e2e334454082fb0bd61c5c3578679081a3f0c64b86ab0e36173460986890655325e17d87170bd61abc33c840d180a305c35586a910721c6c41587dd0b9a304c2b5868f192e2cc4656c6850d31325e33e86b9081a0ba433883c309364b7c2748b99026a4a343714b998cfa17fc7c6432b8ad616f41954717992e4b92195d23b0b6e11ec5cc42fb953a1c5c65692f1182a30dc94d867925fe30fc104832b0d52191432489bf02120bec3bb871523422902195cfd70f9e0cac925810924fd492e949896a86571f3c7eb832b137e042462382fb09aa492a97fc717195a4bc460a8c37253630fc10492ff0c9226fc5e9810903660b2491382faa5ff2f4c10492fd8cf24bee35581851ed14be63588c2ca5ef040c0d88186a5e3334497851278206449a978ccad25362a7461f8c2d04121ac47d74cada5e20ee433c840d07a629dc836843108de30dc4df8a9d17f2121c65652f583f64a4a979c68524dd4bc61dc83d325bd4aee35892baa5df1ab4976c79b07194b7e668843482e34b7c0b84635859218d2975c5f115394b9e96781868e2f4b9c64b840d07ae4a6c1e88bf90e2e26fa656c7c900ee32b253bc5ef0be229da974c68516a54b9e1dc83d108694b961ee9217877210d2891d2170c7a192482d508d8206423288dcf83105219348914da5841217c46d2911b25c7190c88252e18366150294dca9d0bea30fa38bc679153a30fc03b820908864a6c38b86450d554b7e33c873b0e7e3f5c35e864905f14b4635c92d0a5bb082468752db8d2215dc33852d98412080c4e552d58cd6198496a52d78d5e1aa27e2cfc50691485e3399216a5ab08d42dd52d38ce6329a82cc1b320b14b461749092900b20140ff89e0a59f040c8265217a4de1aa43219216a59b1a0c5fa51b98d1e46e2687c6791a1d4b2e33c8c11255e2a02964c67b0d720ba43468670a58f17ac35652c58cf21ab237ac6f50d314a7e15e929ea58717d4356506384062112400d06310012716104820313894b061e084c8844f015c113508f9f5a423a95fc1cd031933760848cdca5671d3c9594f8d8d723e3295ec5eb0dc94aee24e8f80a5730b8c3938cdea56f07fc7c152b59fae4ace32182f6a563135459e52af84122012956c6530cae16c2955c1fb143d0cae174836b0d1a0cac7e4831ea553080c4e652a78e16209a65fc1b1197d4a963418aaaa547414417e52a183f21642839c4a920e5401e34990069f0319dc7c05125a24a129a94fc1b107194a7634783f309914a6e221907b0b054a663418698812b011c04a529789aa49ba94ac20925270b8c17b5291a51230ca945c5e725154a3e2f585e91491343e68786bca51b) (q (ReplayFast.packedGroup 6 0x160a402c4b9027e201454d8d7f1f9e4c5497c8d9f153a2d4c96e8af89b3f4be426a86730aca367c9578f51155d367e543849d1b3d3f3e402834f1f9d367e3398a552476297a6bfc5e725352a6e09f8c1525962b9a402c4b90ce6201497c925b0ce62a0460a92af15cd201625c8673027e201426a8a9b153a4a6c92c8af8953712e440284d5069e053c28386730d5e179c35491ff0f9e103427f91430936145c6bf4805976e2a0460a880515ce08246cf44b9897204fc54d8c409f9f053c7e2834f029e00ac1a4836f0a0e3344254852f09fe4bfc7e78430953712e454f84b9188e12e454d932b15f63f461048fd0953717d42f38a9aa60b19d495e52b9a21612226cfcd9f1ed14aa6336861ea4b3082465e4da98fba36a28bec71522f9173e93285cea4771a1495c48058bea179c53f44b9900a12e409f8c32900b0cbc4025003811246ba7edc77b1a6912e619784b89bab040c7d5451b8412146a5fac135030d206682891a08c6b17043c2451ba552295225cc13f1baa4be425c851b179a2fb45f88af50cf21ab440d8a97090e3dc228dc13f0972375428d86350cea2fb497c881914f62fd454e48198cea2fb497c82c91032400c5fc48198cea4be45f686ab0e2a2064431c20922a5206633a92f917ea2b7a31acdd524b22a1a28dcbed0cea4be45d68bbf17ea2f4a25cc805027e144c94584391baa4be45e68c251fca0d3c61f8a9715ea304416486791fb61ab4396879b097236a409a881924762d2a25cc6790d5a1e6c7ed8725093a0b2448a89110a36146431a860d071a06d429c915b097242b467d88628c6b1ab43cd82c90c6a14ec1c648198d160ba41968818a5ef0b3431948058cea04fc9458dd525f24bdc4028a9d14aa1594355871523422732402c67525164be435e874b100a08247b44fd18cea3f42402c675100a2be292cd25915d54bde33a8a6f17a64abc567528b8bca4a6a92cc675255e30b22e7c5650b9d367e9458d9e9bab053c2838dd50d1612a427f926d099d3756283814f0cf60d3c34584a9190243e42108dd524b24baa6eac6b91baa3f12973c1fb1469165e1968596a57b1abc847528b8e96200a92cc1110112062a431c2c910c52a1635886af1509166e2cd8388a20b08248828d9ea24f3a841c34d418d621abc610459b9a820be2249c5670d0e1824112859a8917122c249443f882610fa85dc20305c6441a801c4871a252fb69458bec9fa33eb48a94c1f899a133c23e85328b930ae485d44418d723f4209fc13f029e11042e490f90b86307a2e4c13f069e053c2838cd10656400c99892e70b91400e19784409fb71abc95e4ea18dee1e7a17dc68324b2173209fc13f05f62baa09fc3d3027e0bec7f28ae70b8629dc97c82fb069e19dc45c88390fba4c6c3c281350d923a827c3c4790865348616386328f470b2440e46358592400a2b7c7dd09c90bee17d832f08820d3c973856f029e334419590f90b9234843318ea10d9217822e4c14f069e11042838cd121f2307c174868d1f8a1e8c00e86c91fb64c6409285c88adf4be4973856f0cf2110497b8635224e4cdc53b86bd0e9e3e1c59d8a8725264a860fd8a2e9f0f15ac33c92f914ee1af43a78bf5164a4a4c0fc92a10b212fd620987c88c6b4bdc97c92e70ade19e42208fe507a629dc356883910361c4482a932d0c6a19e453b86e50e5a1af43a786ad0f360d3c24e8f8717ea2a645e88b4f26260b2409a930526193e1e33c88390e223e1c17193289f0f20e43888f8726534ca4592463597ce30a45438bbf090e182431a50558d1a415297bd3350add35fe25c92f71afd4cde2b585ff07be4ba68ae8590a24f110434490e3069e4ba40a59126a66b4be433c83d314ee1ab440d8bd3153a2fe41649333890e18da998cd210cde13fc997c47924014cb65f08c0518264ca620985cc9a4334841a45327859218ca973c5c3088120667e483228adf1104197856e8e171c2c40c456f869e15bc982867908824b9c5398bc7186e2a3c35786ad0d7a1e6c3a782c90b864c349748b44a61b0b8c949838d05f207e40d881030b221b540c352e985d24a843d152e78ade19e42208c370d5e1794356881b178e24245478c1f059216f431986091869307e1ef930c8adf1104197814f262204d433c8fe50ade29cc372872d186e307c6065127a24e4a863648784a24f16f42b5859120e20fcc0f385b6983f2fac9898c1e8adf053c9888679088230dc2f286ad0d7a206c3a583df0bfe2f1c4848a8f059215bc8938609186a3da42de92a0a24f17c43195055865a16ca220c2fb15f611047f2834f027e053c1e982fb242a141c668851723c229dc5739055224d4b7e36483b0a24f4784573908189aa35fa7edc34f06561ae40c49081016647c4181444195de0bee1e9813f19a2145c17d8c39265619e453b834f029e141c372872117f6121c7f481b1031212a403a84ff081a110217dc13f1fb6334428b83d305f60d3c0a7928d0cf229dc2838fe525be135489386af1afe41560d89055030d449e26a834f029e4a3428392e916a60b8c893905aa5bf19e45f08c150d5e1aa47eb84871fd22cc40d892e685f704fc0a783d314ee3f6c9468c370d5e2d1434282fa9fb719e496f8fdb264d48ee171838d25ee3eaa7edc3d3027e3344995867d069e1ae428386e30db6053c195851724764ca45fd84871fd2) (ReplayFast.packedGroup 6 0x7fc5794d979b2e18da9fac2471ce14f9601a93e4a7e700d4032476d8dce1db2003c247000d4fc611f823b062e07c225fd03b097e331a9f7c0f502814fb66ec8266a7d711e427a90bca7d311e485e53e7853e40c29f2c24900c54f8e37381bea7c30ed423183eca7bf00c403247f38fe606fa900c46f24014f76284855ea7b70b9c19c53d9835a055a10cc58b04310bce015802905e536f60c98dbd02314f5e202855e9db70d542fe932c908703544214ed99db23b6a111c1ef056208e200ac00f002a088a9eac2af22d2154a9e9c4ff265e13ea9e8c46d08c214fa187c05500ae0c3a88dc425190124f69d7893c90c7446c31f8862a237446c34c4219809e08629e7c6dd0f094f3623c842ea79719bc33184cca79310ac27c53c7895a133a9e2c329039a04f29e1c04f26cd347e2258d1e9fbf3f7c2724f418b323d028e9c29d23a528562f285ef14294f061318255027d40e60d39038a77f014c82f53bd83e208f2389c0e500b606bc38953bb88c64ee61da83e6a37f14e40cb91be873b0e741c886daa0fb177483e4fe9890e3fa29d8d3b10f3546f628191bca76f080c88347c98bde1f229dac35b27594ece2ee8430a7631e1c9d653af821241329d6c2e506713fce173830a8fe7434c03244bda75a1a3c48b84bd0d1e1fcc34983d119fa040c1eb93af05c63fcc94c53af918249d446347f391660f441eb88a724ea22ba25ec909275a1fcc340805b0256040c47e84d50d2e20a43e684bc8fe7364c0d885170d0223f426a87f2a75b1a2c48f4d979b2e1a629d5c05d0cda197c19153a985ce0d6c18553a7864e19bc267430188ba0c0224ac50b092949662839258a2ff03248bf4d338dba34ca631c0c718c54dde2809376a607141c98153818c024e02931c67924c5409635c90248b2f1a3436e8596a2ab3f0c05548bf854e22fa0cdc1910335316e0ca8c5a8ea301548aa40078ea21c0c03180070455315e1808fb70f2e004c0028c56a74b01c481553a380823fc2913d22722294b0e33a92c29edb19d47b642d385aa0b4c06053a1859a3e429cfc10922293f667ec911483a7074c34c539d855e36d25fbc5e50bde2fda910c08124414e6e7c285baa7334d1c9a553978cde33c29cac6610cc604029c9c08308ad4e46975802d021a052c917538f81b2024a98dc50726354e3634984cea71716b4338538986a6075462c5387893a12ea9c2c1af06f94c6e98d84ff18a206b406053838d2216da9c0c571041a16420fbc1f704dd4dfe9ad802ca6bb4d745ea537d805a052c7a6537b85d24cea3f2c6930fc94de6086810082ef14949bb81770ab14dde2928ccea6eb1acc3578b9ea6e71ac43598b8aa4631a3c91853718d9a06329b7c1af06914dae35b936aa6db0d6c557536ba68e4242981c14d260542462549090a5d315b42c8804f25d14da60d5815e990b009c64250ed9ed606240c6902501ee43b402680ab26cf0ee401647b988761ee2812c02b004e1adc0af9025017a45be8b780aaa6cb0f042174f8b9f16310a90ac67924294d8e99d8cf126c30adc11d46278576189a9afc32706614d765d0835b16a94d6e28384b1029a4d6c99284fea6b7141c98d84fb086205347d95359829213ea9abc5f714314d5601a8c70a6a7064c6b1533193ea280c1ad8a0ea1cf07ec90e4e0fa662383c8738ee8a6a307ec125534f83f618aa9a6c1af09954d2e3499230a5d315b49744ca78ce64bc4653534785d64d2a98ac05d016e4c523fac0490fe93f063398fc0a6634d1c998534b85da00b2792cf351c66091c7925349857208ea8bac05722e94d1e12482431c314d167188f332687091c7905341a0e24cfe34984ad05da19c299ed1cf06494cee3498322a6732e0c3158ae6a66f02348304cbb8cf232ea99ac1cf0aad4cc678390e71c3d0bce17987eaa65b143492a53298bde2da20e5c0f901f619c20e1c1cb03854c7e71c87ab1d054c6e28384f8960b0b941718b04a43348642a1531985ca13549245315816a0df418e530d81020622982c1c7018202048515303896213ea97fc5ef1a254b8e9818698a5bb17bc56f52cb8bde40ba95fc47b217927f61b689fca56f17f435a850d1f75009600c802507c54abe6d28af8a53719d48474faf9f5e4a2c9828a9c9f5f04fc94591b725f24c1457c82091f5d459e8b382f6a4b737642be5259829e13fa3ffc2730ffd48ee05880af06fd47fe3578c14a36f149466851058a1a1b740e7855e86570d3c0a3832a8adf15bc41c44b98d1212e2402c1b125dd12e636e85c10bc1125636e9064891b125424680c0827f201409f8c33027e201461f8fe50972201409f91051fa219cc57a8a97197a07ec51d51058bd62a5a7e8c4d518213d4617191b6900b201461b8f511fa22a3c402c8050cde4414663c511198d441688284b923fe135460a51ff900a441425c91ff05d22a74104912516a547fe57c91059fca3d4425c880505d2441426a8a810bce1abc96e8b30a20b3d4425c880505d20b8488291ff14bd44162f391049ea3295440282e9155e12e43428f5113c147fe2f3931ea36f3754261517d89aa2b9a7e7c6af257d218e97185828aeb15d48db4805900a30dc7e7880510c53f462f386af1fa1218e2f386af0cea2a3c354877b10c53f3e4028aee9ea315942f392b69b3f45f42c148059fca20126bfc6a90ef63f5c54dc2f70c9a)))) (q (q (ReplayFast.packedGroup 6 0xd1419e8e4109be42e4398873505ae106c2e391c11c8a078435380351ca942561528e5b031e11d484a442d833e015437986fd207e002c009870105460a7c7238e49085a37c46f585930b5e0fa472754ab833e0024a5586f300c900260cf80550de6000c0048005006a0464722872b20ea374c8b6859307d2393c2d78e5b2993118415390a0a98f091c8da54c189b6147286cc75107cd3956a5f8df09b930a8ca5646f381a2035486c418f831e1006727822f87f239620c7ce3f1caa5314729845d045e391c0c78e43292606940d38df11c8239340688306831f5314729845d045e391c02b818f191e035429e84010e5641d48b686ef0de60f9c6e4848909b2003c2f790a1053a2072200c22f1c8e51bc20094c0a98b100c72c54c39bb209baa60c3051c99529606980cf21b3390ca498df08803063c0d590d91c7d08be20094b7045d3546a478e4c917f169411d422f9c7e35440c78df1045e033408f8fb70e0601a2117ce43034e39340d48e57034a390405d81ef0472529417f8e5b0d4a11b41538729045e09ac06788bea1b335a48674401a1b2100472c50d9a92604b42658223062e0c5405d81ad03de37ac86c94a50ae6101c2d84d519aa252fe2038e589aa337ac71f8e590b46396c2d28e4f08d652fc6f880af017608e40f38e450492392416e8df11c96092472483a10726354472154bf9c9e164c0c782ff297a047aa52c0bb294a08eaa5ec72b22da0faa45fc8bf1c913546a5b8e591be2033472694bd1cb6354472785a51bd552f62d18dea9aa3063c153846b0ea23544a5dc00f07da52e62c98deaa96f0bfc11154b585020b6a117c0f500e2063c05d822ea9670bfc11c54b181a24efa216c42d044552be14f82a71c92396c0758475230510b607182ab085a392aa56c19f00aa0c1442090a120de436c00882309083002c0068840a037406c03154aba03a44faa54d48f294f1654a52c5a31cb1528e02d80e301815286199816102ad527e0ca829f0e01425614e90951c91357e3f58d5ea93b03846c68df10492526e01a9494a9330e4c72554978742392aa4ac0d100c5524e0948e4aa92311ac1f544f188f213c2a47c3151c9552366a58e408813091c72c8df10c5a1024729548b81ae0a9412391fca403111c90054898c5a396aa43c33d06aa3f2a2cec59f0b3952161aa808103192e1e3578b8697832f0426a8bb0a90707ec57a4b9b97a22e6c1ad8b4ea9032d2c5e6835b172d51fe5378a5f06b6299aa3ec4c5098e07c2253c4a7169551ee5db8bc709aa2f52a3cca9f151e135454041b7819a06daa3bc4d5158e13540848986a8eb2ed44c68109159951ce9a38cf0a6b3141c9ac4b878d621acc5c34c77a84a31daa38c67d043d51be0c9811e9f7303147dc546d808a045aa12c0490cfa19fca12546b809a045aa12c3b9284951a633d83311b4d519e6b1875128cb004c1f34e319e023c841228e30a8c707242ab53f59cee4fd46fc4e93835a13b40ad4dff9d2e37fc1238e92a8c303f40ab545f96622e0c1ad8bb689d7274c4e28a0884fb17dc13e444d889a13ac9f4527d821249f47d54fcf8bd23f3aa2ec1b31fe9516e2509266a8b3121c2a2545782123eaaa2ac2c91fdd514e16494518ce64bbaa27c3fb02553e3e3018f8e9b3b17c46ce544d80ee1112a21d09d277550c63b992928f6305940dc47a78f621e9c85c541b8d5e17a435650df8532437c6d153d9805212bc64093d909f14d7e35785e525a52076339881ca21317b43195019a212040c329865926be04bc80c8da6a6bf510c32986592862506c26783f126bd51261f884cea863512433e86530cf61964a1884cea89703440678d84a893510c094867b190633a46c7803301e2033ca24535f81ce4d7aa24c0650dfa08148ce811d1b6e0bfc1ca8330a6bf194c32d867b1b720e848c1935ea88f03c408e422d83c2091411654459376080c49c50418d0a4102a21c103287204aaa20c4d515dd41ee10189368b0f17cc222907b0b0d50fe32682f6a1a7019486981c0a87b19f433d85c4a877033403254398ca619641fd84cea86f0fe42675435a07e1f52a19c14f251950c61f985c4a85f080c2f6858710061d3c76e8fb0a85b28a49dd542b83aa1562a14c2a5053a3652a13c1e1053a08aa7cdcf9b2775509622783e2a847114c63f47a981964eec21d87a8a8430fe4641519d833e4672a0fc563201150760e4852d0ab14af62f392bc83a71a140e9541b8ca619640d484cca213194c32c9108a83317cc83c41df8ca619640ef54178d220c9aa0ac3f323f5504e7908eb5060a3cfa899d13326a111061a384f3088150461ad86b31f2113c61e084f1086d34068dd84f899bf340466f540f809a33da431c20310c5503635886a8a81718042c85399a73200b29cec4812739450e2129142a6df06b49b7540989524d927f9c2251fe543de77690f71c293bb67768247048a3be2776ceed04923c423b4c385053e1da2a03c6d50dae0622a02c4a127194e3e33f86b70a061b6a01ec03d271d500e0238d10a2df45bc1dc80aaa803128467253ff809a40ea860c481218147f623591fca7fb031403153fb856a09ba9d4c687044a4ea27f7cf6f06b63fba9fccf011e66090c79046398d5e18e27aec55501d215627aac6770d593c9e7938f550b323d7248dc623123618929fbca3913be08244e54af383f6) (ReplayFast.packedGroup 6 0x29c22c818f19223234299822f0d26136c2548d691c8244fc0f887230e5e050c199826f0bb642441898e4a845f324464682408147390c6f880071c8e02646488c8d014608bc120cdd11ca2118c72785af28fa08ea117c18f013235a472080ff0666523c1c040a388b2063c24688350b5e16b472784631ca2502426740078132026c05380a9031e1e548c28e4b05fe39343eb838107060e5c19980a31ad2390407f8535037e20d43738593000d03fe05391cf09b6410c3cb40a388b2063c0608015192232341a1809f1ca2118c72780a3239e131426384ed0b4e19c484b85d5218d028e9c4883509e6169a04fcdd12712342a04cc2b90576391c8c28e4c802b063c01080291c7e08bc727809f1c82005422c846b08d2118c22e8e5b1cae394472984f5085e3e546e88e43091a0ae415782bb1c8e39247268405230a37c200ac015060e390a00ac22f1c9e028c7238021002a396c07f8e57273a39241b294931be2474c2c98e3f0132015416b8241061220fc0cf88351c990d9600a8e5b0146391c07f8e5700420c1c7219493273a37c41238e48860f0b5c00a8e5b061203fc72b82411c7e02640779352802b03fc72b82d70482027c720822f1c9e38fc04c80ef0042063c00a8e490822394c1838e430326315c6f894a308f239440398d62860f0b5c07f8e57002a392471f80a31c8e090404c822f1c9e16641b24015845e393c0518e470b3203fc72b82d7048238fc04c8021081200540c98e43292631bc6f8948b1ca50b5e0518e47045e393c71f809905ae0ad472d8599295a209216bd4a505523922051c2b1045e393c71f80ef004e028c2c983eb0f5a3edc11c82ff21563542120c021031e030c37980c108e6394a07fc02705ae391c18382b729660b5c7238307056e38fc0d0822f1c9e027c72080ff01fa02640778027192232348cb872b22da0ddc8378073001e39441f683450b26312c12085df063619c21bbc02708e90c1e16b8e47004e0c1c1bb94a51c920aac23acc6b0b2608ea1bbc377045e393c0778e3f060e465c395916d05ae391c0d0809f1c8203f404c802720de003c1f682b10b2633c41204377845e393c0778e3f060e465c395916d05ae391c0d0809906ee52ec8374377813e390407f8c91191a529472482ab27e2164c635430785ae391c17f822f0a2e027c72080ff004e460411e42d79c7e0b5c18283771c990b5e1838e49045e393c16b8e5b0b320aa471f81a1013203bc635884120dd0dde1838e490552063c17f87351c950cf619e8e4c86cb52b47268e4b072644c216bc3071c9238fc0d0809901de0abc16b8d630613027c7208029004e01cc1bb8e50860f38fc0d0809901de52941838df12926390c1b28e5b1ac6009c0398e51061210de2ee93fa86cb529471f81a1045e393c04c859908120052184c09f1c8238fc0778333068a3934182919706120d92183d4a51c7e06841178e4f013e390404c8029004e091c00a85991cb60c1c0398e51056a0dde23d85dd04de055421b43079c7e02640d080ef1ac500563d7801507d9027e72a8e49294a11d41bb8e5b045e393c04f846320fa394204fc3071c9a1e9c010818f026a00a400d8b4d05fe027c1c04b4d80e238fc0cc8e551c9252945a643079caa0c1c7244e5586ee396c71f8071045e393c04c8021031e0abc16b8475018203ac729845d205511d61bb8e5b1c7e0664038822f1c9e015404c845908f61c7c728916d27710c1e3d394a508ea391c71f8307045e393c71f8021031e116422e80c11ca603946c68df1230a390a3d3c377056a396a1bbc4751c8e38fc1bb87a71c9252947e58305104b0acc72647a785520dde1178e4f08ea391c2cc8e3f01de00840c78e5506ee030c37994a518d603047298e49060a11cc2378e4d1c96395c7288393104a1e9a1bbc22f1c9e11ac23a8e470b3238fc0cc807100aa026488b871f202a45b484a8e4908120dda84ace3f08ea391c7e58e4b060a393472a818f0e6940e689a8e509f9708bc7e58e4e9cab08bc727846b08ea391c2cc8e3f033201c404c80ef05fe41bc635c22f1c9e38fc0778021031e030c37980c11ca611cc2378e5718d6394223ac027207211d4a5291b31c9111d609a9039212a009c23a8e54a12b08bc727802708d6396c15c841b048140e60139039056e523c11c5039826a4e540138e5920721bcca528e531c9219541558407163e0bb41908df10742033472150399cb2168ca5b822f1c9e396c7e5c46b1cab38fc0388199169b03bc04c906e8e6b0e4c1bf46a78446391a23ac2ff0479106e176922e86ef4394864433d969a392a16bc021031e030c37980c108ea394a16ac26f21a209a2051c0270475026604c82d51aa20bb40518c91191a0a9c72d85db26950b5604c829b004e08e2051c0990536009c11c80990146396c1538d5081470a6c013826f0536008404c80290036009c6488c8d25d612b411d85a92715026672382a31c9a02641a280290042006c04fd2eb245d0266723829d1c92063c14d80990546393401080c1054a396c0138c91191a09bc7e585db05aa4cfc1bb40998042391c84a8e53053a39241518e4d054a396c04c829b01de063c2408e57013e0e0481c837d05fe390c1c1853b1b7a38fa04fc2a51cb611ec728847f1c9e0ed42408e5700420a7472482a31c9a02a4051809f01de00a400d833325d6)) (q (ReplayFast.packedGroup 6 0x63c0f7809f1c821f640178035231e3912003c0a701d6394c04e8e47002238fca5f8df1000e02a405280c3054e002472d80630dfa10b4896409f868a36ec6a1815f0a0e521204ece4b014e001c14e8e49054639341c9923b1c7e52fc6f880a7018602747228ca30dfa081400380a5230d027600382a31c9a0a7404e8e488023001ca5f8df10022391c14e82a3048a39247268e451c9602761c982408023001ca5f8df1031e0044726829f295e39241b28e528023001c054809e801b001c05380e71c920a7c72682a11cb60a74a548e46800f00342008e3f014e52fc22e846b08d2394c6c68e5b000e395a006c00d0022391c04e809fa91e38fc05380c3016252fc6f8823f1ff239141248e491cb203ac07385a51ca6390c62b8e4e813b38fc0db822f036e38fc0cc8e41001a0044723809d01460054114831906360a3c0f783451b76350c6259487013d0a3e05380ad002a324464683068453029c0db8e3f0332390400680151b7607446a541b7801a0044723809d1c7e029c06194bf1be2014c82f8005006a41bc72282ff0625027671f80a7018602c4a5f8df1002a063c6488c8d00e601c404e800300163944720806303de0d146dd86fd1a86312c0af82050bfa13bc08c9485073a211a008c011001a38fc05380c3297e37c40298c8b191e08a4724828f07060c1437e87030e0a0a4c373876f1c860b440c981b70be21c040388d1c860b00441824293872a392a147c011001a38fc05380b1031e0a3c14981991c820d141be4305814e030ca5f80691be10a4e1148e491c7e52fc8ba8df0851f38fc05380c3297e37c4038809d1c82469480f42298022003471f80a7018652fc6f880e71c86064c80f8e4b05fe0e4c05180712919028e71f80a701ce390c0c980c3297e37c40299172802352fc6f88247048a0a3a006ce3f014e030ca5f8df11c9a003472482931c8e0c1459a8e59216a3912006c0a3297e37c40068249048e0c5c72281e71c8d003605380c3297e37c40298e3f1c9a067c00690a121b641d41868e47060a08a400890aa861b028ca5f8df1061a00d4722831383ce029c0588238861b38fc726819f297e37c402980a70186417c006c0a31c9a38fc05380b1000600341868e4503d20c5c18986fd209208a48f78e4684530c141144317814e02c4a5f8df1048e08e47234313814e030ca5f80631be10c360518e3f1c9a52fc6f882490526391c18288688527088c051ce3f1c9a067c05380c3015a52fc6f8801505fe0a4c723830d00e6002c72881ef278639140518e5301d60c4c72440a3802a07bc0398e51014e02b49e18e4500160bfc71f94bf090a028c72480ed062e1bf410290aa862f52740534313823240749f2430d85fe38fc0cf80a7018652fc6f880530e0242843a09075061a38fc0cf80a7018652fc6f88053002a063c7298d8d01d6390c72486a5070a316c72094a1036d0c3671f819f297e37c402980a701861c0437e80ad002a32446468485014639240768e4b06260c5c183949d1c890c1e0f38d5e814752fc0518df085270bfc71f8e4d033e029c06194bf1be21d3459a8247051f391472c90b51c91090614082d8814f029c200422f8326390a07fc053110a417a053c24107ca029c1178e47053a52fc6f88247294a063ca4580ff08ba396c1868593056a030471f829310920a3a149c19f1c9a068441a8e56851f014c41f422f856208bc120d4c51ca508be72c80a71bca168ca4440a79c9209041178e470556029a117d4bf1be208bc122828e845f0a4c72986f31c92090402f833d031e368c117845908fa11dc23f8e451cae394472d8073219a0a9480a90b31c7d08be1178e48852739240c7824108e2255a120ce5908060c1c727833d031e394c1208e512306391c1bb8e3f297e37c414981e505461022149c193033e0a4a120c2411ca50dde0c790ef1b450906183818f2306391c727824120fa396a120d4bf1be20a941f5824504810c1e72780bf05ba44ec22c833d297e37c41bb8e47292e390c06694c51ca60c1c72d848108f60e8c72b8e51213a01cc6e28409a9323932183d4bf1be20a941f58245060d0faea5f8df10de647f21d1d4bf1be2531423d90391ca50dde72c83770806394a1bbd4bf1be20d96051822285270a4c726433da972391c72c833d155a396c2cc8364867b396419e836587f2393a19ed4b91c8e531472986f30b2652fc6f885991cb618841408e511c8a091401a8309a85a018a183c2811c89082e12281e1006a525410586ed0e090b5e11682bb806a406a157c1f104750a4e1cc8e42851f3924120ce45045f0aa4a5a414388ba064c0a1800f28cd050e0c990d881ff393c723829d00b21bcc22c862d1cb611ec2408e511cae01cc1da903d032e390ca498df1277645b43838068814f39640f788be8147392c17f83151c7e52ac726409f8bfa0a6204cc19708c9001e7218df1000e0264724833d00be393c2318e51013602a402e8e471c9602dc0568459192232341828b351c8a0b6c14782930746151c2248498800f063c00382af0ea5026604c809b014e00540c7805d00be391c7278795230a091c23182ff1c9a394403487d70e060e0c04f83810dce35a47208333037e14d407f40079c8637c4724809b014e001c72380a31c9a0e14a5382ff028614d46de81bf000a1d14858943a82870bfc7218df10132) (q (ReplayFast.packedGroup 6 0xbe27c6c6791d9b1b94392927c9cb70fe472d4e51a75226f2190c66d064118ee084863a92bb19dc33c89d687ff1a2c3668f8d0f090a1e36682870ea6257429283551d9a17bc1ff8e5117f51e462f28bdc87ff0d441a68355050e257436c84a90f220ffc2238fbc87ff281c34991bb07fe04aa3c8c3551d9a257429286d707a61e44212828b23193e3625494369ca32ab456f4ceb9caa2bd2667c5e717f12d8e577928718192ab65f5899725122f824aec287095233923c8c5ed0bca39422cdcfd918b50e2e4c08b8325122e82143cecd0bde0d541a683511f1a0e2c3c88f950d9a1b647ce82870bca166a143d0a909521b5c2b68425117e0a1c7d78aac8f2312a436986c50dae2d5c85485e516c615b42128ceb223622fc298946124cd0e2e7c6834d06a20d542f7838b09521b4c36286d7175a42a42f28bd30ada1094675911b050e33bc45f91d90a62333a1c5c34d06aa17bc76686d912ba0e2c36b8f8d06b61e447ca85250a6214bc25486d30d8a17947d8859a999f51842ce4791999e04d43c88fa1099607e47d7c3f90b210e2e2f78adf06aa17bc4ae8faf09520e2c28b8ceb1f950e2e1ad84a907164f6c09a911b1f97179457c438b8f1a1e1c39e879b12b606cc1c585429f5f1b643668faf1f3a2bba7d7c4a90db21b3456a852523cd2576557834d06aa17bc7668f8d1f5e1b347e58b0112ba4a246948b0c9f970d441aa85ef1d9a3ebc5988b1712de04240d99227059a27d27d8c56d084a446c2e58287117e51842ce91d89f5f2c9436c86cd168a3e7629284910aa93e3676685ef06aa0d341a88f8c8b372be461b89bf173e2d4c60a82e3036604241ad859a9f2b2f844cb8adf16ea2c9408482e306b60be43b8877321861e6c9da8389026a06cc9bb8bea9f1b17b42f28bf1179a12a460889bb172e2bd45a58c3f0212446c58381350ee2430c9da4edb8bca30fa766c3d107ae3b1e2f785ed17e1396e34584ce9cb312f48804e5786220de272acc11252226ea729c4bd21f539464db8af9186230f49448c0e9c9f2aec5bd8b8d12f64a245ca4e4d8cc6196c334866f2985392e087811500591ec60c887b09c9317c49934c8b8a12322a0a1c0d50285391e0c9913e9c8b19fca2d4e4388424f6213cc5eb04f136f60138dbc9c830d4c9104dbb8d7236ea0bbc50d02ed38fe2bf8fae882f118c20b4c918dc2324210cc6b51db507b60f682189c4703149ef4e0980624ff268fc46f1a3d381e23d907c99a7140c66944ed82fa13b20d2c1730349381606f94229be3016c9d14de5869e4df265ec6791979374e1df92c09b8b19dc93b4dbd80364d6a6ddc6c521d905de3668176921f17d44874db38d6e42426d1c50b20c9173e2f385ce9b370bac96d4d8d8b9611fc7114d7f81b631fa6b4c0db2359358e0258ff08f63031c3d84d51835635ea1c7c38f07361b6a6a5c2b50bba32ba69ac66123a108fe15b823e9a3b19cc680c6ab0d5a1c5441486990c7e160266fc4d519bd0d9e35b850706cd33b611d8dd30ae21642624c4a3198d0eae1a983aa8c6317bc318497d8ad6438462485b086271b84286835312fa0c4a2b7c13b0add339e6cd8698994714347ee4bf582062fd2648c50d28550e2e317838a991f17c43544c8d8cfa4442645c4a123cd31ae2f8930898b704240b54c578abe10140954b4da5323a644144b0b985e04ec4e04adb988a18246234aad8d1e133a54dcbb70212263a546c5ed1311255e98d8429018214c49ac49038cf61a2ca048670917f172c15a862490d332148e54849a54634d2190c32106460adc1574137859a04da423c3b7099d0c2e7f5830a908317ec7c6483f86d60ba46784825890e4bfa40ccd130d5a14f497647d984063ec23ebc2030f291ebe16689cc8f4f12a467547958cf235fa3bac5f504121fec3b98a9a8ed32ed43a9c32d1f391d363c283308e6b0ca499d472f88ba315a391c19303711bce17291668ddb1b8484b43ab86520eaa353c4690a720f9ca1a84d68d4b062402281868bb7012c023818a8bab1aa4322858081f703ec92945ad8a56155c23884ca8b4f17cc2f48c3e89e734047de44ef99ce3fd20acc0f702b1069607b81a502b113b606d8091808a024223ac5fb225109b6015826704da0ad421143a384060e8c17e446588ca11d470482451d9911d612482431c0d11967648e05048e3b1a225c6791f2111267968f05048a38f2216c699228e0932204c59107f6452a200c6451f050fae1aa818687cb28bc101881905ed0e8e8288584873b12ac1fa84ce872b1b3436c941c86cb0fcc2dd430795d628bc3418c291206190c340863f07e6133c32c86670cde12b41b2875706ee30942df90e1060e087454382c726a10dde2f6886286cb240c3fd877323421c5c6128a87060f16fc8708601060e454219ed1270c650c6e31e8f4e86332a342438a78862f11e46d943138dc20d4c676430d84ee0c161b182f6852747649e9428f8eea4bd2120c6b1045f19dc56d42298c064cda0dbc66d0cbe0c7a0c7c45f03461c020afc44f242d02a60b48768814f0d4c1d640a58d964dc2051c44b1a22007c93d409f81aa2c2a00ac34f0029027606e82831b610056044937c8023107c006c5fb18b900262278dde800f001c17f809d0d4d001ea5f800d014e001ca6280ec800f001c726809d1c8e004471f94bf1be2003405380c3002a) (ReplayFast.packedGroup 6 0xa2c35983d3132e17bca2881b10c5108be145828702d615bc09d86b309e22b9c8408517045e17bc2f68adf07a62bd2278c28702d60d441a6839520561b343a9921505161acc0f986d90dae042451282cd09e215547ae84cb1f4212146538d131b1a179460a44f183e605ac0848a25059a1b343a98c1705160d441a683952056040c359852b0c5206c40eb94510bca13c460a46298db21b3462b456f980a0424575416b869a0a1c1aa839502b61b343a9828b06a2360c28b816b095a0bb4080898f024a15bc3148c05185e0c1c5758def273d18a6359813b0c524454573822f0bde368c56f46298ee21d3c3ee883309ca190424e8699182d15be359895b05ca3eac6d185ef132d05ae36686d906aa396c7188351069a0e546c1902b0d9a1d4c2958517242a0a1c1aa815b05161acc0f981b1140e075c0608d15157a20440b58b9515d6127409d856f1d0e18a47444d159b060d54143828b0d9a1d4c0d881d706a20d341ca902b0a561acc34986d70cde0b8433684cf09e23f0c68a895b215626fa68ad2151a29396e1aa946a9c6351ac62b4d83850e0d541ca86cd0ea60a2c0f986d90dae15547ae85591b26132c7d081b1194e485455e8d15972a1acc5758d8d1f9613ba5cac2e505f21de438e8ff50afa30ba55ec95b246e489a0b5cae702d63012145c6cd0ea60a2a4bdcd290fb225ea145c28706aa0d341a886d90d8a1b341ca93730516157c8158d8314022af433c8e31020634545ca820305fa1d3c8c84e318db21b341458c569b071b64366828b18ae1b641a6828b0d8a0d54366855f06a20e548158d1514062afc5cb8b9f10c5345668a869328d612b41fb84ce9a2b4ffc0878cd907790a2e1ca834d06a240ac0eb828a96db17b42f78b6c973f17b45cb44f184ae0302145c395210214ac0608257050e4204349839506aa0d44278852b018240e45038517242a0d345cf86d90dae0a2c22b48119022410a5cfcb8b17062e7c6c18b7499733f7417e42b78d260ada5dec0190042016c68a403f825a04c401f8116931f33c465c933a83e71b141a8834d209e42840f98bbd0d9a1b641aa82871cb640ec0818b6717aa0be43bc871d0ee21f744c78bbf1fea04ec0d885590a2e13943209176977b0b8417182e521262bf21ded093212a4d1a0f9c1f30ada42a482790a10d9a1b641a8834d06aa0a1c72d93732076040c8a583f70abe06c433c83bd05ca44547d58779177a1c747fa8a8c977b2ef42bec30722ed0ef65af924116c107ce854904f0cbe0ef436686c50da61b641a884a107ae15f47d481f321fa40ec1fb83f90abe0fec0928e30a153413c2b090a106a20d34143903b0ae615ac9b9810321522d7c5e482e5215717947d550a98cf248fa850c351159d42561db94049cb7128472d93ce8b3704ec084859aa09f413c8404c5d8c363172718ce31141d42469c09070a1031b3436c907d8aaa41de1fb84caa09f145c1438355069a0d44827898f16ce2efc5db813b09222eb42f78240a0df04ec24e8fdea09f145c1438355069a0d4436c86cd0abe06c48274fdf9fbe4f6a832cafd275e2ac282fc6950661413e4c78b67159e2efc54d816b827605aa278c4f11f86133a821c2b9064940e69ff903b280a04941db87368ed313449b284ce87171da45668bbd28ea0e2a815c69300ba017c05b84cf06fa467a15bc4cf272e0adc69a501f83ae030239bd3470e6d3f7655f898102122e0a6eacaaf12de04245984d99977e2b3c5db8a9b0715345608b812e99bb013c10b4ca7a0ee095c7e1476d81a60b443b681be960b3f744c747378d26413ca39463b9bb2392a1ffc43b08b6078a0b5c16b0e761cdc7eb87dd24050e2e8749022850f1b3436c82870a4a12a48f34287869a0a1c1c583ff15de34545c843ff86a20ffc6cc8ace87ff1b641a8834d06aa12a414383ff0c761a4c1c58b05194e33746ccc63b0d260d441a683550db20a1c1ff868107162c1468a8b0f05c633dc08191769a2b1acc1728dd499bb4db455f4ca78ce60de466e895b194e2b3a66ecd1516ce337458b4d158ce60de4653898112de33763598f50994f06cc9418d991a2a049467b4b05938230e457d8bd517422d540d9867920551fc60818cf687170d441a68355050e0ffc31d86810d1e1a4c1c58aef13662e446068b050d66515a1c5d01f242a1fc4359838b157d1fc63f8898f159e33745db47f18fe2256c94b899e8fe306cc65387ed09aa517a31dc3ff06a20d341aa828709521b643f884fb0a2e40e480f9215095218ec577895b159e2afc57381b30d66420231dd04313662e4431d8c0ca0870e2c35990430d5a20a466e904b2532304a821c981133e1acc26a930f252d40e636c87f11f7a12a427d86d30d8a33dc08781151ca637649b3502b8d660d6c3f64dd59baa34220f8c1f106491fc61aa834d205646ec1ff87f1157e2e44684838a8fe304d41a882870fe232ec56747f1850e40e4339834d06aa1acc35687f1205646ec28b904315de256c97084d51a122b9a821c287207b04d465d503986aa0d3481591bb026a0ffc1a88287138230e457d8bd5174206cc33c86b30dca1c746848c5b182d40ae25484cca03f270457d8ba1182e18ee359863aa03b19cc74c8abea037218c5014ff994860b345ea4ff186b64f6a7eec35b12dd3ec63458f9d895214942664f8d9f1a04247cac6491b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b40838115020a1f8a08ac2f3020e0d340858115050e2e14358810507fe2e3427285ef07ba2daa272c67324890ffe2f68d1c85e7041c1a6810b022a0a1c5c286b106aa25e45bc815d0bda17bc5c683d316d505763398ecc822b0d340838105022a0bcc0ae84d507fe2c0424dc6850ab50ffe1798355069a0454082810702ba13544ba83ff16fa1a0c4fc82cd20b10ffe1a68115020a041c1aa810b05e6057426a88d90d2a26ac4fc83771c9d05761aa834d202225d40d9815c85e704541a68107020a0d449028b58822b0a1c1a681070d8a1b4c36c8351022a2d6c35882f286bf12846cd8cf7280a0edc72542f391a6128467b83d107ae0f1c5ab8b5f1c9617cc93a8f5116c2366c57e4115869a0d5408a898082bb05741c691570f36190c878415d8366448c34e88310e7a27a208ac10b1cb2041c08281151fce1e6c3ce87731056456208ac35909421b6467b8287069a041c1a886d30d8a07c40ae868f26e60f5c08a94811ea24264584415d869a1b4c36282f30c7504561a6898e820f0d3455f810702160a1c1aa8105069a1b6436b827106be04545748ae1093a04ec359867309761f2c3e987250fba1cfc3728c9509ca05bc206843d0a2e01d456a845709360ffc0ae8fb9080a37ea24dd46b07ff12b47cb4115820e042c143835f15d204ec1a88ac712121b6436986c5094233dc087811507fe126c41484e9077a32b455344e9921215d494c8aec89371e1c3ef93db06722a9c327900d19c90ffe484835906b607c4553435f850e2bac1a88105020e0d7c0d990a083e304542508693280a0ef41db866d03e2392a1afc6b30ce63fd4277873b0e7e1c743e787f90f420d745678389071a0d6c2a18ae728022aba1aec4d52045041e1aa895a820b07cc0858105020e05b68be8aee820f07cc085810506aa041c5b18952820f04141438aeb06a204145678743020a07cc573835504e2256c45b8107027606cc34e90a7105220c4419835d06be1ce43ef873d0ec205b464a8545071a03241ff42cba68e00b42bd909283e71b643f8410582061b6467b810506aa0d4454d41058e86040c14386d919ee2044084810503e632ec09d8bff10c6286a0f9c81102061b6467b8109020a07cc2f68a1e83e70a1c08187430db233dc4088109020a07cc2f68bfe83e7042c1aa81f3040633aa0f9c13b2439041636b87430d660a1c36c810319ee041481b81f9157a20443398e991052042465d813b25323002082c811020a0424143810b0db2040c67b874303e609c455881f90c561dc43bc874f0ee61f7438e873d10661e6c5628b3b03663f9c1c6835d06be2c2c28b8c0511f6289409d851919ca0b2c64d81e3093610f42744b3b821624244d59299180d2c2e0d99218958b042459489e703664432558c6d715622af62df91509563204408481030db233dc08585ef15620f4c5084ab18bde2ac43ce882b0d321a0c1e98bda956344342f781b307a62f624d5c5bf13552046081810b06aa1b644088cf7133f26cc26a899e93571b4c36293810ad64d02408c355050e26ac08183550db233dc408899e940f4ec41c449e98c5e15123ccc5e51e9d1d0e08186d919ee0d3455f834d06aa1d0c1438799021225dc408c49d1f8d1e661a683550db20d442b78743069a0d544ba810b16f206cc4fc919922191d0e36c8351069a0d542b782870216040c67b874316f22ddc4ba81b30d6227e43cc82cd28a11e661a6835502161d0c08186d919ee1e642f68b7a8f330d341aa81030db233dc0858743069a0f4c994474389aa25e40848ab883e71b640818cf703e60d341aa8fdc8a87145c31785428adf040c4b88ab1021233dc5ac41f386a20d5408581f30ade51dc14386850d2e20a43e6874302121ef4562474386aa0d443de89848adf07cc35981030db20d443398cf716161ab42f785ed17460f4c5d841f39616066e3c38f6e82d70cc4096410b850e0d541a6827103e61e640b5881113d21b3436c9373020640ec90a8a07157a1a141ad82e70ade26ac4cf849d02162cec0cd87430abe06c40e947438a6a121424889970bde1fb43a1907896773f7c28b907c8adf040c81d8abd06b615bc585c82919592af61ad86d90d9a256c5758ae7027641bc9ed85170f0e15643cd9256940f040c81d8afb182e04244e049e982d607cc408835b05ce1e64143835513d22bec17c877121862c2c9ed49e982d607cc408828706aa0cdc342835b0d3220a43c393db12b604ec575433786b60b9c17c83370ee120460b5834d0f3220445d086850ab62afa4c7c3d707a22db249bc49d1f3d20461a68355020640ec7ee416b82d60d341aa828710211e660b5828706aa0d343cc8811961e2044081903b1ba92046557896f167604ec88a8cb70ee11e660f9828706aa20441ad893712b62bac4f0813b0f324f6a49bc2e7126e24e4517813b276a1e247eb82f9273e040c81d8a24926f0d6c9e78937059a21141c394450f3a16f43c08e50926f0d6c2b7879b223115be17387730f0e0be49ed8103027640ec2b74811850e0d343669373157e34a45cb86791406080c9498fd7173e1aa2314c5e51ea913c616689e8872b016c097416b8d261b64366839502d6440464594050a560fdc2af9039203d0a2e2028130845f0b3449b416b82d6040c14586b306aa08bc4ad89390fb226ec0f9835512720b3436687531382) (ReplayFast.packedGroup 6 0x41c4d8819b13524aec1178818833705bc1aa8105022a17b42f789b907a6265208ac10b020a0a1c0b7810703e20d3408a8b8f0db21b140cd8c0b05c2040c27342e1983a04ec17286b309e20ef45a1419b983a04ec084939f0ef21c742744115820a0a1c0b7810703e20d340d9819b022a0bcc8878a2c822b0c2c09d8107036604140b7834d1402443c0f88107069a0c2c09d810502de066c08481b3022a413417c8b0d05c24e1c3e9876107120d64277cdeb06490c2e0f8819b0212041c0d98105050e05bc1a68c5b0e763f5c3e7938705e74e7c5c4419b83360bcc1a6816f020a2e82179c6c50db2042c08a816f020e06cc082828703e21acc17282f3184e28b41de8b390d0e08941ad830a877b33dc1eb8103077a3eaa179c1f1020e04ec0d9810b020a05bc36c86c507fe32ec5aa8cf707ae0ef20cdc105182e05be08381f1069a1b34810855b05e605bc0cd84ef17050c2e185838889df1b341a8834d03e2041c810855b05e605bc0cd8753036604eca2f8a06833706cc2cd8109093a3e7c084904d05fa1d4c4f182031a522c1a0b7c2f30d62041c1aa86cd069a045481081f10ea613bc0cd89251a5205ba277c4ef1255066e17186b1093a14642b7819b12f515be69487d9136914664998d290d0e146449844ef9a521f644cc42f3820e0a1c1aa86cd069a04541798977134a24b43a9819b12c50bce2ad86cd069a04548108107050e0bcc5bb8c01143606cc366875309de2c9a179c55b020e06cc14386cd069a07c408487530ade489c9cf87730f360bcc1c4456f960627ec166922c8ab70a1c08583550d9a0d3408a9021020e07c42ad8c19170a289c4d08bfd273e1dc43be93a90ea62cca2adc6cd20422e44366855b135a1d4c4b2892f03374ea40cd877e8ab71b3409d838b180e1d4c59493b50f1228743c093a8820f07c4082810b050e0d541a683510d9a041c5ae8bb9130e2f148108baf07174e7c0848936820f041c1438351177d041e1a881050ab604545e786b103e219e408392411795041e366835106aa0414083838b04e2156c5b2813b176a07c465d85ef07ba2eaa2adc10706a21b348108bb6871726348108982820f1274358835106aa07c408a834d0d9a0e2c2ad863b0ade34a4083463b96c21d4c6948afd16be0b8c34385188adf04ec2cd939f0a7236a43b8455b820a0d445ea438b86a20d541438271069a041425986d90d9a156c3a9838b16c9156e2ad84b31b31156e4b8856f20ca403c81141f186a207c456745198bda41aa0f8c6cd069a04540f8902102160a1c28c86cd0ab61d4c4e789db13b227440d9813b07fd156e36687530ab615f635886b3156d156e166855b0afa1e6c1c6838703660d6c553457d8f0e150c2be8ae9154e04ec7f8457d859a06cc1c6879d0f0234a455493a915e1156e1668ab9156a06cc1c6879b1eaa17b46948aba8a8719d42f68e988a330d341aa8949022a25540f886cd12460b343a9894706b62b2c9d444ef86b643749d4435f8cea4af20f8c10515f5045608281f1022a2bea0f9c1ad02b504561a8810503e22f5408281f1069a2e84082828703e230bc08a8287021604140f881f309de0d7c7ec945c86bf242460e813b09e20d7c5a144f1a09a3f8c7f844ef83e6042c082828703e204541a684ef171e2e245c081b309e21e6c1c682cd140113c624e87cd097513be88a87790e3a13a409d8c2e89d3482c61c41f3820a07c408a810903e6305a273ccf7181510f62f68c1087ff0d6c7f68ff085e70d6c278411586a20a1c1aa8115130a254408289a9069a25dc366892d0ea61e144b185bd06b60bcc4d14339859a094208ac6cd069a0d54082811506721ac431a897f10ba26ac4dc85ed20f640da1afc6d90da61b141af43398ea62562179c2cd20c504561aa810503e225b41aa81050d9a0d441a6811512fe08bc7f741f18d9a18d20b7c7d912cd0456358894b131a1e142de8107924e2a343eb8988820b041c08a82e50d660414085828706aa1b6436282f302de0cdc0f8833907ae33dc1e88fab077a257c2f98966877b39641e883c707b2043c16591c8867344543bc871d05ca1acca2e8fab07ae17b461241f1820e041408a816f222a1de438e82f3050e0ce4a2e81f08673041408382f302de0d54902811505ca1acc7d58337222a1d3c419885712c217b44cc89ab2532266a0f8d205180905be1798107022a0b94359810506a20ffc7d5920502de17b45d8416f820e041408a91150e9e20cc3b890c302160a1c1a8835505ca1acc7d586d90da61b141ec8cf707a239640b784e9077a26245dd813b06720d640f843bd8be6179c94c8ba9174e15cc1de416fa22a1de438e87710fba0b943598fab06aa0d44342905b0bda26245dd8ba502763fd40b78539087a139a274cb150be62c4201fc12d007e009c25680f920964d8a1ffc35105e6041c08283d7240a2eda179c107022a0414085828706a20bcc1ff8bb907ae3e945d743ff85e6042c4848107022a041414391150e9e20cc1ff84e902760cdc59989ab25323062274c107020a045488a874f10660bcc085890906aa0cdc4b289ab253226b21ffc10b06aa13a41ff89b289d3041c082811505ca0a1c2be43ff820e041408a91150ee20b943bc871d0fba0bcc359810b1f5605bc1eb83ff087a325460643ff820e042c1aa83d707a62ab2179c10b1866)) (q (ReplayFast.packedGroup 6 0x1254101908c8043009428683530dc23dac05b80230cfa1b6c30085f904d10066235805b00ba2334012835102c21b847b580210032227c0ec8da3092a230408b85ef0cfe142443186db0c02231a02ec1c10729016e05b80ad00ba016c16d882d1c1e11ac1d884b9004a0ca446644b9804a12e425e8da50652227a25ec0250652231a25cc88706ee225a1d8c0b70762058401286e1004619f425c909704cd12e601080190a12045c24ad09b00490ec61d881d900490ec636b80b7015a0b6c23580250dc20ec446781c1865200920ddc1c1012e06ea235c0252136040c48f8cad10521dcc82688b8872b009402d81d9026102e67658e0b048a3b4205ac34f22c1014682486fd298d00960128693072a0094196891f016a245c4748883059a4a644198761004a01741c3835900a20c9a05ac0250d2202d42df90e2816b244c4748883059a220c1ca8025016a0cb447480b9116a080c1c3879b08cb1fec3b9943f234102e644185ed10c622e205ac02500ba0d64a0b80518cde16e2012c02511fa0f5c3788051004a02dc05682dd016a017402d90f707ae21d205ac051072a170c1984051816a014425e83d1072a417c4678051016a016c1ca8025097a04ac0818331097202e405b80ad05ba125423240b9816e02b416e805d017222bc43d890d05c611ac6a78faa897b016c01080191191125605a8051119e0e5402d812b02060cc425c846b092a213c42c90bb1095125647481b312121b74284855f090a12542c0913d0c8a21f43eb88b2892b23a440187fb0e9e206c8268637059a2192232c05d00b61194440910310e902d61ca812519fa02d2235c5ed0bde23b205ac051004a233c47480b5015a077429a81b110ea0b341c6879d105632b447c84b9126e23d2028c051072a0cc4012846b097a0f5c25c8495017112f6472889088d70e5423580b9092a0cc425cc5c10ab9125601288e90cea0b3443a887d1892156c43c446b872a0cc47b5846b06fd02e647482cd10f5017e1aa805e804b229c01281cf06fd009605c88a7119e0e54474805b004a22ac33d85c10b861a8c09581031ed60b24166886510fa218443d904d1f1e158c3bb88710e2a46c202fc08d0c060a62012c0b9057a229c2598f6b00be017402d80190046102c455837f09220094235821121ee21b2235c3550c024cb21bfc4bd00be43ec26540b9914e0146455805f2296058446788e91ed602e405b80b5015a0064011868b21f20b74267853509721b740e7866f122e34a41bf8625092a085c481888300be017402d805108ca08947538f0b1c2e3c247898f0d032611ac066836100e620ea453c8a70966233c47480b5015a016c01080191266247c08b812b0362077429a893712920b348d14949896600640108117016e02b416e805d00b6008c44182251bfe37f42e18249042e3a2a49bc0190042045c05b80ad05ba23a402e89371d1e08949148864926f017402d91a3044a3a9c70b8f0f01e200cc26c87d50dd2081438190cf012e0192499c8cf115612cc47480b5015a016c0108019022e04ac0d881dd0972216443e88b3059a48aa464c117025523162f98cde91570cc41ca48a7a0be0e522dcc05f27190e562dc88a71266252402f805d072a040c45584bd099e34d424d88c4914f02d4056805b072a04c408981dc8b73017c49b9405126624dc45383950206017c1eb83d121fa16e4340917705c6231c46092751191229e1eb83d10b7222bc4539275116524ce499891e9297065c0dc493780b624da4a4c4b300b6364c0988bbd039e394a49bc131039e2ef2499c05d126634d49d592c9262924ce05b80ad05ba23a405a805d06fe233c44182cd1d55157605c80b700be0174344855c9263092470d492f83a24c32495c04d2645248e33a924091f719c41a393ec91b31a0c34289ee8b9319b433186690cde16dc2e492a891a70acc726485d9b8a0be4324864f1a191c2e249870b0c65215e33e86b924fe48ca37cc35b1fe61be494c481988761e4a408cee50a7a3d82405c6b30bde40da362c6c5023d1fe6a33800f21b11fc603780731cc51f6ea5e90ce813314ec04c47d38d26133c8a586670cde1eea3e5c45b08761224885807c8f771f949cc47a980e21eea3c4c6b70ce21d0e25887428f03412c255924c8eff073c28683ea8e8712bc01646f3806e05a43d441198326046210fc407043d187e22e846108b63d5a2d4c9cb0592283210fc04103ce085c10f82b923de079c9a485a9008251c402d91412681087e020947103ce016c30f821f04764d8405f916f042e162c9a0461f83ce477c1fd8041042e162c30f46c588d652f210fc6c50082087a362c3fb238918ee7738edf0b323b422aac55f035215522cdc56d0adf317445f455b8d62490222ac45518fd146e0eb80ec8a331acc5d044f18b861e9223dc47b276513a6258810089cf01c43ed409988b6035404c880a877b06ac1a1946086172c144c042f38ac64682143c2871dc214dc7b242e19466080461942878a723d92117c51b13c208060ff820083e3010c1f14183830606342839368833727ac4f984d513cd05be10186f2822b17bc41c410b826a281a083c2ed020104161aa834d0db21b14085810503e2041c0b7811512fe1acc172819b133a33dc08191150ee2430c1de8f6f12d9066e0b7834d06aa041408a897f0d66042c14381f10cf2) (q (ReplayFast.packedGroup 6 0x1f342c040ad9fca2a4c5b586850d3220a43b98b57015a2f745f484d50d0a1a64418873d10521e1c7ff8f6f16f102b654986850d3220a43fd882b015a30c42f985d4815b2dac5498b6d0d0a1a64414877316ae3f944f785f309aa1a1434c88310e7a20a43c38f6f172602b47ff8b3a96db3f943428b6d09aa2df68ff902e96db2a4c342869910521dcc5ab8af90d0a2db25bccb3b015a2dc25b6c69910621cf4937937525f202b461b4b6b95262f4a5b2c4870bde18c4a2c875f0c6e4f44150819720652d8e0fc9040953716fc54d40a3989e1494051933496c349b48c04b5f94ee40d21b3c601020a19f41b343958c0219f41ca4b5d95024bd45124b5b81a20192221c41308852d6635792c696af4b3c57c4b3f86be2d2a549c6af13ff179481a495193fe2cfc97a895093ff3dbc4ff4a37946e4bd454949ef93de303a5a6cc0f14422d261019292968719cc528c5e514a12cfe34292930dea090c9834a4780b6017a489c5bf12250e5637183948f331abc3cc49c58d5e40d2436c86d045107fe4e284eb03fe291a532d29514c92cee60d8c210aba2f9259cc67928350e5635c83948abb13542ae492f86a224ba37cc6830df1100631e840092e703544b9472f819a1cba599c5bf24d126a62df89a8965b1b8465144f38dc213ca593c5ed22790dee283837a962314b4a314b0d8a0a390a585c0291b792c263618dba8fe301c43f848d38682234a583c6791d312c1635790048bab19d42ea487b8d7221ea448c4a911212c0e1558cec88031aec2004b0181a6527a04fc197013d0b5e12282d692e711744b94afd8d6640da574c5f925d12b2e3458dd294cb3dbc5c9495186b62992251c4a3086202f46978950958b1fac55dc04d07c52ade0e3818695634dd47a740ad8a0e43cc1bd81b1010e150428b80ac953726a49479268951b27ec34783f312fa4cd2222c07508892a260d78d3885bf05349bb429185220b7a52dc5010dd9289e370911c943b1b840ec8da29437104c3e44a0789524a724edc9db09aa275a4fecaa709aa2a924fdd26913520ae487a4967967a2cac554928912cd27ce51493e092270fcc9c0856b262e26a2261c913098527be2f98bdc93d71abc4d591ff23c24ebc4df415382a627ac27e866f26dd27ae0a984fe8b93196c2e449e987e6412c337936f099503b603680ec93b31acc35789fe93a31a1495244e3893a138a4e7c6af23fe135461b49b99826135461a49b5967e135459649b3968a135459849b19362296c2f38a5c936317ac2fa8b4893571abc5a949a98d1e3cba09dc13b067526962518d0890af15ac34784a127fe0f3c42b4743914e33da2c0c7430b01268e0848006934344944f047438c8e12da0a8c74302a232024cec6b30d5e299222bc08508ad1e462f787909337070c0c648f5821a23d24ccc50d0dc23f324cac6011f75247e627926d123d263e2f285ef17e526363578c4292f712944bd4989a2a21b5436491d90abe15641fb897c930f1abc5204985816202fc24c4983a6ae2732311c2370c4525ee45391c692f319f435a856d267d25d6086812a92e329cc26a8f8892db2164849496190b200b43dd84ad219604024adc0b3017a0772499c103126525664898d08926724cc05a44ef85d213ba4abc5010db523a635988e892ab293453e92891511254e1a98c9692a346f423c84a289e707649ee44a38946140c27949498092063249bc67f0ce21b0c261448f8d663f721bac37306ea03020edc48f03b60302499ccbf21e50b2e35a82ca923f149483949178be2514a489c3c7114d24361768322921317bca0648fd86520c4a47cc235270523d60a684e891db1abc61f48e98d5e2e4a472c3f32809220e25588828a1f143c67b48cf8856172a466c355011a144c0c448c98dc2075405348c78dc2419a189c1d506263242462c6190c360302460c675201122e63398b4c915f07e445748b5a52641340fc88b3820622be69d929f00bd076e0ed855e85e74144179401980323bca3e9c0190fa51e2600c87888e8700643a147bb80321eea3c0c0190f01215e00c88568597006416548ab8032358a453c0191c951cde00c8736913f00646c6489780324242448c01912ad221e00c8d5086270064189431780320c5a07dc01901f515d600c8574910700648dc401580320052440c0191abd21f600c8cd890f7006491942d380320b4a43cc01926fd21d600c8de490e300649c841c38032070a436c01926cd219600c936a90c300644fe448d8032123242cc019268d214600c930489170064245484f80324baa425c0191e9920b600c9070901b00646da4805803235ea401c0191b711dde00c8c88838f00640e346f1803231ba208c0190821030600c80c0891f0064247402d803200b2252c01909491b5e40688068b731aa47eb9293209a07e4081805f1a760af440245819f021904969455d918a18fc3208801236112f626a8cbc897315cc9cd449589aa3d3a235c683205d0ec608286da860712041814395869e43aa1bfc0190e864f24016437b869e33fa113c43b044d0cf6338826980320dea0e0c2cd067903ae8ca8ea11c9102de2fe86da815b006467182590e85017618a822280b7039c907402581d6460a00cc025065e006444140238bd2409a00cc01906fd00861218c648033009400c832907290066235801910a2008446388cd113e) (ReplayFast.packedGroup 6 0x2af41fc8403080e2ef4a2f84d50f12132c2928b5297a702b446c8695041709c48ec857f0806101c19882231dfe3c747a1820b1c5d236646c80ad179f16fc8ec4bcb8d1e21ea4c1c673130650345174bc583f6410246cc3d3015a41b48ec857f0d2a100c203833104460b64536898311b240bc6ba8d311942355c6368bc51b412f1e31e902c978b09cc105478f8f1e18c45dfc40d177d120e349825309064e1419344838aae120c0e34bc38b42134467748cf918a233a5dfc60719dd2ef67168f151e7a082c77d4bbb8bde4e825dcc8290f0e27d45018f6f141d2ede36d818d039e1b8a5dac26510592e26370895694db476420382d91c1d29862f885ef14c10cf635a833c8b5329b42d44b7396e6104c5c44bb382524f5a34dc69b09992ec66298d69025529b61668a6c975f2fbc61184131879107e20f80c0814f47940534291808e0a42538c5f10bde29c24dacf4f136a40ba36bc4130dad29b61638a6c975317c42f689c68daf173436b8492974f32b49538492974b19ac2e54ba3858e339a53cc5f10bde29e23d1c5f10f452e7e2468fa2972b17948fc4b058c122c125c7cfdb0d512e3615e92788c73104c31c4b859c723ee47414b7981f6133209dc2e7027509b6136802c919f09a4467802c96ef120445f4a638bda17c453149b58d061a144da4b6d8d662dda5b5c513084a4e4c4484b618d6230ba5abc675283d2d4e2958a36969b1fd42a58c58969317c42f68a94967f100c2af4b3d8d6e43aa59dd0350bed2cae3558f810e2a42123c4cb91178e0d6c5a2401f803e00ac1e187890d6a10ca590d21b18292c4e81a8b4a930326045ba807714cd2aa62f785ed17dd202635a880892af1adc4ab4a9383423b02546c60918752a2e2148c50950b1acc5cb4a758be217bc2f68a7494ff4bc434c4a73853217f4a6145c987ea17222ddc68f0aea16ea535c61d089129964db8a3e910748c4441802c946f42f445f4183814a060c1d64a21a42e02ac8238ffd2509285e00c85ba941714247dd49fda9624efc0628e7a8cab19546bb83ac926324c47138e13048e3bda498cf0f12623baa4f7c0c72061001e0198031000d27ae7b38f370c5a3d7a4dbca17082628b24d8c0bf217d262e074849892cf1d5c12849518d263e7245ac6b70a0e32323ccc1c70d49193e34189b8872b17bc590419b8be240ba056c0ad16a602b445a864f03360e543cc85bf1519193e2f286af0c9d22be2928c4f09522d823ccc5e50d5e4bc4817464fa05e190c4b78aaf28ae2cc2319d1ab09c9066e0cd83d30c65066e3cc80ad0d5e1a5432785f713fa179c3eb819a8c9f1e6431980ad0d5e19cc34e882910661dcc35687610bce26c458a8b3d1552259c5958cd52022193c08188af05ed1e6631983dd0729192e15e91d48c670e5435780ad116a1e6432585e9015a19cc35586f70d2a40bc34189b51666066c30386330c620b3458948b587ae0e52325cb1909aa2c722fbd2b116550e560568b3e84eb26cc7a740ad95262be482080ad03f61a141719177072a09d449a8109144109d65498af905c61a148bb8103207609d2056ca9315f20b8c34280ad22ee040c1ca8275128604244f7439595262be405682750d0a0e5434c8829104e1dcc3c3877d12a21a1417191770206073c87992f9249640d21caca6b0d0a1a644148773072909d613a8a93015a2be4342869910521dcc413877d0f0e25445358395a5ea282a13aca93015a192c57c86850d3220a43b99293027e0e5445a898b25ea17dc13a89b707ba24d49d79059181126de53990591325262e545894325120f5c53f48b5952602b457c86850d320b8c8bb810310521dcc09f9035116a4bd44c589b7152602b457c86850d3220a43b982e322ee040c81a88b525ea24d24dbd3af1441262e3428a930d3220a43b98af9015a0b8c8bb8103027e40d445a92f50d6228ac5498af905c61a148bb81031a1122d65458943150a4a246848a7e872b2f0c1ca898a8c971a1445a869910521dcc0568a9315f20b8c8bb81030c9627ac51b89b7275e40ec6074a3785c61a148bb81030d3220a43b98da512864ebc4f7d03b14fd27ae4f586850d3220a43b98e3f146d192e54980ad116a2be44f582e30d0a45dc081869910521dcc325813f13de26dc9d7850f181d27be6d28a8b12864a242878a7e93d71a1434c88290ee61e1c413877d12a1192e54980ad15f222d45f689eb027e192a4f5cbed0d0a1a6441487870ee629944ce9034916b2a4c45a8bc88bab1a64414882b0ff6175245aca93015a4abc53540ad916a02b4549868515f20b8c4f583dd22ee44ac4df49eb95262be417180ad116a1a1434c917710521dcc4f789eb02122d324f5c9b70d0a1a64414877313d62be24f7c68515f20b8c8bb81030a1d27ae5a48934916b2a4c05689eb0d0a1a64414877315f227bc2f786850d3220a43b988b493df264c9d78bdc93d70f5c0568a932392192e342869910521dcc57c904d0206192c45ac9eb2069192e342869910521fec4158d09206a17546a04395a5120f5c5d943678c9612ea056ca930d0a2dac34c882910661dcc3b080ad116a2be2056ca9317f217bc056903525f246dc9ba40ad95262dac342869910521e1c34a8fe5015a0d9c5f48bdd1ede3ffc5b8839517c90d9e2f789ef015a1a5481a8367262127be7f2868516fa135434286991052)))) (q (q (ReplayFast.packedGroup 6 0x40c5a681cf0a4a155a051c30f112224d434286970146180455e8935027602b405186010cfa082c44892170d0a1a64413877d082a266411e84d5262220a43e682e30ce61c6424e81cd0e4e12ec2b081032816101c095493b8a1a1b844cc8313165a2ecc20183ae8e33306c5d38c188d2f1e44601902e847b224449a80a30c021a1497c893b22a24e0430e823d0d2e1e445908ce71e0a090c79646978d0a1a5c417871910521f343de893f17c6124c5f2493f8d0a4b2a49dc601080e24ec3c88abd0c3a2c846738e3b04923c0a49dc69710521f343de8be725f24b2a20ac6650156502c1ac8407260e103c86b911f082924d644880a302761a5412e8931126a1a149b9902f0bde2f8426a8bea926b1a1434b88290f9a2244051825d0d0a4dcc81785ef17ce1ef45f049318c0215b412b91d904461ad433e850d1f760cc455e8407146e45a47074891814604ec34286730d3220ac448858126ea1aa446cc5e50bde2fe2464c5ef16e1224609d80a306aa22d416f86010d2a1b8c720836d84ae224216fc13b0a0e1adc300867d1f7602b412d82df1059028e05188d906da2e1c5af40a384161a1482280a311b21a54105836d28f229dc4ce92f2814704ec46c820b0d0a1a644148773015a413408180a327110db61058685208a236409d813f015a2cb424286b90cfa26644928c911f0e29dc10586850d32209c3be8a871b2e0af4464835906da4c1c3898e1114f6104c54e4925827e07542868353029e501c3528d111659236634a813b0df2082c342869910521dcc97a8a7b0d0a1a64414877325ea0bec547478f87b60f2443846f98bf21ad433e89990f1d160658584b784b220b2105c20b0b0111160ea83530cfa26645c4921701562c247fe8dde8417082c187cfe50275082e34a830f0662088c2fc868511b2111434c88290f9a082c26a8ac7157a29b4576825d0df22ae2105c695096e191c1058a491e9d236634a83310ada476411185f90276143446c8355157a100c2038e0f27aa016c04e85cb0aae4fac0c448d98d2a1e3e198822314d90c3e2fc86b50d0a04ec33e8999061e3f94222cad115c20bec34c430f8d6a17e409d867d13321a1496e869910521f3449f42fb905e1bdc414876b0f1d04ee09d83d7061e111459889ab072a0bec0ae8aae85f726ac1ca867312d6251c4af892505f624ec354902f03f64ad217dc8d90cfa0d443008b8912c6104c32582fb12d1192e3008abc888b04ec187839507ae19cc2228b29165e2c6424386af201626d43038b32872b17941ca4445888a0c3c09d864b154e478424a464b82124a2427286af16811116187813b11b225ac4af89650bca1354243869d1386475441483510c020af43b58444861f04ec1eb86730d0a1a64415830f0f2247fc354430f8d0a1a6441487730c9604ec9d7892d0c961a1434c88290ee64ebc415813b0ce60c3c96b8934861f192c342869910521dcc9d788d9061e1b8441582e3027619f43398717138a250c1a8860112ae50344d3430f8d0a04ec1eb830f0f222df2187c6850d3220a43b9864b02764ebc187892d8bca17bc4c9430f8c961a1434c88290ee64ebc4cb864b0d0a1a644148773275e0b8c413877d061e20c439e882f0dee20ac09d88d9070619cc96b89af10b624b2325c13b0b032be42f2868523c240ba247c407026104ee1eb813b23b216fc20384030446123c2c0894d129e24944b2895f09aa121c2f7864b1261253e0849289127a17bc58e494da616279c58c8b290bde121c4da8d971a7e092463e4581891e0f5c09d91d90b7e17e446c867d166216041a8825d17122534084896912be1a0c4bb494d927a17bc58d8fa515fd16062c0893d021225ba49ecf9509c916062f885ef14b1123e1eb813b23b216fc3398aa515462aac2f78683253220a43e68e991542097452d893e85cf04247cf93ae82770f5c173813b04ba1604247492d89aa2d922c0c6850d3220a43b985ef13222f8209dc6850d320b9c1eb88290ee624f41eb813b0d0a1a6441487cd0ee62d749d7899f0b010b9e1eb813b0d0a1a6441487cd0f0e47642df8407044619cc496825d05ce24fc52e42e795aa17bc56889d5129a2b6455984d5244624c411282e7067602740b38e6e925b0f5c09d86850d3220a43e6876b149224b449fd4410b0124b65258ae115a2253c243944c82771a1434c88290ee617e41eb88d90cfa04ec496835104ba2e2449f8a71275e25de2f78699105619cc817890912ed29c62f78699105619cc817890916d924fe41487870ee624fc4c8d3af132d24fe5eb8b6919622642496c13b0d0a1a64414877323b2100c1eb88d9127a1a1434c88290ee640bc3588b5d275e24b42808a26925b24fc97a892c927b29c42f885ef127904ee342869910521e1c2fc88d90cfa19cc52d835104ba2e242be813b0d59297674c8ab4827717bc4a68ab302762b4a52dc5f911b219f4524902f0d621acc5758a5b157d123e342869910521dcc826848f205d27c62f79332938729dc339869d1052270c4f88bd314ba2ce452c49f1948a2d6457c49c393862d644f84bdb857a1116222829897b31a6441487730e2e19248174bd383f632f2524c5ef0be2292256ac5ef15a92ef63598a0292ef1acc4bb48d987a623623b6c29f070a1db246cc8d904e202b42fc91d90ada15fc34a825d06f22f4c1eb83310446) (ReplayFast.packedGroup 6 0x19cc1cf86b310c628cc80091f30e421bdc1fa439f888a0c6c1008113080209740b7867f06a214442fe86b51722280c2438203092e0e7c77e84031e01125e2fe829900ea161a0b7c4b7092e28640b78b74892f125c512855d146512de2f98a1917d62dd45f08203263110061008445063617b420084b72036218c35988b9206a28f447289f4896f2ab424b8939144a4a2451944978be6218a100c4450636044c1008497256e17b44318a25203224f224bc40102260804222831b0bda125a251c8631431125e24b86b305ca218c49c94571449125e5018fdd040645aa222c113014611146198ec704ba2e5c35990351e9e40bc5a584d50d063044241c8e518751116051831b02263b1c2008b970d660b941008c1128ae3eac4dd9019256d100612e811287eb17f4999848717b50eee2f992c48637044c18d8af901460df61af8af4840319fc100431b95be028c57a85f30ce6097455f86b31a01080635a85fd1415044e0518113040229d46d288631399086e200821a8403028c08989e10402100453a821b8ce63eb420085830c7e40ba089c21b014629d457a8a3b152e07ec18d811315ea304447e84bd18650c6e051821b063623940518a9714762bd453a8c3b0d062f6218dc9bb15ea3044944839118650b6e53a86ac84eb2894519855d1431086e13a80a3043509d616d820101460c6c20092c3105209d218dc201080229d481a8a5e85b7028c57a8b4b178a2a5a13ac6991b4a47a210dc9cd147636944f041b7892e01b428d413b8dc247b2051c0a30c9604ea0a2c5ef14f504ee051813b1f9226a209dcbcf0147086c13a83550276028c6f582db036e1a5437188b507b60f2442c831b095a0c840a2937886370f6c1e48859105a4e0412983f906350c8634984ad183d0c6e265938506490b6e10d8275096e009c3c7427587ae06dc10d82db027e0c8413a42db82760f6c1e480a30cfa17e42b6885905b636cc51b80bf017a0df47c2832485b70c6c05141b7836e028c09d821b05b60eec1fa42db85b606dc9ba8a770436028c48f84450a2e41dc99a44458ce640bc3208683259a3e2c18342db843606dc53b80a3039e0d3c2868673123e4be42d684ef06ea4b9408182da87eb073c1ed861d123e485c1fa940b229621f41fd897487eb0f6c1e488590cfa0fe420187d31bd6120a1ddc50d039e12dc1a782e9029604347ba81008757032c3e543998222252218dc97917690b6e27286ad10524b8a10dc3d704360b6c34a80a302760c6c1dd89cf0c9e236481742db81460c6c1d5891f11b20e6210dc21b05b61e447e5898f250e1a0c2f7935f13250eee4bc856d0d6a041433e86e3191a14546d982eb10590eae4bc825b10590c6e10d83ab14ee0c6a1d5c21b014629dc48f8399a5f240bc34189bd15ee057460943218c9e25c4190431b8636193c190c9cf205d0c6e53b82db86364b4c35791e123fe4a1c4df421b836e15b42fc813b014619f420a83db079221944bc8a3728d6256c09541b787b6028c1e4885923b20fe42b685f90cfa36cc5a984ca8277028c09d81b705b615ac2df8abd28160c8409f821b0d920eaa193c235064d0c8634885bf03aa262216dc0a3036e0b6c30083290cfa1a4c17d81f708290b6e05181b706420dc40e6832906a619f434982fb03ee01b420a82db25bd0c8622293c4836f04ec0db83f516660fcc86084ca836f0f5c05183f5036e0e641c9803e83ef19ac3328320836f028c19483f506d60dc409d81b70c020d4414c8d7f091e07da0dbc0a307ea0eec0db864f02760dac9ba8971205d06de051832907ea0dac09d82750c020d4414c8d7f091e06da222c329063a1e0c8d94415880e16421fac0a30f064c84176882c87770f5c05183918652076401f438f934a34241dc84a282270ca408981cd071e00f4099438f8a22254a18fc329107d0c3e441802d0cde0fd426941b79896502c9c09089036d09d653b8ab08277028c35a856d04ea04ec8ec80a3080e0bee0e6830e827704ec2fc86b5014619f41c88abd07b60f2442c82fb0a2a0e7c1c786931bd60c7a1c8c13b0ada47642fc82fb07220d4414c8c7f01663efc51b8bc309950e4605183db079219f42b6885907223e1439a43918d6a09943dd430f865204c217dc67d0ada0f2405183db10c90b7e1dd884682771ad42b680a30276096c33e8176827704ec05191d905be17e433e86e10d6a1b6c1ed83c9167e21641c88cf085bf17e42b6813b157a140436c8a37229a231a13ac3e1079e25b20bbd33f105904ee19480a382763f940518177072a0b7c4d5827485bf04ec0bb80ad0cfa0b7c300893a85bf05dc53b80a3027605dc05681d5135640bc34092f10b7e2622105c3db079221d20bbc0a302ee26cc5a28b2505f61a720bbc0a302761a541058177126227d2105c2df02ef04ec05186950df227d2051c0a3041605dc34286730d3220a450a86ad0d621abc515423d8bca23220bbc1770276082c2c0937501461a1450a902e82ef04ec1058177027e028c3428a7713b240ba105c68502ee1a640518a3305f628620bbc13b0cfa14340bb8601041602b47dd8b2d0cca100ca05420b82ee04ec28686b50c0219f47dd825d01461a145dc869882ef05dc05186850d3220ac4c14177827605dc0568445124a4dd45af4177827605dc05186850d6e04ec33e85f90d3220a43b989e1209a)) (q (ReplayFast.packedGroup 6 0x52421d9ce191d9e01bc0728f1b013e1bf471142c192ea3c5c78f82c11e3e012478c80dd01b2039478d80b107660fa41448caf042a163457443e99c32383ca4d8ee887670ed40728f1b08be444a160c0dd1e0e039478d845f018602cc6aa82c1091218b421c8f211e46007e2ec847b0c42167c00f42c181b63b3c02c80e51e36117c3e287c1213a0b048ee809e8583037478380d91c32039478d80b305423c8c2ee844f08620ecc1f48593058125de0b28ebc92eb0fe4790418f9c3200c4029806f01ca3c6c22f80c3016210ec1d584890ffa09c43e08e0f09ce063c6d68ebd068a3c524b8c62d1e4525be748895f92be3c621c0c0af0162213c42c838092db03943168f1a92d7039478d8969887210ec78c8965877211ea4b1cf2107f23c5a4afc16102ca3af407b91a881cb0394074813092af1d04067853d059a06fa4a9cccd19961b6a440c42504e90ea633e83a8882302344a784250d6e11d412d866b0cda195c32f8257223610444408a728ee349740c542e585ca1a7482e92490ee220ca1adc35b0215253e0a684b12235253610982d91df1252634485e08823144c114841109f122ce12d802c90db1ae49278ff690ab06cc3b0873f071a2e3492144a38cf21acc2f781150fda1af486181b109451dc60fc87611165042e0858103222a1dc486188548217144c04683551a76062c0d8810a90bb19dc42e44a38e9e128a392c48b07aa21b21b3c72506cd205633e8814928f07ec6354943819a434a30ac4f52799106630a8418927f0744060493d8426351449dd3f712762bcc96c8a52927728e45798a948b93172444148918ce6224249ac5f11a41224635e92b3205d0d8e3e6877324e50b1e163822522664bd213cc2c703f609e41b1934e8cc3224449a43278cde1984193493594120b1c53443ffa66251fc18593f500ee2c944c083ff175924c6107820d0059001e0038064924b013c6ef9285041a0dfa034c0cd00d1090e14e824322f513ae34993a683ff07fc2758ac903f629a23f0c4cf099612a47df459b94fa4aac571457b809e01248a244e58bda2e3a0a9c57b069e141c35b85fb084a13948a181530cb219ac2a3859a8ef715947bb87e10ef6476a13ac2751b590bce179912092470de405548d98dc219f446c4297898e13147d44047808e33cca0182970a8d245e1408212921b0d0c6b348fb840a40fc234946523350f0e1e1842e91b317fc7bc48c985da3f5245ccf1708d23c7a45ac5c5075d224616682c9138d21d639386a88e6f0f6c1e487371059016e02d8298908f19f41e683df0b12258239bc83f0e6e08ea41fc69312190c4e1e7897a85170764189828a902b1ad42fc89989003476456d47cb87ba028a3c7c67d0a322d8499582e90ada36ca3c1c5c320a91df62f88f991a411cd63588c248753144c1d444f3937613cc57a47198cee1c62393c5f10bca272238cc67915cd1be61e683df10b113ce0848c10872317f4215858706fd0a2e1c8828b09e51a5e3598a668c8f19d4323464f8bf62daa325c353039a1452323cb2b0c8a191c40085828c67412c3c082351a6907fe2bf81fe8bab12ac01644c38a12130a252ccc707b2096c25240b78d6a02da2d3d1e323950ade39b83ef056d130e25284c28b3717ec7d185cb010600622c3cb770b95160604683550bf6144c523805f1a76062412b825b163e03dc16e90af20c115ee1a784e50cd60c0a1bfc50726060dfa2bcc14b0abb04340c3455b8ab62a4c74f455b83320674759451b84ca00b220fc8c5083d14560889002802b0d4c2bd8579002a21d402691ae89cb109492c441f8bf6172c9e0841e86071ad4289842508ea450c0a78153060512de0159224894744545fa93ac88af20c439e882f0dee20a43b58ca516c90e7e132887482a3084c089400d8bf6141412e83d5084a2c3462e800d04b600b40a888c50916115a165c5ed097505c633a8814820f041c05184a317e1041e25180a3096e0e7c25b851b0a2a17bc0b8849702061a4c25094052802342460f83b7035206b4095810700860b2a0b8c4e502e2097425180a3022619cc4dd9481150a4a0c619417189ca128c05189bb152e01dc61981b302e2040c6848c250d62245a28dc4b70bde145481d8103092d145605184a315e912de2f780a3094626ec60884b715e91396051811309462f321abc10506ad12f6339879b0f3a2f1c35644a3897a17b42518ade897b17cc25dc6730baa18fc31e9008892b17b424a44b78212125e272863d0c9245da24ac5ef15ad054600d8150850f091c14342758bf209d2241c6750ab511162868ab6880316fc4fd43f58cee50621afd0ff11f50c6e3598922850f11748e94275817e166a100c517050d05be59d8f4e82bb0b8c17289e2822705747f2820102260c6c051835f02de09d410183f517d62f845fc84d50aca179c6cf43f58406169c1fa85651b3e3e0c342831f13650fd661b855d18290d7e100811301462fc44768c331822169c24a415d8402044c18d80a302ba0d7c51d415d814605741cf88630b4e333a1cfcbf111da169c81a902f16961a0c241415d955a169c43188ed02ba26ea100c20102260e7c1afc35f14810e7e18d837704030c6c08980a304022fc42d388ed206a23f45a5420181462fc42d388ed137618cc476815d82ba3042089c31b088a17b425184450636080408983510bda) (q (ReplayFast.packedGroup 6 0x27e1e88003013e03662378498813f101470c83d100060fdc78b8f1d09663c6404f8f1f08e6126204fc3b50d4e010c76784ed1cd902662478f2080b3205c75e4043876a118c8898e22806f048c767401f88763e6a001c0371cda036470c805301ba3c1c0018f1f00863b3c0cb80e51e3614ec02c845f003e030c057809904e20a2470780690eda1bf43818f150dce24340df8ebd0586139a04cc0371cda036470c805301ba3c1c0018f1f00863b3c0cb80e51e3614ec22f801f0cda198c33780c3016235540fa826706be0d0475e8f1500e20e149f3403780063c7c0218ecf032e039478d853b08be030c04c84890f8e1b9c0dc80371d22010c7678059015e05840b283e8806f039478d80031e3e010c767853b08be030c01b816901324ae403d409980b2039478d80b3087210ec85e8f188087000c78f801f016602bc05887771cda0264748809f0e62036c13880431d7a06740fa826702ce03cc41040db813e1c3405780b101661ddc73680e11c3200c402c80e51e36030c40c807d1e3210e485e409f815e02c405987771cda03841d98e1881330384073805900063c7c00f81a51d7a0674026809903d6027c8979344813f007c04c81eb015e02c405987771cda01bc0708e190062039c78380e51e36000c78f845f1c1227f437f829f054242b478a8f2311a60d0413385dd04e2206478c4099815e02c405987771cda01bc0708e190062039c78380e51e36000c78f845f0186383c7748e0913fa09cc37f82a1215a3c8c40c814100f9016626d805901323af404f8e6d02ce3a44026801f09b6016404c8ebd013e39b40b38e9101f2000c8de8836813f000c00f84db013246f475e805902c2036c76781631d2203e4a36409980b2058400f80af01fa0d1c0ab405981ca3c6c0018f1f08be030c04c8e6d00b23b3c07080e71c323c1c04f8ea902724fbc0718ebc827300c4029806f0e621ccc858870f10fe382415f807881c7038470c80430f55027e001809f1e3d01660728f1b00063c7c22f80c300b102660728f1b00063c7c22f80c301b63b3c02cc53b032e147437d87490371010e00f866d0cc619bc0588d5504e20d7a001c0e51e36000c002c45d12c5000e78e8003000a007c331866f0086133c1db8380800b000c70c8ea901ca3c6c04c8ecf0a7a0d640618d531aae064c002872b20ea3edc37787450e0612240df8bbb00d1001604c8ecf0326007c0728f1b0186391c3cb881705fe001475e8d6d0706016204cc01f016602bc05887771cda388c37e82051d52205c75e83bd0686074492f4003816602c478a80031cda026476780e1101a3c1c14f80e3033e3aa2071ce1900623c1c037801f01864efc9a18e0f03d61fba04ccf150362026470c80e3027a3c7404c8e1901c63c1c1c2829f032a000c73680e51e3614f403789ef036e239a04cc195000639b403780e51e36030c02980311e3a0164a1d86fd040a1c041b0811f1d51000e0728f1b0186036406e80db1c323c1c7678385032a3c741d380590006063a02cc53d0fe5007e0728f1b0186007c78e80591c3204e473680dd01b63c1c767853d0582026410a943b1e2a1c0c1c2819527c50b066aa8d5908c2117422d8f231e2e3c6426284c7089e429210ac1391cda012478e80591c32036c76780e51e3614f406e8f07003e030c6aa8d59013250ec383862d0dde3c8c7908489106a10e46e6859c813304e473680db1d9e016470c80e51e36001410a80991e2d085609c8e6d01b63b3c06e80591c32030c1fc8ea9268a1fda0c7c053032a2c044ab4139831e02cc00f80b102723b3c4068f0700b238647dc827104e63ba402782150b1a3c820dec45b1e31063e059801f016204e4767880d1e0e039478d896b12e1050620c8f188273016470c80311e3a007c0728f1b0a7a50ec37f87030e0e42b437386ef0f623af409c843908760b0209cc0e51e36030c0578cfb00f61224748845b12bd016602c83fb1e2d016606c8e6d00de038476780e31e0e3c7400f80e51e36030c0c7843908763c641dc93e90c2a136c75e8165032201640a080f51d51016622e80590a7a1ccc09c887f0e820b0c0de418f81ca3c6c22e80e11d9e3c7400f89730f8a1f0c84e87b3215a20f406c8e6d01c23b3c67d8e91018602bc03d818f02c2059426d83e982b23af21d5cebd05834fac78c418f818602bc67d807b082e25ba04cc72f1d51007e0728f1b1e3e007c29b8f1c803f039478d8f1f08be25d478b82c11cda007c76780e101ce3864783803101323c6421d818f07560afc3fe409981c2386401880e70132039478d845f0186106424487fd0f86383c856879304e2352a04fc1a11d51007e04c806f00b2039478d845f0186007c04f87c112d2122200fc09901ca3c6c22f83e91c32038c783829f1e2a007c3e287c3213a42b421b93bb1e3110de06180b10bba10648bf8ee903d232bc21b8271068a25dc03f44198872259200fc0e51e36030c0598d55091210e421d8f21003e3c621f4c19701ca3c6c22f80c301660ecc3e287e9091210e421d8f19298242f21d9d0b11c45026602c80e51e36117c0618f2312da3c1c0738ecf07663c641da843b091202643e287c307d21ecc20c43b39e4625b478380e301ce01641d9896d1e0e039c767819701ca3c6c22f80c3016618441f487c50fd2122428f843908f7136c85e43e9a13a) (ReplayFast.packedGroup 6 0x18408086150b0e00c40948c85009200dc00f4049835a2cb47dd852b1d26010e12a80c0806f00a425693c70cc6040430a868101de07e48af861d1e4e010c34c863b105e1d6401b80479e523d8c2cc8f58806f3c9c039861f01aa00dc0238e711e56093421d853d1425011e152859926a63ada01bcf5b1e5a3a7475d80371d09010e30e8adb1dce3d6c7968e9d1d763d8c7428463006f0ed4113403187f612b4834861d271a03cc003801f988a26344c789b4800f3d047a540038d16000c9e380030f0a1b24003914b0b22225c020915c800f000c34593cf09960f4c20584730fc21262001c00307b61e14364868b099a3e842568591112e4572001c3ef07e21e1435f868b279e19f42628003000e14cc00f88ab0b16072a00fc1a9289d001e1fd87850d961314298867d0d160fcc35f87a5065a4ef4001829707de1b341eb86df279e1a541e983db0b1620b4108867110f603bc0e580fd04e2395c09584ff081a457c0c5918b000e4fd47928dff0f12517c18586770212059c56f8d070f91001e5de933112ba062c0ee80c3003e38cc0038fb90f561c0c73f86e90f92136200fce5d1cc237d40cc87d0800713141f983ef07e21e1436686cb0d7e1b241eb86df279e000c8ec8faf07a60fec1ed866d003e47649e787a50d1619f419693bd006214c4149802d026a48245d88155025645149ba81b1231629dc1ff90f712ba21d43f68fd7124e274c50293af13c900c629991cd017606b416a401f87de0fc443c8533035a06a42ae802c800715c47d7400192ea3aa40018f191e2e00049dd4005868a4222000c0011d221eb47db9447102e467417f8ebd19263c52001c003003e39b2001c09900060004097400387f6101478b8f1d00023a4478d8031019605840b38ebd1d52000c01b8f1f0a6e001201bc4f508f23ed2001c45d00023a440018d550a6a001478f84f5062e153c685854903e60a6c01487f9279a3e9c0cf8809067e3c52002c45d03420012018c0f31c321eac1388031009e4572018c271000636c470c8ee91e0e383c3ff401f889e000c63f8001231235646aa80030002007c78d8f1d089e31fc0b083b91bbe01241f18601006205fc283844d1d9e057c78f80e50ada38648af84148063000c024844f07720f8c63f8ddf006200dc26884ca806f180400084a9260613ec498887d02ea105409940318006113c6ef83b918fe4fa41b69324803f113c02483b908de3e4c90084031a120f8c8ec8499008e2492009c0d31931001607885208003001400080030026115428585011cda25d478b801f1e323e4c22692bf1e363c7c2ab88b91e46032c0d28ebd0ab63aa43d480f50c221f6a00fc0050006004c22a8e6d0002140429a8463076a007c70c8ea902463b3c1f38193018e01643d6875102ca3edc3738ebd28de458c0ac836103563c5200fc0050006004c22a80431cd9004e0098f1b080a38640028e051cda013471186fd0e060814374801f0966045c07b80da803f3c746b88000802725d478b80050006117400f87c50f8242c4a218f19006239b47118e1902463aa47678193002500c62278090803f25d478b801f006e3c7422e8485009a0014000853500f638640688031091239b421c8e2307c61c0c20586e90b1a041c26c407b92ea3c5c22e8485000214d40918ea9144e3b3c0a1819301aa0a6c009874122c60b0c03d40379e3a1174002800307723c64a2187c5006e386409183c51d9e31fc07c8972806f000429a80d1006203e4244401f9e2e117400280010a6a000c01b83b907963c6463f8e6d0196007a01bc4b31e2e3c7422e80010a6a135c3ea8767207e1f149dd8f190996149423c93cd218a10e473680cb091100c60028e051e36000c04880010a6a03440184005800a39b40be8ecf02f23af40c88161000200dc04f84051c31027e29a80cd03721d14858809f27e63ba204fc2890fe900de78d80371e2e11740028e6d02fa3b3c000853502c2035404f4037806e0fec70c4037800a39b40be8ecf02f23af40c880010a6a058478d80d503721d2437787452162018403493f31dd200c414883f9268900c621c844f037a1222002c00102c214d40028e19006e3b3c06c8f1b018a388c01887031e3e1b9c4a540d981b23af401b8ecf000a38640008f1d018a058429a80031c461c0c37381b9237e065478f8f1508e6221a06cc0371d9e001470c80010a6a1ec41d98744806f073c0004005806e101478d8001000a058429a83fb1e2e117404fcea900b3064c39180130e81001606381cf1d9d0006000840507ee386478b8ea9000a3c6402193bb1cda1eb47028fb702f20162002ce191e2e038406c40019e363aa40028099009a027c0718f170002066475e8173241103e621d8e6c81c7038c78f81a9009a3c6c00183b707f611f470c80d101820a6c9d28ebd01ee313412f802c80033c6c00080130dfa03e45ad8e1881f3048c04c40f3880e3c8203dd1c31e0d004e81f820507ce004c867403181aa00c471186ff0e0642b4373807b1b0e1ec421c83aa81cb46fc373830112c5038e78d85171d5203940718e1881cb258c06881a1000223ec63a40e387f6132a070c453088e39b40218f18813f1284663809f1e420fe478b83d11e3a3c6c2598003012239b41e384071c320c040218fb70dd23c6426b85371e3e185406dcebd102e3aa206cc00301b1))))) (q (q (q (ReplayFast.packedGroup 6 0x422c17b419983f62bf20c8c5f10131063e35b905322a9060e0fc87ca814b17c46ba86a880b71b2402d80a48027065400940478036011a0bfc6b710d905f61a7857882bf197c0af41798aee23e2008c619002105de347830e82e715dc50b41698dc2076a0b3c6b71441058e1a9818282bf195c0fb41598bd210fa0abc5f11989055635c856b0cfa18049c080eb1796220c17485c8828717bc44841418bd2224209ec40d0f9104e601a8051048504ce33c8c8f03f648e2011c5670045048e2f49012823b181c3be41178eba3da2086c6790b7103e61d186450fb1000e2e1800281eb16f44a440f390c20dd405640f1844a2d42075c04f0b21039e7358e71048a37e2072cb731739038e1178a3b29062a5a070c52f19a1036e1e980a281b319f44ca40c58952401a05dc329051502264a784250bf64634114864f01120984136409f8a260d54046877081370d6419340998cf20a3a04bc5f10cf207ec7bf4065859217ac3578673103a20e435e8f7f205e12f4689860b0c1a430c388874b0c7e190c8ca85d304f60cec01c87b880ab17b410187d70c92441a022c609059a1c2a01ec203059a17b47b68966802f00cc00b8059007717b410d4033845e005e02c926304260b643308099002e17142c9803b007a0cc417f80451d9204940948e8d1d4638340788033288e3edc3818065012e026c6e087db07fa3bc2022d26300b200ec33081ff071a1e7441586990c7a027c977403d8cc2084c16c8eef1da607fc1c6879b0f3a1dcc41586990c860114081803c808b35d41098eef1d2a011417084d50b360f4416d40458426073c02a403d85f22bd201dc0170b8a198402c821305b200ec01e80451c1a100c1fc8ef51de21cbc751404583fe01140fe89c7040e2772022c1b1008a04aa02ac10707a213ca022c0550186035406380cd036a38946f982e1008a124404940558b26015405d80c51c0238ac71085a328de385c394872b03c240548b691d7046103162c9943b05ae1bf410280c50b4651bc75840c5a8de3a9a05dc5930b42169471582d71e2501562c980551c02064c36283f31c410156a1d86fd040a0fe402a8e471d59015681f8593292100f60d8821305fe1a1419886991dde04cc70f882f106607fc0818053006a0334a1d86f70ec2126c858838713ba293445881950be22e8ca648f708077101c00bc66100b2498c10982d91df23ccc6c881ff0662005c01d8a3b1d5e00f40938054807b084c7578ef903fa38a406682ff007a019202ac1b124c604ac030859300aa027e2f88a9680ab1af47c88d13103a1d1c23080d51b92093a01ec6fd040a391a01dc2d90cc23ccc19882ff04263be40ff838d1daa1e7c09281290dee3a5c7578e29007603c408e8fb70e0600f44e3806301a23dc201ec2d90cc23ccc76a8eaf0662498c02c82131df207fc00b859305fe04a4714838d024a3a5c078811d0e5240541168f11062a3cd40cf907500aa1e7c37b8a9703f603ac7b888b101a2532200bc2131df2005c1c6879d10561a643418a9125ce2bc200bc2ff1b22027c00b8a35175211aa00bc2131df2005c54881fb15e1005e7998e29024e3a5c75784e11f6e03c402a82131df200ec6c88683253220bc4138759049e08840cd8a4d1132319c17a80171cee15a401e865107a2127c2cd409f842603347578deb00c243dc7888a3523261a0c37a40998cc20b6404c85c51e6d026633082d91e62198402c82d90662362c34e88290f9a3d3c53a928b0be215cc04c83d114f902666c487bd15060f541e2886480f7142c286810680b3084c49d8b4924c601ec2d482d91a5a016452987d7139501ee2d4821312760b645a49263152a01666968f7e804b00944d4801f0e6e1a4c0f58322804b19f4012856b003e079c54d8007081e05da012c01f23be079c39b401f80060f4c0518a4323b2007c00384012469007e1e980a3000e000c00f91d90cfa1adc25488010c3a112401891e505561a4c157401f87a6028c8ec800315b64764003801f0c3a00c200fc3d3014647640018c2b188a007c0038d1b229a45c422491831606009407386c90daa0f5c2af871900b100c679c8e3d04923c1200fc00307a6001c1eb940b0ad637ac051856123b22fdc00f8a230cee28fc5828c44803f2b6c5354007803e0f4c05191d90006001c20283fb07ae132c8a5940b00621a3c4be4031807a049c094861d1f9200c2003c01f0812000c00f83d3014601ec4d48c4501e647641fd861d000d01ee00f860123b23f22024c20110223d92018d32b15b6311490a80311e4e4cbc2ab8048803f007c0f4882c80b329dc355871b20160c643be8a3f136e1732024cc390f922fea00fc67d0006087c4d483d307ae162c2c7801f00920fec020804709964f1c32e807b0b0e1874198805880f711e485e844d0a4a1b8c36d81051909012602083fb008e00a462280ad0d6a132c9e385870c2a11343318479217a4ddc27488f50dc60ec4434401f8cfa162c2c783d707a6087c4d48003003d011e01387d2806318ec0238f5b1d3a1bcc742401f87f61014256821f00da4e3426593c70cc6007c09380f7021a21a408280490c3a00c402cc00701e500c60188c448093161c23c90bd0a6200de12b80c0806300dc4638030806f47045449413169d00c630e89b913d5007e1fd93c70cc6197426584ad271a01b42028029043e) (ReplayFast.packedGroup 6 0x12a42838355031a1adc039806f09f239e473a8dd9024e0aa46fb826f00e601bc733825b0bfa002a007c1110059002e007800b014201cc037804d04d200b42c383b70b263a041f687ad1f6e1e5c72f41a58032095c2838a8b06aa266a0c7c36d0a0e2a2c00c80b10a0e0d544cd811104b60dfa0bfc5fd029a09a40a4802b119e0e420bac8e1120a23fc64a87e70eb6059e8fb88ba8033023400c80fd80e201cc0b3890a80330064283890b01fa02340ba848711e105d61aa867b00e20a3459e8ebf0d463b1207ecd1f1f79039e03888e311aa17bc65d88a48033039c36480fd02ea242c0a4814d0032053c04681188033020404382690b96096c00c837e82f7336c478417592160234038807302cf01bc4788fe5120a23fc66d8cb5192903f60468dd101fa059a0b5c14f023103f607e80e71ba21afc043808d02d64c0c1bf842904d207ac481416b81ce3744046816b0d7e3744268867b0d1645e426983c3017a13da0b5c25b010e052c565802c81fb05ac12e890b01ce05ac6e88d1f07721afc0ba817b010e0d5433d825b0506095c2ef802d24be3dd407e86710d3e1a3434486a10b2a4fe49988ed882d737440468167921623c4077814f159610d208cc8f101df2474039806f19b61edc38890c30bde01c42e9921311c1039e0bd83550cf606dc00285d10db502ae08c83550432039c002c07300de1ae435b87bf000a03bc65440058f7e409435b86b9011a001413780ab017e10ca08cc11921fe1efa08cc0dd023222ea092cff11141046608c80e6824301bc0ab4119869e2274038806f11c247dc90e878b03f606140ab886e821f01bc080c1570be23df2078c1fb10ed03be930817e81cf174499640e5a1961efa06ec32f1241033667a91f681871a5400b40858be22932024c1cb15dd00a635c8922804f07a414c401f9fca007c01480850d96142428184c1004e01244ad8fb4809304ac09684070e99009e250929d010a140c01385fd07a23e8426584d107e2095c31285ca80530f5c197802709420f647f283d1010a140c024810715522d848258028810b0f1c1ec8cf7021e00b412d80268093096c10b4029988a2d5c6204027804e0cbc7f283d10092041c1eb84a1003e412c2ca8c451882187456d85c50b9e3cb40788a3e804f030c12c83d11fca069490b8049020e00a41eb801f0942412c04284a10186009c33f8dd8810b1a2c0428c4481870f1c3a1804900520f1c7f281050daa1b2c26080c30daa451413780b108a9030e08283d91fca0f4400f884b04aa2ec48108299226205aa042d35d06622bec79d8a65175e0bcc072403184b200b2014c01f00524d3404289b1006101f60f4802c80930f5c1ec920680530f5c1e8801f24da0fdc1fc83fb00522c440d381af026204ac66992f923920122014c02907e20f1c0f4807c81230b2c51d4049820604940248b45210e2bba03ec4a107b225ec4ac88a7005a14cc9e5807c8053007c1f88029006202161e384a107b2213c12c88a7005a01f6002810080633fec40240299fca0f4408383f107e6189c1fd83f90942007c0d784cd0d162b6c0188a42804f0f4400f810509421ae435a86c10cba199433486b70d8624dc1e39217015626c47fe8fe50e8600a4048829921be088c01340298d6a1adc90b80ab0d72059c0f38d39004f04841fd934c803f006ca0283b70942412c33f8693003e0f5c1fd83f9075e496c849401f803e006c17482eb020a503c36a857a80370f6400d801f85da0bac84a802c80371a4c250867f1fca006c1ec833c803712b400f841b0d2613340d6801b207601f200dc4ad003e00a434993c707f202e406184cd08ce478c256904b0836006c349802703a206b4176812b20aa005c0828deb064a200c04240b987f64f1a014c01f0172006c01380290cfa07cc4b040b9803e00a400d80270cfa02e2061c4ad2096030c1b8802704760ca441f40c385da4c8205cc58b12c101f66848320803f12b4176801b004e1a4c2669449278e0fdc00f807d107e0c948f18c5f024a162c0de8db30aa2473203ec02700361e04176807d26c24c8203ec01f0d264f1c1fd807d0cfa25e42c5933f031e103a03ec0270036085c00fc693278e0fe482a83fb095a5124266802700361e0403e8029114e07fc1948125003e119c6f58439003e0bb40778325035e005c13881051d4a3b2c70a8085032603347dc82ad09ba039c3e8407d804e00a445380f7020612b417680ef00361a4c17f81f903fe049c1968329024a4f1c5bc847d0f020fe400f8467087237ac19281af00fa20d401988b504e204143018085055a13740608b85018602e499f88c90bbe446c12e8b9f03fa276c24b85ed1462481450f40b99ad637b48b29420810b180c14c8085100901f621c81f921ee02e415680c1018603740738039006609c403e8fb90e1a380c83a811883ff0bb40138693278e0fcc9b141fd945a288c5008fa513bd07de12c813e83eb0f6c1e488590cfa0fcc2df856b02f2220a0f9c589003d077633e83f30b7e011c0bc882c82e71a3c1f9801d02e6356c2dd41db972a0f4c5fb41d187e24f1c2ea84ce806311248f28030814f08fc05341cba22a2e420dfc62b172106f633e933f0d260b7c01641b786aa02da0dac685205906ae16689f0834b0f441c740458bca01120d0c10904060bf41d183670ef106767eb882b0337)) (q (ReplayFast.packedGroup 6 0x2bac0558c29019a309402a8a2e819b027c3c18c2e818b000c61240ab813e30bc2e09054813f2bac055809f25422a1a055c09f150e0c1c34c88290ee620ac2f8867305ee1924354409f80e630941e98073184a028c0fc8be7013e202c5c5409f80e6309405181f917ce097497c8141185901ce5758a2f0fb2191432483e480e3387471a85991c7901be1e985c480bf121c2f787c9177e402a00cc103013d002e33b86bc800b017c00c800b000a20a434c864307a6028c47881f9018a0c1445d40198032017e0058915110a0ddc45d401980160064038889d11760f4c05181f904ba0462002c01900de09743c3800500e2017c0398125114501ce02f80ab0f0e002c8fb8cad1179017e03981f900be1e1c06691f711c1033600c801b115901ce03980dd00dd01ce055800b019a1a6202fc07300e21f7c64a806f02f6017c037876b0f0e00640ba810f01f901be3ae800500de039409080e7112603c445640e783f2002c07380a301de054a073c1210ed61d740d2810f01cd048605587870eba00640058121111247dc94c888d0d322464342857325a2222a072c15701561dcc005819b111103363c3877300e2190c19d82f7114502ae066801f01550336066875d000a01bc0ab8888819b05ac07280ab0f0e05241ee80cc829302ac072816b02ce1e1c8fb814882cf10e43c391f709661dcc3fd82f70c9a059c2c280cc82d703943c391f701561dcc00c816b2526006c45e416b8f0e47dc072800b03f2028c0668149840621aa072c0e501ba002c055876b0eba01cc0378149014605ac4878d25111d05263b9875d03f207b494992d11186031444540e581ba001400580ab07061a541ee801681bb097400c40ab8156063c0d3801904ba1e1c00582cb0199017e02f81491201017e00c80050706109412e80e501ba017c1148257163d039607288b0834f063c3c383d3003203f645491f701f9063e0d2817b03f2069c077818e8243048400241a78eba0014037889304ee0b1443b41a58eba0014037816b034a224c13f8876834b05ac3ae800500de063c487827f10cd063e4478153911201cc03887df192a22543c38739003201bc8fb8cc3111a054c426417b81b6002a077c06f01de00120b5c75d01cf0014037818e815720cc3b0875d0016001403784390156039c0b5817b0146063e0ab889882f701cc03887df192a1e1c3b9875d0e72001403781f9018a2254444929323ee330c17e888b111a24cc426416b88721e1c0ba81f902d505d600c800b01460974066416b9176002c3b982f70c92050a073c4390f0e1d7400c800b11e6028c0fc80c5112622b48fb825d11b50316037827c81571dac08740198032039c48e4019923a002c038807300de0064407881310561c843968699122a1904341891907a623c47bb890519b622bc48540198d5e002c33980730bca174c31f9138800b002c00280190d31028612e915c803322ec005868511a2006405088ea803301c48fb878d0eb61cb490e81f90c7a006405589148033002c00c807100e61f2c4828c9511fd00660058019018a1a1446840c58016001434c40198016001445d86b70292245400c929905d2031448c401982922454005800500e2238490e8019253207e43008abd12310526165800a82334874470410f80e601bc69240dd8f0e1ce4038806f23ee043a066c8b123ee2372002c8eb01ba002c1658915117619f400582cb023209c44148149113600143b5878700e601bc8fb816b07a603344cc825d120e336c477416b90521dcc39c800b00e201bc0b588cb10b6330c949818311ed05ae414825d0f0e47dc3b98739001601c403788bd10a64a4c66181f90f96236a0b3c8d707ba236a0a4c6af0bca44dc005411990521dcc44e88bb110a4bd4468410f9986214a080c8290ce63dca06ec0dd11d503962a188a2800b1ad400280e481bb22ec414878723ee0282066c67d07a6266446b8ca51721028618f88e08017037447580a100162272050c885014207ec45d40a1917619e4164806f061a1924087400b8142002c038807300de241442f801f11fe32543f3873f0201028645d81491242037447580a10dba242c64f81b30e3a1e84886888481430334470834d01ba23ac0a480a11216327c08c873b11fe3f5c3e7927281430334470834d1242002c07280a08293002c42f41198ba24e3a066c00b10be0464684810301990466038806f11fe059c3c6871d0203330c45d40fd84ba235a055c6752321028628085d124a9002e49080dd0156002c47580a123ea01bc44e88bb0cf20402050c0a1001604fc0a988eb12162274039806f02ae1d8c390817a803301c400c889c81df1d740ab40a1801622744708071003322ec873888480170064005807100e63f940ba401980320f4c12e80a081cf17949328d02803303f4005c01906aa141c005814f06f609743f8818904b209540738b0b038604442138fb281cf141c1aa814f031210740e140cd819a22ea005c00b07a600640738149029a02841aa8411056a096c39240e78fe21094050c073122a483448e400b8a0e00641aa890b0016062447887f100e201bc07784870852262c732400b92160464039890b01420064037814919c239f40058e67189a0692005c90b06aa039c1c281b1029a006433d807300de028473c8e75050a2cf4350800a814337440c7816a8017) (q (ReplayFast.packedGroup 6 0x13602e8033009a36fc6e385a30c5a372a026c05d0b2600cc01c86d30d9e01e42d18de1009a0a646a29425006a01fc0318dd680f301742c9803300721b4c367804d0532509403c8d3d1b9e00d44f9807e80f318b46a48ddb006a01fc031ca29226901762c980330072363c6c28c690b4a168c6be8d9500f232746b9805d1af2335c153819f03ca018a04ec67d01c501e601c804d1a5619f436986cf00ea0a640714063a84a3602026c04f28e100ce3298659006611c40544033813a00cc03c804d0806018a03fc2492369018e01c8d8f1a8a0924067803500c61bf437f8205209242b4a138d6b1a8a00e46c786d30d9e07bc03f80e901be348c14c8cb31a86046c0b28d0480ff221c67488171a0901361fb809d00f200e436886d30d8e1b3c05e8d8f1a8a371c12480cf006a406418489531bae013403f40bd8b2650f2054c4730991027633d867d1906077c2e2403380f200cc2018d44806700cc2018c8280670fdc0548593007219f436986c70cf600d404e8d7d1b8e36ac12480cf053e018c37e870520921dbca138d5d0b46372c05e8dc305621bc41d68d19066a00ca04ec03501520fdc2c980390cae194c2018d8f1b6e16dc9568249019e0a7c04e82b900c6031c07486fd1bd240fc18b93e11bad031e0d180c6815302a403c943d1bd236dc0d18c831a8a00d401c8d8f04920a7c06780c707ee371a063c46901fd02f60d1846d01fd02a61fb840300f200e46418d8f1a8a36dc6e380cf049200d404e86f10a9a2614031843908a61bfc65990ad22fd027664180350072363c124829f0da219f436986c70cfe1b3c6918195013a118c6eb94250772111c6598abb0152254a04ecc830072363c06780fe80ff19f433f83b9088e0f8a03cc04f007219f4369867f0d9e084c25b8c5f07c6114c0134059a0822bd201cc1df0cfa19ec2e280591b4e0e8469183931b6e065433d807f188a195c36781af04e201e405e80cb0aa622fc6f68deb013a06fc6b58cb31a8a015c2cc8039018e371c1df860f054e02f40f1812108721bec21784db0a621ed46f4407980b201fc0d782711b4e0e8469183931b6e065436886d305a61164065825d151637ac04e81bf1ad632cc0b58d4500ae0a8c01c80c702b6043c68290ad02ca01e20d7c67d0cf624f202cc67b0cfa51a482b807f00b2196c0658deb04ba452419240cb8cf6187456d8dec80ff06bc0d98141105e1bdc41481bd013a32cc6f58d6b18aa171c15e85ed221218dc0e1807f03662bda03fc0cb08c20a943ba8363077601fc38487650c2d070e33f8c12837b06cc33e8c3a836706cc0de8e071bda37ac6b585991b8e0fdc7038ded0b32371c152867d03862d2c112867d1475070e6f082ff013a32cc06581bf1a8a2cd41fd8c82837f19f448b41bd8cae1b3c0d78587117e172c23f91a683674a6441487fb164d06be30e8ded035e310c33e82cb151906be304867d059630fa073c50d0d72039a0a7c14f00e506b638a8d168307060c820405f8cf2017a0d3c14f0a0e095449780c08193032413982d0834b1a1c88c8feb1fc1021601d88290ee602143158a62833b19cc35686bb03371abc0928af882df0b2c0b74199807620a4339819b059606647e585e518622e4c6078bc909aa0b920cdc03b105219cc8e484bb033323a4356418d807620a43b980a303f206320c7c57d0d5906360a2812482f707e43568fcb0c5608f20bac67323921ab20b9c5ef1fd101be34a80a300de502a0b5c189213e06320b4d21f0a81059e2aa8168828b29243158a60828300ec53f412f837e2bba080c62b197103c6080803a81cf0d3c92a40c58412031206ec5f1033103568d0905101b902162f68084815717c40a24065807620a433986ad0d6202aa01dc06511ca00ea032c03b0d321a0c16583d7187500ee03286990d0618f431f803b25c6039c61d83db01a9039e2f688c081ab036c34c86830cfa18f40fc820d11221f4c2f283ef188625e4498409b887a03c2023c20f07be028a01dc3f3007612ac9c6403b81aa019401d8047020a01ec1f986990d02132c9c693c70a5a196433386db0a9e026c016823504b605ca04dc07b07320f54083404781aa01ec1f980650d9217f430181070996452c0e7852b167e039a01dc1f9007607e402383f3025e2f3451d938d15ea0674027879d0f02026c88c404787e6019433e80db008e0f2449840f1982228944318ae681ab1a7434c863d03ba035426a8c11144a1f6457340d5986628cc3ec8aee80cb1a6434180f100ca2a646d28c3b0282036a032c0650d6a04bc34a80d481e3019435a812f0d2a4b8c06ac1f5002d01969258065025e04940fc869501b6005a032d24b0ce61a6431e86ab0dee12f409782ff14aa2b3c45b8af91b3a1e8c8ca8f7100ca18340ca846101aa0da413580f082a70b2c7e88152825f0ca405d869d0d321a0c34089b907e6412c26593c7095212ac9cb8d35239a08d47d9806b05f651ac097415785d20dcc11b832482a70b2c61941498426041a0a0c1f90be2049209dc1f9024b224431e8649216d0016002883a8243001438f4119800a21fa087c00522b503f6002870081e3001488b40258b7e0092077c8230f5e29ba073c6912706188c2d840e58bde19e4243900a81bb1f641018edc819b1404292813a818b17d43ca409f816202cc4284073813e30bc03980c48157) (ReplayFast.packedGroup 6 0x22e8e4806480cf00e40638951099607240eb8fa119ca199c0ec809b01e60d5c08c80371f864f2c301810f1f46022c033818f04a6030201bc5fd113e11dc01b4119818e076406140f3813600e4063895103921a4c34d93cb0996075c0ec8695002e097486883f101e503661658cea81af25544a040398362026c06381c903ae07641658039162a02b44f680d7168e0fcc2b988c5044647ea06bd299026e20ca063c09b018e007c1e88148818f0b2c57a80c70137073434a809b039e3f9400b81b1059602b406b8bcd05960e243ce882b094e074c2fb40d784ba520204dc1cf1fca054c16581cf186606c47f281cd013600ec419876110621cf441487cd0a8a05a422f82cb12222f341c6838901ae0a7c0d181190dd61ef429140a78f7a01ca038c2cb01bd01a612b91c280b301645a5406787e2132a01acb810fc62b92017c6e1143a23f428681d5097e14d4138835302c20e0c0f281bb0e8a42c403880670f56250c034811b01b200bc01a8b3f07c600ac25b86551cd60a54776407182c214d41c181e503761d1484e88fd0a1a289c0e581d50dc214342029201167e0fdc71a8e3727c2164c053861d00e107962868a270dc207540f28405167e382a0f2c6e103aa1434033811b02c209c43d5850d167e0a3473441e3839e23320f0d0f300e506b62f286af162501861e98c4115f6179c35781ad2502171c03041df8c06142c08d41d185420a9412541b792720b9c24e8fb100e5006600c9114804300840db40b7804202da0bbc02102ed072e01092b6838700845c441bf80422eda0dec021067906ce0108ac4835f00843f5419f804226620c7c0210f7505fe010884082f300843764171804221ea0b5c0210881059e0108f8e82cb00846f8415b80424cfa0a6c0210fc904e60108db282430084664411b80423eea087c0210a9502e601086da80d700843384061a2a6311a003c10f0d2a0ca40358129000e0fec030825d002e01b68ae80da80c3132c08d8061007620a403681210d6605c405c4121972213545c140b9807620a43b9862b03f2036c5e0814d147501b601d88290ee604840368a030c5607e406d8a3a80db01b40358061007620cc3b0882f0eb202e409c8b668173008435a803b10521dcc34a862b03f2036c00b85fd020a4e343e985470171053601d88330ec220bc3ac8139859a44641278359043a13aa090c03b105204845de8170824300ec0318828819f0dd427740b98b5a2c440608233100a467a003c693023601b4035840707f602e4003938d095600b425492f902520ca40bc803b10661d8441486951bd6467c1ac934d100a33842d6947b04b2033c961947882370feca02410f8236043c0a6804102520ca409c83d70242084a09cc1f912a2019401d882f0eb2018409c89510bc617bc0ad89d506722b0209cc13913ad056e03984910aae145c036803b10521f7c59b840d0b5a2c4406083fb02b5053608d80db021e0ca40358129024e01b40a684910aae14b434a801704ae16b4060415b817e452c2b7414d81b61a541948017020e12543bf825d02b605fc0a688b282b700ec4148673031d048612d84c2821f1a5408d810f00c20ca4035812101b6005c0b683d1094a041a090caef09aa00ec417875903f21a4c09089db02730ce4561412187ae008400f84a1103d046e2038007007620a43398af90d5e49ac57a410f8cce0fec9c640ff9d861ab2075c69d0c5220a2074c50500e5037e01c8b4a819f2a5c9808a3a81972c1c5cb40c99696038c82040c785963952028c6e106a200cc1658b4b05c61a14820917703f2040c2798051020d009e013802c814347642fc856d01d6028205ec063059a420a054c1fb058a19e47bf409d869e0714923407f8be2019203cc92d0d59018e101846480bb083c106831280a33dec8e3404d8dc2059a01cc033208207e4083849b02060b2c28784f280670b2c57a4021a87200840f4804f18bd008601c80511b1e00e40288d2b009a35340f08c69006a00cca258d85004201742c985ab0dfa412411594290b4231c46be4051809a008402e8593006600e436986cf00f2014463d8c650c5a509c6418c870eaa018c2d0916d053231cc9f08c7680a30174026802100f2164c01980390da61b3ca2580511aca18b46b58d6f00c6168414c8d5d0b561bf481f9135284a3582028c05d009a008403c80350b260144a1340798b2601340198c611a4e34f4143862d1a6e35142d08d48804301e40108c61048e349a010c249004101e601c8c691a5609146a6406380ba164c33e867b00c601340198039175201e46348d2b1a9a512c16b85ab12761a1437e8ce72092433203cc5930c5a02746308d271a920a1c2d08d3680c70134019803918f635946c28d3d2896091c15d942680bb013401980390cfa19ec33f85c51906363c62a8de11ad6512c14e82470c5a18bc6f686211bae01746a281390b560bfc38294690ede0e0c1688271035e054450e816e80bb19f4109915f04e232cc704914f103101366f5805d0066018c03c804d00ba00cc33e82130b2601fc2d18de11b8e3514124935480ff19ec33e80170706084c2c9807f0c5a3524124803518e2372a03fcde31b7e34f41508249006a01fc37e8705207e1dbc9f080c91b9e5094655407980ba00cc2d285af1bc218b46f6404d80ba00cc02680639906168c643862d18f5)))) (q (q (ReplayFast.packedGroup 6 0x142c0bc400d804a097402882cb0026009435a802700b20f440ef8b4b1866304465684d5105220c439e80670a7e1214006804100e50036044800c80cf1f3426a85170f4e029a02cc0510596004c02c80278026009c11180510596004ca4080250ae6021ca0a402780ce004c02880250d6a1a5403881670dc60d540468257002217f41ea81c7078a01ec69d88cd05ba03dc0134067804a01fc1ea8067001901fe02880130596520403f80878c0e01741658bcd1d8e070203fc68f004a15cc009822306c9016e081805a8027004c337904a80f3135422b404b926a2a5a009c0250026012c2b986b504b60f540c7404b804a15cc09c8051059601fc54b401380de01e401285730d6a391402882cb04b6063c67580250ae6097435a815b010e004c0898daf009607340b1401380a2004a03cc0510176004a037c05100cb1a540a8801680a3009435a81f500c9012601d88290ee6028c0fc8145031a4072012c02507ae0142012c05100920094032c0db1536079c4d44049804a4bc402883d3014607e4024839520823f2a024c19b205d0096012831f00c90096012808b007620a43b98051012201bc03c84d5025e2e4402481dd05ea4e7c25a89ad1f8226ba037c05100ca00ec414802501224dd43b9867301fe1ab4300879114a22dfc315911503f2040c194806f0d22454437c8847046a0c8a037c06500de014203cc051007620a40128091250e4dd41e9807880df01bc194815e80f319cc03c402580ca0ca4028809b004a027497c8094813b01946f591ea804b0094028409b80ca0144a199375012b00ec41487730ce60f4c0bd80a281233f2c80e40658d2a022c05680510dc60244300809b012a00ec414867300ca1ab4282812126e9026e02885ef0bca0f4c5fc4091815a00ec414877300ba19cc9258090812b00ec04d882881231ab432486af153a1c5c8f0408b8116024448f80948137028c0fc819c812b024406680ac8123014405181f925f2024404a85ef028640d45574095964a27fc5fc4091807620a4339809114a22fe2048c5ef00c9022e1e980518596022c02888ed01c6224457a408ba5160146028803b10520b2c5a18c3e80a3022c04880510159024600f80d881170b2c61f808b01220b2c04a408b859630fc2f28af50116026c01d9433019620a204dc50705962bd40458b4b019232b441487730f0e027c0468019172e027404d409f8596022c02cc11303f2016204dc0e1034d024616581ac81171a5400b808b015a0b2c02e8091012b01cc61f85e501e10246056803b10661d8441487870ee60b2c5e68af5223200641ac80b5172d022e056803b10520b2c476817480bb022c4fa809101b607e402e83d7144a13544d0408b812a273404880db03f2022c01d831f1052045c5074095812a09740454095803e0174512898714821354075408b859628ec1e980a303f201741eb89e1011613544fc880b1421022e05181f913c21a7441487730c56280a02ec2cb14760f4c02e803b105619cc045807312122862045ca3312a2017203bc5db22b90176045805d00ee28cc37081d50162205439389e11b4604ec089407780ba022c51989e10162287403b811280bb0254045809b146602441a8860107a6070c089807303f201744f0867302ba0bdc7eb8909125227dc1c58a108137058404d4095812a022c51986b903be044c04f89e0812b022c0528a3301620d2c35c88d90226278403bca19012a27344fa893900ee060c43489a3144902960458a3313c20294058ca1d02a102963708b990226027e0fc904113e9026e0458939005e28ca045c0910136022c0568091013e0d541e9825d1466143499889e11432128c501409f9272022c04880ad13c227d40c18a250212097419b8a028137274c4f28b6301b5022e34a833113ea0b6433981b5139a03bc052407b815e027a034cb6f0c562b62033c3c504b6253c016404189aa4c72009c03700821a4c34a8017003e004c0958067022201a41ce83f320961e0442c84cb25aa12a411a933c80d300dc34a80170082007c009812b00ce058408186e3020a09c42e288b500d2066403d80b703024c7a03dc03b10521dcc024816d09aa125c88a932880d31a4c17481b280cf169c08340138d2a00dc00b801f00ce09c417f8127000e01a42e280131dc63a6c75c8c5318ce3a0a034c693073a07c2009c1610d2a00dc00b801f00ce001c093804105fe17147718e9b1d72511c83a874500f613bc7a98199002601a479b407b8d2a00dc00b801f00ce001c2e28de70d260c440d781f080cf0bfc096803f0262058408882b7238618cc2e28eb51dae3d1c7998193023e034c83a8745108606e40098f450a723cfc3898f4880831a5400b8693006e16b44a88769008214b42658fa107e601942f188bf2391010600f80370b5a1a4c03d809b0d7e010404582e900ce06bc0608abb2909022e01b869312a2007c03d809b0d921afc02085ad0ed2428c42880870116338405882371bd502c69c68325076e2162045c66b0ade022a020c041020d01ee361807b0a1a01068f184b7239604ac10f804102ca467c0188ce08137041405b91c912a20192033c0b102ae033a01bc69500721a4c063895103b200dc2a78549002e041405b808b0a9e15240828f7b0c06133c05c83f907f60eba01bc0c70392075c01c895109963e8408c803700ce) (q (ReplayFast.packedGroup 6 0x10e12e8027001a00dc06586af002619e435e876100ba019488681b122320d64a068fd70a1a43541f592cf0049008e006801304ba00dc1e98027013a01fc02c86af10e6008a006c0cb069e1ae40a780bb001a323437180cf01a6153c0c480810085032e083814f017603060068255125e032c06680c082231274026410f966e32d40ac410787a609740878913006e041c04e410f86d60964105410780b2019436b80248063121c028400d8176053c1a780e1001a01cc1e0892b006103860a780bb01c104060a781e281ff022402e807b1b3903f6249806481ef17c400d40f38026042402340f1813e080c00940ed893a1dea075c4db0a6501ce27d807281c313f403940df89fe01ca06dc42900e50366215807281af108403940d38a4e01ca067c52900e503362978072819714c403940c98a4a01ca063c4af00e5030e25880728177141c03940b58a0201ca058c4a900e502b62f692f681571a3c1ce40a78aea05da052c67509c9028e2f785ed00da0f4c04f4035944a27d40db89e0800f001c01a409f800e3102030c00700c102760038c448137001c49d4095800e1e3a048c00714f102360038aa88117001c5a44089800e1462043c0070b5102160038ff880ff001c56d407b800e4d7203cc007265501de0038b9480e3001c5ef406f800e2c8a036c00715b901a60038baa80cf001c5664065800e290a02ec00717a901660038bfa80af001c5d04051800e30e2026c007182d012e0038b808093001c4bf4047800e2702020c007139500fe0038a0c80331aa441c8fd72186006201dc0071c7e2e646204037800e311a019d0010e420d5409a818b07d601d40d88cdb09be05ca013c00703b500960038b548037001c54f4013800e2bea006d30300e5001e00d8027000e0f4c05181f9002600340a088290ee63f9499c401b804e001c1e980a303f2004c0b0805d006600ec414882f0ee61bdc01f812f09aa006c3158b7511be00da00dc01b004e00cc01d88290ee6004c00383d3014607e401f812f09aa20c439e882f0dee1d643e6876b041a0094023827100ba22dc56f863113e21d7ca2c860727a207441678517032e33bc1bf80fd081a01cc3848cdb18c60d7201fc033007620a401383d3002600fc56f85ef203900fe019803b10521dcc003802700360f4c05181f9004a2054144850d06aa17f435a8695198206fa019c0270066001c01288150706003497883d3014607e40b0805d0d3200fc216805300822bbc26a845715bd0106019800d25e2017434c8027000e0f4c05181f9007e10b4029802510521dcc40a8383002605843158b9109aa115c5ba403f801a4bc402e869910521dcc0138033000e009440a838307a6028c0fc801302c2015c01f80690bde01045838079172101060068af6807f0894587862b155d00ce019805d001a006c013800707a6028c34a8331028220bc3ac8289050207e41388161059a09443d58e72806700346f586950662000402e8033044a2c5a01cc2cd162d00ce013800d07a6028c34a833100260de45cd858d1e7d009e00982cb150a001c00d8025001a19cc0a08829004e00cc76386ac8067160412d8cdc804f00340a088290ee6009c3c387730036004c00382cb172e006457a402780260b2c08981f9172e18ac57a401b8026001c01286b505961a5400d8027150a00cc2f8801700ca17ec1e8819f02dd00ce01382cb152d009e0038025004e0034019814110521f7c06d8013110201cc2898275081a0d4c01c8c95026a01da01cc00d00660504414877301b6004c1e881f9267100ce1eb8007004a009c40a800d028220a43ae80db03f2006c009805d18d61a5c05589b4804f1a5400d800d028220a43b9875d01b607e4111801300ba0cc40008c6b004e293c1128a448037004c165801b150a00ec41486730d5a038c042401b80360f7c036401b8092004e012801301b609741328c851059004e006801b00260b648a685530426001c1a78025022605fc211839b074a14541cf4013801a001c00982230d2a171400d802500ba00cc109806502fe4fe41cb803880671a5400b801b84ba0092009c02504ba0c7c0614007804a004c00383d70036003412e8033007e1d3c4198140807f041c0fc8100806f06ac22b401b87a6001e16580df007620a43e68773004a006c0068695006e00fc0258041000e171416584f31d35012e0098033004a0b2c081911504ba49c45bd4041806e04aa019c2cb15ea0094009825d01b600cc01d882912f224c480e85ef078a2b7a019c00d006627440208abf0d664b2c56f4041804a0974009403387a600ca013d2930c56295a009c05d001a0504414875d00260f4408380ab03f231ac0928a5480270174006814110521dcc3ae801301b607e4635894514aa48f4540401385962bd427980e305f90036009800d00dd004e0138051004a004400686950d1e0fcc25c861b00261244285804d002d004e02883d102a6009c012800d0d1e0144165801307e612e4303805d094e20bc37b804a80730f541e2839e804f00340288695002e00941318039004a17ec013834b001a15cc181842508ea14145038fbd0d1e05aa01cc025008205fc00980510bf6009c1a58573078a00e432589e9073e107c245839b010603b2020c0510596004c1e880250e6a17ec013800d0ae6017433982650472035c08e9414804f) (ReplayFast.packedGroup 6 0x4c50c89e1002200547f28a24802b001c0058a3b002628644f080111482441469984850a2e01040644013800e00242cb89f50dba283c00f8035220a114422380e70052280c0b394551399004649c800d001f17cc7c6400d803e2892005c003000d00261978007803e004c005800d00120054003400d8046003a005c333001200b400340098022003402b8065002e040c008800d011200240178679008e2bf407883d30016014402c802501ca017c3038b330085002e00481cd0015005e008800d000f011c42e80068023003c00d806501ba015a005c009065204b2004c04d0012004c02380f310b9002602380490012017402680590cee002c00d8011006e01e46ce8359002e015c1a782e90105005e005803a8023011c026800b0036009c02b801301ba0192005c0850046015c00987e3020601741aa80110112002c3b0838d036240f40c3400987a6005c90a8009008e0064009403b80ca006c01b827900250026004805680331acc00c400980760022024c049001a003a024c013009219e407f801a8093017403d805700260044024804b021601ba025c3550022128a024c35506b6128c02c40478bda027c2f783d300b1010e01b8a51100e03f404e40238026007c0068047009a3e342f280228083104c087400f801e004a01fc0b10192053c039400f807e009c09f8679006e003c00485ff0daa1b24357801f039e013402c8559022a145c06487dd09c500fe020801b007e004c00f8017012a0194016813280830c7c01fc043002619e402085f10d523f5c01f904d004901060208043007e004c099801a8087004c021809d00360194163802480871abc01b86b1016200fc00986b90d1e15cc03582ef00ca03e454d809e807f007c016c0f30099007e250904b005a007c1e88091013a0f5c04f85c50ac600b404f86750136084c2c18d471f5900c60d480ea805b1a2c25090170d16128436583c71bba1d0a013c00f0bf2002200ac0490212012a008c51300b217bc2868511009a02ec33b805d0a260164358806500624842004c06500fe0024012800d01ee004435880990025002603f85f10012013433b80110d620ba41a7801506920d6403f800d251a009c0438f90804f1ac42f886ab030a01a200ac01505d21ae40a68026802b052c09a800f0ada21f41ef8014804f052c0a381350012013433b80110d620034007834f0d72010c1d4831f0dc600fc013824124a2145c20683df005a097c2468b9f011e155a01fc00d063e021c00886b100fe01b40338097007d01b6006800f00860c7c04380110012013403f806d00e2028a036c6770d623e441ac83df073d010e09a80110012013433b86b1001e01fc02180770d56494437b840d19de181c72480110d6200240268677063e01dc355818500fe01a60338947007d010e09a8015801a1ae409f819f006e0044004804d093a19dc03f8fcf00d2005403640098026002403f81fb00c9002603f85f1001e003435c8043033e144400486b9033e04fc0a583e1079e146a021c0110d6201fc00992fd00b9003e021800d001e04fc1a781cd0116053c05d806104ca0202045c07f013e1ac40628012801f004c04f807f0412022c01d85f5001a181400786b10f29022e35c819f0085003e286834f029e0044030826501160d2415985d701c2037c06980c3001e1112045c34f029e09942868061001a0bc401686a503aa005a01dc6c9001a17ec01d4083869204d431c814e80ff003400d4077801a0242038c011002b1ac42f880a900c900460a780768013003409f834f04ca01dc358800901660734352907f0022027443883cd013e022c5ab4009801a4f041a7807700e2062400a8009010611ea00ac34f001a04fc9e080710d4a062403b807f01d602bc1b78093002a0e7c05588be80ff003409f93c1069e01c40c386a504ca01fc07d800d027e0d041a786a502fa06f4134868f117d01fe1a7800d027e4f0403886a504ca1ae41a4866d05e2029c45f40778d720d3c05d80b900ee01fc046826500c2031c33780c3069200b41598798818f0d3c05d806104ca01cc2a78080818319ac2ef80de811b02ec04680b101bd023603b807f0d720d3c05d80b9001a0234039832b0a9e0624352834f23e23f4c06b88051095023603b807f017600341a7866f018e3f14218825f1fa6071c004818880ff02ec069807e80ef1ae41a780bb0172003409f93c100ee036c07080df09022e9203bc0bb001a04fc030834f04ca01dc040c6a502fa00b203bc6e300e3071449f4061818e036406f4043802e003600f825d04aa003404f804300c2053c03b8111006e051c09a86751f9e159433a8cf9081a0164246822880c3007c02181e30086073c021850d069e06241f5810300ea00340468061013e097401b85650102203c40987cf0e424e1c22180708103048c02c407f816201ca030c00d00c2023404f825d006e01e494d40618202010e021805900a2003404f867500c201fc05d80810dc6008403c80b1027a037a040c07f01760184060407f8086014412e803700b2104c006809f0d62016433a87c880c309740a781350086003404f80371fca0164076804c8087097403080368047097401b400d84ba0f4c01b80130d5e19e4006802300a2286c02c402384ba00dc357800d07a6009c0118059002619e4372872d008604d498988570099))) (q (ReplayFast.packedGroup 5 0x2600f80030002008c1668ae70cee00645578af50bda0024a088abe8013097400640018016000400986af0d66191400180d5172e097461f4001803e000c00580010fb23042000c0030fb200a4001800f0016007400a80010012064400c8c33002e2a5c16688451a1e48b41ac803b1d8e26ec0088d3b18f2009a014c003001e002c00e80150002002433c801903f2038c1018c33002e0b3491689bb004e3b1c5f888390896421c3ee803b0206014412e81e10d9630fc0199312804f002c00b8009021a010c76d401d801600240018019001a00741018017004b01140d28c3f04ba00ea00ec003044a0b8ca18875704960b349db8016801b013400640098012006435989ab161e007412e8012803b00643598b0f014226aa004c0190006003c3ec8b4b168a002433c8019104a0f4c592400d81c6012a000c021000204a491a8025005e00b400680bf07e60072006c01907e60094111800c803300d4000400d8b6a246c30c90f48003000c0068027008e01046f5800100322bdca178c3a8033089400c831d26f600fa00ccaaf00aa2d2a00acaf70fb230ea006c0270092003457b80150006006c61d82cd0bda35d43eb400d9bd6000c0008225001a006401480091e6500362038003268a00347074027804200da00ec027099e132c01880b0802300ac00e80108013002401c400781ea001a028c635000d013600480ee809700244a640498f4a001a023c00920ad010e0048580808313c4003403f8012452201dc009290100de3098006806b0cb4003402f8bc2001a016c6dd000d00a63468006804f1a2c00340258d12001a011c009159d00862e080068037170c00340198b66001a00bc009179900560048bd080230e7c0fb400fa79e001a006c0070b8612dc8f1804f00f9000e00689e10006002c51d85ed1f19000e00480071272003c4f08679141e005400186cd020a0d3c4e68d9d0ea64cc2001c007002229044f0800f127200542f28003147619e48474011801e24e400a80111466278400b801907a6017c50c401993c228ec2f6801903f21e5200cc009001e17b405b8011146627842c08a19090e0fd442e807500b5005e4f089cd0be2002c00b8a3a802b001c34586b1177a261c1a7814f01820184132892b02e1004e004821301c603bc16c8d2c801f003c0098938801f002400386cb0c6a28f44f081090db21b540088a33141e19e46948a3b109217b4007822f03f2286442a902901d1004e00380bb0d9618d46948a3d090628ea008c00b1476004c50c80150d6202d45de89e1007e004200ac007002a004c50c800b147617cc36e89e100221434010801781c61e5200ac00b1476) (q (ReplayFast.packedGroup 3 0x3441259119221a02b415281950a7a11840d080048023002c006800b0006001c0008009007a30ea007c01f1825003600b8001285e000a004c00b001a002400b400d8032002c0008003001a00240128b4a801b006400180090002002c54b82c716950026000805500050006001800100362bd42bf80010012008400980e3014a2bda004c0010042008c57b8b270ff6206c056860915f2097418d8abe800f0084000c00100122be41be801f0002000c01182cd00122be42f28019155e2b9c33b804515ee504455f91e1000e1b248a881f925f6055452a4009800200248ec804f22ba000c01182cd00322abc12e8fef157d) (ReplayFast.packedGroup 1 0x3800900020014005800f0bda000c10186468017002c61d4005801630ec008800300160004101800f001a014c16685ed00c602f43ab879b1036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35901 : (runProg 6 (evenMask 217) (s35901,get4 s35901 0) p35901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 51] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h75 h76 h84 h85 h90 h98 h100 h107 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u107 (R u100 (R u76 Z2277 76) 100) 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s35901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3782,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z878,(R Z5113 u84 84),Z878,Z878⟩,⟨(R u100 Z1854 100),Z5763,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u126 Z2816 126),(R Z6753 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z287,(R Z4182 u84 84),Z287,Z287⟩,⟨(R u85 Z1103 85),(R (R Z5276 u63 63) u127 127),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u71 Z2023 71),Z6020,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z7016,Z3018,Z3018⟩⟩,⟨⟨(R Z436 u75 75),Z4627,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1352,Z5421,Z1352,Z1352⟩,⟨(R u126 Z2377 126),(R Z6280 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,(R (R Z7529 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨Z696,(R (R Z4978 u63 63) u127 127),Z696,Z696⟩,⟨(R Z1605 u127 127),Z5549,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2581 u34 34) u52 52),Z6510,(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,(R Z5153 u84 84),Z921,Z921⟩,⟨Z1902,Z5824,Z1902,Z1902⟩,⟨(R Z2874 u120 120),Z6832,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4255 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R Z5313 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6063 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3104,(R Z7196 u75 75),Z3104,Z3104⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4731 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1390 u75 75),Z5460,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6340,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3422,(R (R Z7595 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),Z5029,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,(R (R Z5586 u63 63) u127 127),Z1649,Z1649⟩,⟨Z2645,(R Z6551 u28 28),Z2645,Z2645⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R (R (R Z5189 u63 63) u84 84) u127 127),Z969,Z969⟩,⟨(R Z1948 u46 46),(R (R Z5862 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2940 57),Z6885,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4326,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1187,(R Z5341 u90 90),Z1187,Z1187⟩,⟨(R u98 Z2180 98),Z6136,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 Z3197 126),(R Z7359 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨(R u85 Z1484 85),Z5490,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6384,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3469,(R (R Z7752 u28 28) u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5056 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1703 65),Z5632,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u100 Z2700 100),Z6636,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3689⟩⟩,⟨⟨⟨Z141,(R Z4122 u84 84),Z141,Z141⟩,⟨(R u85 Z1062 85),Z5224,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u7 Z1987 7),Z5974,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z6923,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4419 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R Z5375 u90 90),Z1235,Z1235⟩,⟨Z2313,(R Z6212 u75 75),Z2313,Z2313⟩,⟨(R u126 Z3306 126),(R Z7481 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,Z4956,Z652,Z652⟩,⟨Z1558,Z5516,Z1558,Z1558⟩,⟨Z2507,Z6426,Z2507,Z2507⟩,⟨Z3531,(R Z7846 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1758 98),(R (R Z5716 u63 63) u127 127),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2766,(R Z6682 u52 52),Z2766,Z2766⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z5121 u84 84),Z882,Z882⟩,⟨(R u100 Z1863 100),Z5770,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u56 Z2826 56),Z6782,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z291,(R Z4191 u90 90),Z291,Z291⟩,⟨(R u85 Z1108 85),Z5292,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z2052 u36 36),Z6028,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3046 121),Z7067,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,(R (R Z4670 u63 63) u127 127),Z459,Z459⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨(R u126 Z2386 126),(R Z6288 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,Z7579,Z3372,Z3372⟩⟩,⟨⟨Z702,Z4985,Z702,Z702⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5564,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2589 98),(R Z6518 u108 108),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R Z5167 u84 84),Z938,Z938⟩,⟨Z1911,(R (R Z5831 u63 63) u127 127),Z1911,Z1911⟩,⟨(R u56 Z2881 56),(R Z6837 u52 52),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4271 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5321 u90 90),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6080,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3120 u108 108),(R (R Z7217 u28 28) u75 75),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4910 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1426 76),Z5466,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2431,Z6352,Z2431,Z2431⟩,⟨Z3428,(R Z7625 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),Z5034,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1654,Z5604,Z1654,Z1654⟩,⟨Z2652,(R Z6568 u28 28),Z2652,Z2652⟩,Z3644⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z3903 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z982,(R Z5197 u90 90),Z982,Z982⟩,⟨Z1952,(R Z5886 u75 75),Z1952,Z1952⟩,⟨(R u57 Z2944 57),Z6890,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1197 56),(R Z5346 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6160,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3201 126),Z7400,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z629,(R Z4938 u90 90),Z629,Z629⟩,⟨Z1496,Z5495,Z1496,Z1496⟩,⟨Z2484,Z6398,Z2484,Z2484⟩,⟨Z3475,(R (R Z7766 u28 28) u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z791 76),(R Z5069 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 (R u98 Z1741 98) 100),Z5639,(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,⟨Z2722,(R Z6648 u52 52),Z2722,Z2722⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4131 u84 84),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5241,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u7 Z1995 7),Z5986,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),(R Z6944 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4466 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),(R Z5390 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2320 u46 46),(R (R Z6226 u52 52) u75 75),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z663,Z4961,Z663,Z663⟩,⟨(R Z1579 u63 63),Z5532,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2521 57),Z6440,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3546⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5094 u84 84),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R Z1788 u36 36),Z5734,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 Z2780 62),(R Z6702 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5138 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1877,(R (R Z5778 u63 63) u127 127),Z1877,Z1877⟩,⟨(R u56 Z2832 56),Z6800,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z295 u69 69),Z4214,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1114,Z5298,Z1114,Z1114⟩,⟨(R u100 Z2067 100),Z6032,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3059 121),(R Z7097 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4689 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1368,Z5432,Z1368,Z1368⟩,⟨(R u126 Z2393 126),Z6308,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,(R Z7586 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),Z5002,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1635,(R (R Z5571 u63 63) u127 127),Z1635,Z1635⟩,⟨Z2608,(R Z6527 u52 52),Z2608,Z2608⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z5172 u84 84),Z943,Z943⟩,⟨(R Z1920 u69 69),Z5839,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z6846 u28 28) u52 52),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4291 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5327 u90 90),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u121 Z2128 121),Z6092,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7247 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u108 108),(R Z4915 u84 84),(R (R u76 (R Z597 u75 75) 76) u108 108),(R (R u76 (R Z597 u75 75) 76) u108 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5472 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2440 107),(R Z6363 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3445,(R (R Z7693 u28 28) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z758,Z5040,Z758,Z758⟩,⟨Z1658,Z5611,Z1658,Z1658⟩,⟨Z2660,Z6584,Z2660,Z2660⟩,Z3651⟩⟩,⟨⟨⟨Z88,Z4062,Z88,Z88⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5204 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u98 Z1962 98),Z5930,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z2948 57),Z6895,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4367 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1203,(R Z5363 u90 90),Z1203,Z1203⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6176 u75 75),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨(R u126 Z3205 126),(R Z7421 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z638,(R Z4944 u90 90),Z638,Z638⟩,⟨(R u126 Z1541 126),Z5504,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2495,Z6408,Z2495,Z2495⟩,⟨Z3503,(R Z7791 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z798,(R (R Z5074 u84 84) u90 90),Z798,Z798⟩,⟨(R u100 (R u98 Z1749 98) 100),(R (R Z5646 u63 63) u127 127),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨(R Z2743 u21 21),Z6656,(R Z2743 u21 21),(R Z2743 u21 21)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4146 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z5258,Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z5996,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2964 121),(R Z6969 u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4551 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5403 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,Z6240,Z2332,Z2332⟩,⟨Z3326,Z7515,Z3326,Z3326⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4966,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1584,Z5538,Z1584,Z1584⟩,⟨(R u121 Z2542 121),Z6448,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3563⟩,⟨⟨(R u65 Z851 65),(R Z5098 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R (R Z5742 u63 63) u127 127),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6713,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1894,Z5818,Z1894,Z1894⟩,⟨Z2863,(R Z6808 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z305 7),Z4231,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1128,(R (R Z5306 u63 63) u127 127),Z1128,Z1128⟩,⟨(R Z2080 u120 120),Z6048,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7141 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4707 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1378,Z5454,Z1378,Z1378⟩,⟨Z2403,Z6322,Z2403,Z2403⟩,⟨Z3385,(R Z7591 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),Z5015,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,Z5577,Z1640,Z1640⟩,⟨Z2632,(R Z6535 u28 28),Z2632,Z2632⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R Z5181 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,(R (R Z5852 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2935 57),(R (R Z6879 u52 52) u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5333 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u46 46),Z6108,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R (R Z7288 u52 52) u75 75) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z606,(R (R (R Z4920 u63 63) u84 84) u127 127),Z606,Z606⟩,⟨(R Z1470 u30 30),Z5486,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2461,Z6376,Z2461,Z2461⟩,⟨Z3452,(R Z7732 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R Z780 u12 12),Z5045,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5625,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2664,(R Z6596 u52 52),Z2664,Z2664⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4102,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1054 85),Z5211,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1977,Z5960,Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R Z6899 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4382,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5368 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u43 43),(R Z6192 u75 75),(R (R (R Z2267 u12 12) u36 36) u43 43),(R (R (R Z2267 u12 12) u36 36) u43 43)⟩,⟨(R u126 Z3209 126),Z7456,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z647 u69 69),(R Z4950 u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1553,Z5511,Z1553,Z1553⟩,⟨(R Z2503 u108 108),(R Z6412 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3512,(R Z7825 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5080 u84 84) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 (R u98 Z1753 98) 100),Z5710,(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨Z2757,(R Z6668 u52 52),Z2757,Z2757⟩,Z3729⟩⟩,⟨⟨⟨Z268,(R Z4158 u84 84),Z268,Z268⟩,⟨(R (R Z1098 u21 21) u30 30),Z5266,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R u71 Z2018 71),Z6008,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4582,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5414 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2342,Z6260,Z2342,Z2342⟩,⟨Z3339,(R Z7520 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z683,Z4972,Z683,Z683⟩,⟨(R Z1601 u127 127),Z5544,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2550 121),Z6498,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3569⟩,⟨⟨Z864,(R Z5105 u84 84),Z864,Z864⟩,⟨(R u100 (R u98 Z1847 98) 100),(R (R Z5749 u63 63) u127 127),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨(R u126 Z2803 126),(R Z6729 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z879,(R (R (R Z5114 u63 63) u84 84) u127 127),Z879,Z879⟩,⟨(R u100 (R u98 Z1856 98) 100),Z5764,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨(R u126 Z2818 126),(R (R Z6762 u52 52) u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z288,(R (R (R Z4186 u63 63) u84 84) u127 127),Z288,Z288⟩,⟨(R u85 Z1105 85),Z5286,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z2024,(R Z6022 u52 52),Z2024,Z2024⟩,⟨(R u57 Z3020 57),(R (R Z7032 u52 52) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R (R Z4646 u63 63) u127 127),Z440,Z440⟩,⟨Z1353,Z5423,Z1353,Z1353⟩,⟨(R u126 Z2380 126),Z6284,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,(R Z7563 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z699,Z4981,Z699,Z699⟩,⟨Z1606,(R (R Z5550 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2582 u52 52),Z6512,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R Z5155 u84 84),Z922,Z922⟩,⟨Z1903,Z5826,Z1903,Z1903⟩,⟨(R (R Z2875 u120 120) u127 127),Z6833,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4259 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),(R Z5316 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z6064 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3115,(R Z7204 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4905 u84 84) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1391 u75 75),Z5462,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6342 u52 52),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3424,(R Z7596 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),Z5030,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1650,Z5598,Z1650,Z1650⟩,⟨Z2646,(R Z6552 u28 28),Z2646,Z2646⟩,Z3619⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3878,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z971,(R (R (R Z5192 u63 63) u84 84) u127 127),Z971,Z971⟩,⟨(R (R Z1949 u34 34) u46 46),(R (R Z5865 u63 63) u127 127),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u57 Z2941 57),Z6886,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4327,Z334,Z334⟩,⟨(R u56 Z1191 56),(R Z5342 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2185 u108 108),Z6148,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3198 126),(R Z7366 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z625,Z4933,Z625,Z625⟩,⟨Z1485,Z5492,Z1485,Z1485⟩,⟨(R (R Z2478 u46 46) u64 64),Z6392,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3470,(R (R Z7759 u28 28) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z785 76),(R Z5058 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1704 65),Z5634,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u100 Z2706 100),Z6642,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3690⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4123 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u85 Z1064 85),Z5229,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u7 Z1990 7),Z5976,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z6926,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4427,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R Z5376 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2316 u46 46),(R Z6216 u75 75),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7484 u52 52) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z653,Z4958,Z653,Z653⟩,⟨Z1564,Z5517,Z1564,Z1564⟩,⟨(R u57 Z2509 57),Z6428,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3533,(R Z7848 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z825 1),(R Z5088 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1763 98),Z5727,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2772,Z6686,Z2772,Z2772⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R Z5123 u84 84),Z887,Z887⟩,⟨(R (R u100 Z1869 100) u108 108),Z5772,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u56 Z2828 56),(R Z6791 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z292,Z4195,Z292,Z292⟩,⟨(R u85 Z1110 85),Z5294,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u100 Z2057 100),Z6029,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7082,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z460,(R (R Z4671 u63 63) u127 127),Z460,Z460⟩,⟨(R Z1363 u28 28),Z5427,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2388 126),Z6292,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z7581,Z3373,Z3373⟩⟩,⟨⟨Z703,Z4987,Z703,Z703⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5565 u63 63) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u98 Z2596 98),(R Z6519 u108 108),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z5168 u84 84),Z940,Z940⟩,⟨Z1914,Z5833,Z1914,Z1914⟩,⟨(R u56 Z2882 56),Z6838,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4274 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5322 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6082,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3121 u108 108),(R (R Z7238 u28 28) u75 75),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u108 108),(R Z4911 u84 84),(R (R u76 (R Z594 u75 75) 76) u108 108),(R (R u76 (R Z594 u75 75) 76) u108 108)⟩,⟨Z1427,Z5467,Z1427,Z1427⟩,⟨(R u107 Z2432 107),Z6358,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3430,(R (R Z7628 u52 52) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5035 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1655,Z5606,Z1655,Z1655⟩,⟨Z2656,Z6574,Z2656,Z2656⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4050 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5198 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1954,Z5890,Z1954,Z1954⟩,⟨(R u57 Z2945 57),(R Z6891 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4355,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1199,(R Z5348 u90 90),Z1199,Z1199⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z6162 u52 52),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨(R u126 Z3202 126),(R Z7409 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z631,(R Z4939 u90 90),Z631,Z631⟩,⟨(R u126 Z1530 126),(R (R Z5498 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2488,Z6400,Z2488,Z2488⟩,⟨Z3495,(R (R Z7768 u28 28) u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z795 76),(R Z5071 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u98 Z1743 98),Z5641,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2731,Z6650,Z2731,Z2731⟩,Z3707⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4135 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5243,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u7 Z1996 7),Z5988,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R Z6957 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4467 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2323,(R (R Z6228 u52 52) u75 75),Z2323,Z2323⟩,⟨Z3322,(R Z7497 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4962,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1580,Z5535,Z1580,Z1580⟩,⟨(R u121 Z2535 121),(R Z6442 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩,⟨⟨(R u65 Z845 65),(R Z5095 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R Z5737 u63 63) u127 127),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u62 Z2781 62),Z6708,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3808,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5141 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5782 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2837,(R Z6802 u108 108),Z2837,Z2837⟩⟩,⟨⟨(R Z296 u69 69),Z4215,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1115,Z5299,Z1115,Z1115⟩,⟨(R u100 Z2069 100),(R Z6036 u75 75),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7105 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4690 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1369,Z5436,Z1369,Z1369⟩,⟨(R u126 Z2394 126),(R Z6312 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3380,Z7587,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),Z5008,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,Z5573,Z1637,Z1637⟩,⟨Z2613,(R Z6528 u52 52),Z2613,Z2613⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,(R (R (R Z5177 u63 63) u84 84) u127 127),Z954,Z954⟩,⟨(R Z1921 u69 69),(R (R Z5842 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6854 u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4294 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5329 u90 90),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2136,(R Z6094 u52 52),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7254 u28 28) u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4916 u84 84),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1447,Z5481,Z1447,Z1447⟩,⟨(R Z2451 u127 127),(R Z6364 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3446,(R (R Z7695 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨Z774,(R (R Z5041 u63 63) u127 127),Z774,Z774⟩,⟨Z1659,Z5613,Z1659,Z1659⟩,⟨Z2661,(R Z6588 u108 108),Z2661,Z2661⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1050 85),(R Z5206 u90 90),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u98 Z1963 98),Z5942,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2949 121),Z6896,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4370,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R Z5365 u90 90),Z1210,Z1210⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6180 u75 75),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 Z3206 126),(R Z7434 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z641,(R Z4945 u90 90),Z641,Z641⟩,⟨(R u126 Z1542 126),(R (R Z5505 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2500,(R Z6409 u28 28),Z2500,Z2500⟩,⟨Z3505,(R (R Z7792 u52 52) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z799,(R (R Z5075 u84 84) u90 90),Z799,Z799⟩,⟨(R u100 (R u98 Z1750 98) 100),(R (R Z5649 u63 63) u127 127),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨(R Z2744 u21 21),(R Z6660 u108 108),(R Z2744 u21 21),(R Z2744 u21 21)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4147 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5261,Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z6002,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6982 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4567,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u90 90),(R Z5406 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2334,Z6244,Z2334,Z2334⟩,⟨Z3328,Z7516,Z3328,Z3328⟩⟩,⟨⟨Z679,Z4968,Z679,Z679⟩,⟨Z1590,Z5540,Z1590,Z1590⟩,⟨(R u121 Z2544 121),(R Z6494 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3564⟩,⟨⟨(R u65 Z853 65),(R Z5100 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z5743,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R u62 Z2789 62),Z6720,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5149 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,Z5819,Z1897,Z1897⟩,⟨Z2864,(R Z6814 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z306 7),Z4239,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,Z5308,Z1129,Z1129⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7168 u52 52) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4718 u63 63) u127 127),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1385,Z5456,Z1385,Z1385⟩,⟨Z2405,Z6324,Z2405,Z2405⟩,⟨Z3386,(R Z7592 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),Z5016,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1641,(R (R Z5580 u63 63) u127 127),Z1641,Z1641⟩,⟨(R Z2635 u52 52),(R Z6536 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,(R (R Z5856 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2936 57),(R Z6880 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5334 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u34 34) u46 46),Z6112,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u62 Z3181 62),(R (R Z7292 u52 52) u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z609,Z4922,Z609,Z609⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R Z5487 u63 63) u127 127),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2463,Z6380,Z2463,Z2463⟩,⟨Z3454,(R Z7735 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5046 u63 63) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5626,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2665,Z6600,Z2665,Z2665⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4107,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1056 85),Z5216,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u7 Z1981 7),(R Z5964 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z6900,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4383,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5369 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2295,(R (R Z6196 u28 28) u75 75),Z2295,Z2295⟩,⟨(R u126 Z3210 126),(R Z7457 u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z649 u69 69),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1554,Z5513,Z1554,Z1554⟩,⟨Z2504,Z6416,Z2504,Z2504⟩,⟨Z3515,(R Z7832 u52 52),Z3515,Z3515⟩⟩,⟨⟨Z804,(R (R Z5081 u84 84) u90 90),Z804,Z804⟩,⟨(R u100 (R u98 Z1754 98) 100),Z5712,(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,⟨(R u85 Z2758 85),Z6670,(R u85 Z2758 85),(R u85 Z2758 85)⟩,Z3732⟩⟩,⟨⟨⟨Z269,(R Z4166 u84 84),Z269,Z269⟩,⟨(R (R Z1100 u21 21) u30 30),(R (R Z5267 u63 63) u127 127),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R u71 Z2019 71),Z6010,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4585 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2344,Z6268,Z2344,Z2344⟩,⟨Z3341,(R Z7522 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z687,Z4973,Z687,Z687⟩,⟨(R Z1602 u127 127),Z5545,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2551 121),Z6500,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3570⟩,⟨⟨Z875,(R Z5107 u84 84),Z875,Z875⟩,⟨(R u100 (R u98 Z1848 98) 100),(R (R Z5752 u63 63) u127 127),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R u126 Z2806 126),Z6732,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,(R Z5117 u84 84),Z880,Z880⟩,⟨(R u100 (R u98 Z1857 98) 100),(R (R Z5767 u63 63) u127 127),(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R Z2821 u120 120),Z6779,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z289,(R (R (R Z4187 u63 63) u84 84) u127 127),Z289,Z289⟩,⟨(R u85 Z1106 85),Z5288,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z2030,(R Z6024 u52 52),Z2030,Z2030⟩,⟨(R u57 Z3022 57),(R Z7036 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z457,(R (R Z4647 u63 63) u127 127),Z457,Z457⟩,⟨Z1358,Z5424,Z1358,Z1358⟩,⟨(R u126 Z2382 126),(R Z6286 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,(R Z7566 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z700,Z4983,Z700,Z700⟩,⟨Z1614,Z5559,Z1614,Z1614⟩,⟨(R (R Z2584 u34 34) u52 52),Z6514,(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R (R Z5156 u63 63) u84 84) u127 127),Z926,Z926⟩,⟨Z1905,(R (R Z5827 u63 63) u127 127),Z1905,Z1905⟩,⟨(R (R Z2876 u120 120) u127 127),Z6834,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4263 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5317 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6068,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3118 u108 108),(R (R Z7213 u52 52) u75 75),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4906 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1392 u75 75),(R (R Z5463 u63 63) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u107 Z2428 107),Z6348,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3425,(R Z7603 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),Z5031,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,Z5602,Z1652,Z1652⟩,⟨Z2649,(R Z6560 u28 28),Z2649,Z2649⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z5193 u90 90),Z973,Z973⟩,⟨(R (R Z1950 u34 34) u46 46),(R (R Z5868 u63 63) u127 127),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u57 Z2942 57),Z6887,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4330,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,(R Z5344 u90 90),Z1193,Z1193⟩,⟨(R u107 Z2226 107),Z6152,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3199 126),(R Z7390 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z626,(R (R Z4936 u63 63) u127 127),Z626,Z626⟩,⟨(R u85 Z1487 85),(R (R Z5493 u63 63) u127 127),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6394 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3471,(R (R Z7761 u28 28) u52 52),Z3471,Z3471⟩⟩,⟨⟨Z787,(R Z5060 u84 84),Z787,Z787⟩,⟨(R u100 (R u98 Z1739 98) 100),Z5636,(R u100 (R u98 Z1739 98) 100),(R u100 (R u98 Z1739 98) 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6644,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4126 u84 84) u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u85 Z1067 85),Z5231,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u7 Z1992 7),Z5978,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),Z6927,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4430,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),(R Z5380 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2318 u46 46),(R (R Z6220 u75 75) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3318,(R Z7486 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z654,Z4959,Z654,Z654⟩,⟨Z1574,Z5519,Z1574,Z1574⟩,⟨(R u57 Z2512 57),Z6430,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R (R Z7849 u52 52) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z827 1),(R Z5089 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z5728,Z1765,Z1765⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6688,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z5125 u84 84),Z897,Z897⟩,⟨Z1871,(R (R Z5773 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u56 Z2829 56),Z6795,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z293,Z4199,Z293,Z293⟩,⟨(R u85 Z1112 85),Z5296,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z2058,Z6030,Z2058,Z2058⟩,⟨(R u121 Z3048 121),Z7084,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4674,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1364 u28 28),Z5429,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2390 126),Z6296,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,Z7582,Z3375,Z3375⟩⟩,⟨⟨Z704,Z4989,Z704,Z704⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5566,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2602 98),Z6524,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3595⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z941,(R Z5170 u84 84),Z941,Z941⟩,⟨Z1918,(R (R Z5834 u63 63) u127 127),Z1918,Z1918⟩,⟨(R u56 Z2888 56),(R Z6839 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4275 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5323 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6083,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3124,(R Z7241 u75 75),Z3124,Z3124⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u108 108),(R Z4913 u84 84),(R (R u76 (R Z595 u75 75) 76) u108 108),(R (R u76 (R Z595 u75 75) 76) u108 108)⟩,⟨(R u76 Z1430 76),Z5468,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2434 107),Z6359,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3441,(R Z7632 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),Z5037,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1656,(R (R Z5607 u63 63) u127 127),Z1656,Z1656⟩,⟨Z2657,Z6576,Z2657,Z2657⟩,Z3647⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4055,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5202 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u98 Z1955 98),Z5902,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u57 Z2946 57),Z6892,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4362,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1200 56),(R Z5350 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6164 u52 52),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨(R u126 Z3203 126),Z7412,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z632,(R Z4941 u90 90),Z632,Z632⟩,⟨(R u126 Z1535 126),Z5499,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2489,Z6406,Z2489,Z2489⟩,⟨Z3498,(R Z7787 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u98 Z1744 98),(R (R Z5642 u63 63) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2740,Z6652,Z2740,Z2740⟩,Z3708⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4138 u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5245,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u7 Z1997 7),(R Z5991 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6961 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z386,Z4530,Z386,Z386⟩,⟨(R u121 Z1277 121),(R Z5398 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2325,(R Z6232 u75 75),Z2325,Z2325⟩,⟨Z3323,(R Z7499 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4964,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1581,Z5536,Z1581,Z1581⟩,⟨(R u121 Z2538 121),(R Z6444 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3548⟩,⟨⟨(R u65 Z847 65),(R Z5096 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u43 43),Z5739,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6710 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R Z5144 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,(R (R Z5785 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2838,(R Z6804 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R Z298 u69 69),Z4223,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1118,Z5301,Z1118,Z1118⟩,⟨Z2071,Z6040,Z2071,Z2071⟩,⟨Z3071,(R Z7118 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4691 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1372,Z5437,Z1372,Z1372⟩,⟨Z2396,Z6315,Z2396,Z2396⟩,⟨Z3382,(R Z7588 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),Z5010,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,Z5575,Z1638,Z1638⟩,⟨Z2626,Z6530,Z2626,Z2626⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R Z5178 u84 84),Z958,Z958⟩,⟨(R Z1922 u69 69),(R (R Z5846 u63 63) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6867 u52 52),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4306 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5330 u90 90),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2140,Z6100,Z2140,Z2140⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z7255 u28 28) u52 52) u75 75),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z599,(R Z4917 u84 84),Z599,Z599⟩,⟨Z1459,Z5483,Z1459,Z1459⟩,⟨Z2454,Z6368,Z2454,Z2454⟩,⟨Z3449,(R Z7703 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z778,Z5042,Z778,Z778⟩,⟨(R u1 Z1672 1),Z5615,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,Z6592,Z2662,Z2662⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4069,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1051 85),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u98 Z1968 98),(R Z5947 u52 52),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z2950 121),(R Z6897 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4371,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,(R Z5366 u90 90),Z1222,Z1222⟩,⟨Z2254,(R Z6184 u75 75),Z2254,Z2254⟩,⟨(R u126 Z3207 126),(R Z7442 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z644,(R Z4947 u90 90),Z644,Z644⟩,⟨(R u126 Z1546 126),(R (R Z5508 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2501 u108 108),(R Z6410 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3506,(R Z7821 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z800,(R (R Z5077 u84 84) u90 90),Z800,Z800⟩,⟨(R u100 (R u98 Z1751 98) 100),(R (R Z5652 u63 63) u127 127),(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨Z2746,Z6664,Z2746,Z2746⟩,Z3725⟩⟩,⟨⟨⟨Z247,(R Z4150 u84 84),Z247,Z247⟩,⟨Z1089,Z5262,Z1089,Z1089⟩,⟨(R u71 Z2013 71),Z6004,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6986,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4570,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1296,Z1296⟩,⟨Z2336,Z6252,Z2336,Z2336⟩,⟨Z3333,Z7517,Z3333,Z3333⟩⟩,⟨⟨Z680,Z4969,Z680,Z680⟩,⟨Z1591,(R (R Z5541 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u121 Z2547 121),(R Z6495 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3566⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u107 Z1805 107),(R (R Z5746 u63 63) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 Z2790 62),Z6722,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5150 u84 84),Z917,Z917⟩,⟨Z1899,Z5821,Z1899,Z1899⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6816 u52 52),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4251 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6058,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7172 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z4719 u63 63) u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1388 u75 75),Z5457,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2423 u43 43),Z6328,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3388,(R (R Z7593 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),Z5019,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1642,Z5582,Z1642,Z1642⟩,⟨Z2640,(R Z6544 u28 28),Z2640,Z2640⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1934,Z5858,Z1934,Z1934⟩,⟨(R u57 Z2938 57),(R Z6883 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4315,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5338 u90 90),Z1182,Z1182⟩,⟨(R (R Z2162 u34 34) u46 46),Z6120,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7322 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z615,Z4926,Z615,Z615⟩,⟨(R u85 Z1475 85),Z5488,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2472,Z6382,Z2472,Z2472⟩,⟨Z3456,(R Z7736 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z782,(R (R Z5050 u63 63) u127 127),Z782,Z782⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5630,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2694,Z6632,Z2694,Z2694⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1058 85),Z5218,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u7 Z1984 7),Z5968,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2954 121),(R Z6908 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4399,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5371 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2308,(R Z6200 u75 75),Z2308,Z2308⟩,⟨(R u126 Z3302 126),Z7458,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z650 u69 69),Z4952,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1555,Z5514,Z1555,Z1555⟩,⟨(R Z2505 u108 108),Z6422,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3528,(R Z7842 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z808,(R (R Z5082 u84 84) u90 90),Z808,Z808⟩,⟨(R u98 Z1755 98),Z5713,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u85 Z2761 85),Z6672,(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3733⟩⟩,⟨⟨⟨Z270,(R Z4170 u84 84),Z270,Z270⟩,⟨(R (R Z1101 u21 21) u30 30),Z5271,(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u71 Z2021 71),Z6011,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7003,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4586 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5418,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨Z3351,(R Z7526 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z689,Z4975,Z689,Z689⟩,⟨(R Z1603 u127 127),Z5546,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2556,Z6506,Z2556,Z2556⟩,Z3572⟩,⟨⟨Z876,(R Z5110 u84 84),Z876,Z876⟩,⟨(R u100 Z1850 100),Z5761,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u126 Z2807 126),Z6735,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z881,(R Z5119 u84 84),Z881,Z881⟩,⟨(R u100 (R u98 Z1860 98) 100),Z5769,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2825,Z6780,Z2825,Z2825⟩⟩,⟨⟨Z290,(R Z4190 u90 90),Z290,Z290⟩,⟨(R u85 Z1107 85),(R (R Z5291 u63 63) u127 127),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u56 Z2044 56),Z6026,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3033 57),Z7063,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z458,Z4659,Z458,Z458⟩,⟨Z1359,Z5425,Z1359,Z1359⟩,⟨(R u126 Z2384 126),(R Z6287 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3359,(R Z7578 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z701,Z4984,Z701,Z701⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5562,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u34 34) u52 52),Z6516,(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R Z5165 u84 84),Z928,Z928⟩,⟨Z1908,Z5830,Z1908,Z1908⟩,⟨(R Z2877 u127 127),(R Z6835 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4270 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5320 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6076,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3119,(R Z7216 u75 75),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z586 76),(R Z4908 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1393 u75 75),Z5465,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2429,Z6350,Z2429,Z2429⟩,⟨Z3427,(R Z7621 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),Z5032,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1653,Z5603,Z1653,Z1653⟩,⟨Z2651,(R (R Z6562 u28 28) u52 52),Z2651,Z2651⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,(R Z5195 u90 90),Z976,Z976⟩,⟨(R u98 Z1951 98),(R (R Z5871 u63 63) u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2943 57),Z6888,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4346,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1195 56),(R Z5345 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2232 107),(R Z6156 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3200 126),Z7398,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z628,(R Z4937 u90 90),Z628,Z628⟩,⟨(R u85 Z1490 85),Z5494,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2482,(R Z6395 u52 52),Z2482,Z2482⟩,⟨Z3472,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z788,(R Z5067 u84 84),Z788,Z788⟩,⟨(R u100 (R u98 Z1740 98) 100),(R (R Z5637 u63 63) u127 127),(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,⟨Z2719,(R Z6646 u52 52),Z2719,Z2719⟩,Z3692⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4127 u84 84) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5234 u63 63) u127 127),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u7 Z1993 7),Z5980,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),Z6940,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4441,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2319 u46 46),(R Z6224 u75 75),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3319,(R Z7488 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z657,Z4960,Z657,Z657⟩,⟨(R Z1578 u63 63),(R (R Z5520 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2518 57),Z6432,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,(R (R Z7851 u52 52) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z840 65),(R Z5092 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5731 u63 63) u127 127),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u62 Z2777 62),(R (R Z6696 u52 52) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R (R (R Z5126 u63 63) u84 84) u127 127),Z909,Z909⟩,⟨Z1876,Z5775,Z1876,Z1876⟩,⟨(R u56 Z2831 56),(R Z6796 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R Z294 u69 69),Z4211,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1113,(R (R Z5297 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u100 Z2061 100),Z6031,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7096,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4679,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1365 u28 28),(R (R Z5430 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2391 126),Z6300,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3376,(R Z7584 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z705,(R (R Z4990 u63 63) u127 127),Z705,Z705⟩,⟨Z1634,Z5570,Z1634,Z1634⟩,⟨(R u98 Z2605 98),(R Z6526 u52 52),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨Z942,(R (R (R Z5171 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨(R Z1919 u69 69),(R (R Z5837 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u56 Z2894 56),(R (R Z6844 u28 28) u108 108),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4290 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z6084,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7246 u52 52) u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u108 108),(R Z4914 u84 84),(R (R u76 (R Z596 u75 75) 76) u108 108),(R (R u76 (R Z596 u75 75) 76) u108 108)⟩,⟨(R u76 Z1439 76),Z5469,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 Z2438 107),Z6360,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3443,(R Z7688 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),Z5038,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1657,Z5610,Z1657,Z1657⟩,⟨Z2658,Z6580,Z2658,Z2658⟩,Z3649⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4058 u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5203 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u98 Z1957 98),Z5910,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2947 57),Z6894,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4366 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1201 56),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6172 u75 75),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨(R u126 Z3204 126),(R Z7413 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z635,(R Z4942 u90 90),Z635,Z635⟩,⟨(R u126 Z1536 126),(R (R Z5502 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2490,Z6407,Z2490,Z2490⟩,⟨Z3501,Z7788,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5073 u84 84) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u98 Z1746 98),Z5645,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2741 u21 21),Z6654,(R Z2741 u21 21),(R Z2741 u21 21)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4139 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5246 u63 63) u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u71 Z2007 71),(R Z5992 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R Z6967 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,Z4539,Z387,Z387⟩,⟨(R u121 Z1279 121),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2330,Z6236,Z2330,Z2330⟩,⟨Z3324,(R Z7512 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4965 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1582,Z5537,Z1582,Z1582⟩,⟨(R u121 Z2541 121),Z6446,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3550⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5097 u84 84),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z5741,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6712 u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5146 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5788 u63 63) u127 127),Z1893,Z1893⟩,⟨(R Z2851 u63 63),Z6807,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4230,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,(R (R Z5302 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u100 Z2074 100),Z6044,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7126 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4706 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1376,(R (R Z5442 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2401,Z6316,Z2401,Z2401⟩,⟨Z3384,(R Z7590 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5011 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1639,(R (R Z5576 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2631,Z6532,Z2631,Z2631⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,(R Z5179 u84 84),Z961,Z961⟩,⟨(R Z1923 u69 69),(R (R Z5849 u63 63) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6872 u52 52),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5332 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u34 34) u46 46),(R Z6104 u75 75),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7276 u52 52) u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z603,(R Z4919 u84 84),Z603,Z603⟩,⟨(R (R Z1469 u21 21) u30 30),Z5484,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2459,Z6374,Z2459,Z2459⟩,⟨Z3451,(R (R Z7728 u52 52) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z779 u12 12),Z5043,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5616 u63 63) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2663,(R Z6594 u52 52),Z2663,Z2663⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4082,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1053 85),Z5208,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1974,Z5956,Z1974,Z1974⟩,⟨(R u121 Z2951 121),Z6898,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4379,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R Z5367 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u43 43),(R Z6190 u75 75),(R (R (R Z2264 u12 12) u36 36) u43 43),(R (R (R Z2264 u12 12) u36 36) u43 43)⟩,⟨(R u126 Z3208 126),(R (R Z7451 u28 28) u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4948 u90 90),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1547 u90 90),Z5510,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2502 u108 108),(R Z6411 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3509,Z7822,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5078 u84 84) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 (R u98 Z1752 98) 100),Z5709,(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,⟨(R u85 Z2755 85),(R Z6666 u52 52),(R u85 Z2755 85),(R u85 Z2755 85)⟩,Z3727⟩⟩,⟨⟨⟨Z267,(R Z4151 u84 84),Z267,Z267⟩,⟨(R (R Z1097 u21 21) u30 30),Z5264,(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R u71 Z2016 71),Z6006,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6990 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4575,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2339,(R Z6256 u28 28),Z2339,Z2339⟩,⟨Z3335,(R Z7518 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z681,Z4971,Z681,Z681⟩,⟨Z1600,Z5543,Z1600,Z1600⟩,⟨(R u121 Z2548 121),(R Z6496 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3568⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5104 u84 84),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z5748,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨(R u62 Z2792 62),Z6725,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,(R Z5151 u84 84),Z919,Z919⟩,⟨Z1900,(R (R Z5822 u63 63) u127 127),Z1900,Z1900⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6829 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4254 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),Z6060,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3102,(R (R Z7178 u28 28) u75 75),Z3102,Z3102⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4730 u63 63) u127 127),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1389,Z5459,Z1389,Z1389⟩,⟨(R Z2425 u63 63),Z6332,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3390,(R Z7594 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5020 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1643,(R (R Z5583 u63 63) u127 127),Z1643,Z1643⟩,⟨Z2644,(R Z6548 u28 28),Z2644,Z2644⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R Z5188 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z5859 u63 63) u127 127),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u57 Z2939 57),(R Z6884 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4319,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1183,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1183,Z1183⟩,⟨(R u98 Z2171 98),Z6128,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u126 Z3195 126),(R Z7357 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z620,Z4929,Z620,Z620⟩,⟨Z1476,Z5489,Z1476,Z1476⟩,⟨(R (R Z2475 u46 46) u64 64),Z6383,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3458,(R (R Z7739 u28 28) u52 52),Z3458,Z3458⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5053 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1698 65),(R (R Z5631 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u100 Z2695 100),Z6634,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3679⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4119 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 Z1060 85),(R (R Z5221 u63 63) u127 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u7 Z1986 7),Z5972,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z6911 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4417 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2310,(R Z6208 u75 75),Z2310,Z2310⟩,⟨(R u126 Z3303 126),(R Z7472 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z651 u69 69),Z4955,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1556,Z5515,Z1556,Z1556⟩,⟨(R Z2506 u108 108),Z6424,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3530,(R (R Z7844 u52 52) u108 108),Z3530,Z3530⟩⟩,⟨⟨Z811,(R (R Z5086 u84 84) u90 90),Z811,Z811⟩,⟨(R u98 Z1757 98),Z5715,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u85 Z2764 85),Z6680,(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z3735⟩⟩,⟨⟨⟨Z271,(R Z4171 u84 84),Z271,Z271⟩,⟨(R Z1102 u30 30),Z5273,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),Z6012,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7005 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4587 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5420,Z1341,Z1341⟩,⟨Z2346,Z6276,Z2346,Z2346⟩,⟨Z3352,(R (R Z7527 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z693,Z4977,Z693,Z693⟩,⟨(R Z1604 u127 127),Z5547,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2560,Z6508,Z2560,Z2560⟩,Z3574⟩,⟨⟨Z877,(R Z5111 u84 84),Z877,Z877⟩,⟨(R u100 Z1851 100),Z5762,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 Z2815 126),(R Z6746 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35901 ok35901)
