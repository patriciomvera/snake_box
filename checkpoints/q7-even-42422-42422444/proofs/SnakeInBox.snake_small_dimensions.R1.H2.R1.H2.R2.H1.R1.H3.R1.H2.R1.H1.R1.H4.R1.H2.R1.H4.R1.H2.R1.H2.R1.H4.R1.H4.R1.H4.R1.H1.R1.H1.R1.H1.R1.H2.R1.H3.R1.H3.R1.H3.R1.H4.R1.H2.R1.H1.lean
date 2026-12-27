import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s29193 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900814492802809900) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 126458065109076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 1130525563267301412) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 7969732111551181389844) (lf 1958125) (lf 1958125))) (node (node (lf 221195) (lf 954873081494143048) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 1026930672914759752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16577716375) (lf 5460866824533992112136) (lf 16577716375) (lf 16577716375)) (node (lf 1007675) (lf 891813892027105312) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 9371972933313251541088) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761947) (lf 7231871349203642138632) (lf 761947) (lf 761947)) (node (lf 3227941) (lf 7969885260326791331908) (lf 3227941) (lf 3227941))) (node (node (lf 7969822190145161560200) (lf 9150485875051465343020) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 125907571876035) (lf 1103478675661520916) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260004) (lf 7231817308207136849932) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424613))) (node (node (node (lf 1597575) (lf 1138764) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 15301689444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 134701315325990) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 8191246162823429537812) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 139647305891916) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 8412724213885960978504) (lf 16040452263) (lf 16040452263)) (node (lf 53332287234073) (lf 6124985639985762959368) (lf 53332287234073) (lf 53332287234073)) (node (lf 1126034063100707004) (lf 828759099465662500) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10256632912558071889926) (lf 8486403077401597247512) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 2089135) (lf 1130491476527284232) (lf 2089135) (lf 2089135)) (node (lf 15101321435) (lf 7305703361494888349704) (lf 15101321435) (lf 15101321435)) (lf 3440955)) (node (node (lf 2214764557) (lf 9150593961442522431532) (lf 2214764557) (lf 2214764557)) (node (lf 12027736546106405347334) (lf 1130500273559961622) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941383) (lf 6494001588452941152268) (lf 135805726941383) (lf 135805726941383)) (lf 3473779))) (node (node (node (lf 4630814725) (lf 1138794) (lf 4630814725) (lf 4630814725)) (node (lf 7046733833) (lf 9371846809433940754486) (lf 7046733833) (lf 7046733833)) (node (lf 1794259) (lf 1130514568956166192) (lf 1794259) (lf 1794259)) (node (lf 2007269) (lf 6125039693076896153626) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 1144034161448697946) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 1026937269984591948) (lf 12550856883) (lf 12550856883)) (node (lf 16711884953) (lf 7453160220494521352200) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 909828290939273254) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 1008889886529028120) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685090993) (lf 1130522262853320712) (lf 12685090993) (lf 12685090993)) (node (lf 12986944728738600517664) (lf 7453376393276635529224) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162443)) (node (node (lf 1319071) (lf 126456051843126) (lf 1319071) (lf 1319071)) (node (lf 48933166948361) (lf 1130512368456482842) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032805) (lf 7969903243938975268876) (lf 8121032805) (lf 8121032805)) (lf 3473789))) (node (node (node (lf 581639) (lf 100064887128118) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 8412616119798322495546) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 1103490773510832196) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023655) (lf 765696606027989018) (lf 2023655) (lf 2023655))) (node (node (lf 11879587985) (lf 1144040758518464614) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 136347495776332) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 7305631303900850290696) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195157) (lf 891813893100847152) (lf 3195157) (lf 3195157))) (node (node (lf 119309428007063) (lf 11543593004) (lf 119309428007063) (lf 119309428007063)) (node (lf 14161633475) (lf 1103478675124649996) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 6493920523659648335884) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 1130525562998865952) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 7305604288900155785236) (lf 7315497005) (lf 7315497005)) (lf 900803497686532120)))) (node (node (node (node (lf 548875) (lf 94567328989228) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 123159932829786) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 1130496976098770982) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 7969741118750436147220) (lf 1007735) (lf 1007735))) (node (node (lf 1269899) (lf 1035937874518523976) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 8043735289215570313288) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568621060246) (lf 6051162634893771505672) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1007725) (lf 909815092638990368) (lf 1007725) (lf 1007725))) (node (node (lf 10182981044251920580612) (lf 123155503644696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550758555) (lf 9371981942711529554020) (lf 12550758555) (lf 12550758555)) (node (lf 6241820749) (lf 8191102041038283653128) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 8191327254005001420868) (lf 3195179) (lf 3195179))) (node (node (lf 6107127827) (lf 1026915279751970860) (lf 6107127827) (lf 6107127827)) (node (lf 125907571875973) (lf 1130514567077117972) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 6125039685380314759180) (lf 1892455) (lf 1892455)) (lf 3424615))) (node (node (node (lf 1335443) (lf 14630838362) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 136354877866086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1843401) (lf 138001058709546) (lf 1843401) (lf 1843401)) (node (lf 2023603) (lf 972858890352525332) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 1026937272333533268) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 9371954905720602493000) (lf 11879702701) (lf 11879702701)) (node (lf 12691792317210304249880) (lf 7305577260705321746440) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1720444884832141406) (lf 972878685588357156) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 10268893331) (lf 954846689524023320) (lf 10268893331) (lf 10268893331)) (node (lf 17114292407) (lf 1130494775062216712) (lf 17114292407) (lf 17114292407)) (node (lf 15101321375) (lf 882806691161735176) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 1279072873855795212) (lf 9371972904725949218860) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 15503794375) (lf 1130522263792844822) (lf 15503794375) (lf 15503794375)) (node (lf 1108016365720846502) (lf 747674510937079820) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408249))) (node (node (node (lf 13221568645) (lf 17046683659) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 1116992771199696950) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 134701986414640) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 7305631313796454940698) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 123154631311456) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1144030862041055308) (lf 12550824083) (lf 12550824083)) (node (lf 119311307448473) (lf 5903651732698609958920) (lf 119311307448473) (lf 119311307448473)) (node (lf 3178761) (lf 1071957877524906022) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 1116976278525526040) (lf 48929945329673) (lf 48929945329673)) (node (lf 103366442483872) (lf 1130534357481406472) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321433) (lf 8781541966586139164680) (lf 15101321433) (lf 15101321433)) (lf 3457357)) (node (node (lf 14966579355) (lf 109963645616186) (lf 14966579355) (lf 14966579355)) (node (lf 13490512069) (lf 137999044902938) (lf 13490512069) (lf 13490512069)) (node (lf 59930564976683) (lf 5903633724897170210836) (lf 59930564976683) (lf 59930564976683)) (lf 3383707))) (node (node (node (lf 1630343) (lf 954865384912748602) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1026922976333365306) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 1130525565549002822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543863466164312) (lf 101165405372442) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (node (lf 12282290327) (lf 9150566961834990714964) (lf 12282290327) (lf 12282290327)) (node (lf 121510733373595) (lf 6125057697579801018376) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 972874283515314224) (lf 3277079) (lf 3277079))) (node (node (lf 101715094446217) (lf 7379517379178834346028) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734412128323) (lf 1130512367516958732) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007331) (lf 7453151215494289850380) (lf 15504007331) (lf 15504007331)) (lf 3211615)) (node (node (lf 2886000675) (lf 139651399532616) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 1130494776941264932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 6125039689778361270292) (lf 1957999) (lf 1957999)) (lf 1008889888475185176)))) (node (node (node (node (lf 1106053) (lf 12483354682) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 136354072559706) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695943) (lf 134702523793446) (lf 1695943) (lf 1695943)) (node (lf 1007715) (lf 7969786154746709934100) (lf 1007715) (lf 1007715))) (node (node (lf 5167751181) (lf 1144024264971190283) (lf 5167751181) (lf 5167751181)) (node (lf 11879702699) (lf 954873079279550536) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 7305541231908302716936) (lf 1777753) (lf 1777753)) (node (lf 2056413) (lf 6494001601647080685604) (lf 2056413) (lf 2056413))) (node (node (lf 954846693886673028) (lf 136349643374616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548461) (lf 1144050653250650218) (lf 1548461) (lf 1548461)) (node (lf 14832853205) (lf 828755799051681800) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 8191327255104513048646) (lf 3244337) (lf 3244337))) (node (node (lf 837756402512576650) (lf 1144008871808434220) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1026930679425286276) (lf 134700107366420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 7305631306099873546252) (lf 57731273252903) (lf 57731273252903)) (lf 3441003))) (node (node (node (lf 872488965) (lf 15301640203) (lf 872488965) (lf 872488965)) (node (lf 3288653861) (lf 139654620758136) (lf 3288653861) (lf 3288653861)) (node (lf 123159128375440) (lf 1130525563669954602) (lf 123159128375440) (lf 123159128375440)) (node (lf 1859795) (lf 7969714098252183502870) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 116557561544788) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 1035937872572366920) (lf 11879686289) (lf 11879686289)) (node (lf 14564368585) (lf 666607518621007880) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 1071946878650482724) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 8265096191712208519192) (lf 12282159251) (lf 12282159251)) (node (lf 17114259615) (lf 134702523547656) (lf 17114259615) (lf 17114259615)) (node (lf 14967070879) (lf 999900281473581064) (lf 14967070879) (lf 14967070879)) (lf 3162439)) (node (node (lf 2214846491) (lf 1144008871808679980) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 1103469879971020826) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 765688909446594572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553))) (node (node (node (lf 11074183301) (lf 100064886882358) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 9150539923744552026166) (lf 102816082665643) (lf 102816082665643)) (node (lf 102762974726248130400632852) (lf 134703463465030) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 6272631660065350516762) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 1144037459110920203) (lf 3288604689) (lf 3288604689)) (node (lf 1396180759362289702) (lf 1026943867054456908) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9150593986187708924056) (lf 7305604282303086018568) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3326217) (lf 1071947978162110502) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 102266124582956) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033746499) (lf 1103469879031496716) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961569) (lf 999873891047030792) (lf 123709890961569) (lf 123709890961569)) (lf 3424597)) (node (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 1130496975696117792) (lf 119310502125705) (lf 119310502125705)) (node (lf 109412288176133265261412394) (lf 7969669061156398088212) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 100064886702087))) (node (node (node (lf 110511187370117) (lf 102263910383674) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119232770189) (lf 8265096210403906191418) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967054487) (lf 1130525565817438282) (lf 14967054487) (lf 14967054487)) (node (lf 136905708437720) (lf 6272640670563140157472) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10403094675) (lf 7822194189957278826520) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297241) (lf 8486529211176512684116) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029675162) (lf 7305649318299359805448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522841) (lf 972886383511928902) (lf 3522841) (lf 3522841))) (node (node (lf 119307817394313) (lf 9371765739143089799212) (lf 119307817394313) (lf 119307817394313)) (node (lf 55530505183301) (lf 137998105378828) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 8781316788803793485836) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342687)) (node (node (lf 11476967587) (lf 15301640268) (lf 11476967587) (lf 11476967587)) (node (lf 119860392116362) (lf 1130500274499485732) (lf 119860392116362) (lf 119860392116362)) (node (lf 69826438324303) (lf 7231844334202947633172) (lf 69826438324303) (lf 69826438324303)) (lf 83572212711448)))) (node (node (node (node (lf 1597573) (lf 13422362635) (lf 1597573) (lf 1597573)) (node (lf 3691307043) (lf 15033253984) (lf 3691307043) (lf 3691307043)) (node (lf 14966972619) (lf 1130512369261789222) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 7305793440084505690132) (lf 2023669) (lf 2023669))) (node (node (lf 79174300680324) (lf 123154631229516) (lf 79174300680324) (lf 79174300680324)) (node (lf 11745452199) (lf 8412697192288196706376) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 5534689829625983565832) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 6494019616045590200356) (lf 2007229) (lf 2007229))) (node (node (lf 116558434312324) (lf 7822320290746845429784) (lf 116558434312324) (lf 116558434312324)) (node (lf 2089147) (lf 1130484879457419272) (lf 2089147) (lf 2089147)) (node (lf 69825498701915) (lf 7969759126551875895304) (lf 69825498701915) (lf 69825498701915)) (lf 3424567)) (node (node (lf 8043618172539877081226) (lf 9371900847131911159852) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630279) (lf 1130491477466808342) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 828752500785184780) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309935))) (node (node (node (lf 2483134469) (lf 15436177510) (lf 2483134469) (lf 2483134469)) (node (lf 7046832167) (lf 8265042165009354391606) (lf 7046832167) (lf 7046832167)) (node (lf 1745107) (lf 138001058758704) (lf 1745107) (lf 1745107)) (node (lf 991349) (lf 972878684648833046) (lf 991349) (lf 991349))) (node (node (lf 1433735) (lf 1008926172358901850) (lf 1433735) (lf 1433735)) (node (lf 3691405347) (lf 1144024264971468872) (lf 3691405347) (lf 3691405347)) (node (lf 16711950553) (lf 6272568599774962565128) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 7969786164642314584102) (lf 3252619) (lf 3252619))) (node (node (lf 18143619768341) (lf 9371900836136794882072) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548449) (lf 1103490769484300296) (lf 1548449) (lf 1548449)) (node (lf 9371954918371161129118) (lf 7453367386077380771848) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293511)) (node (node (lf 6375596059) (lf 116560447045686) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745223) (lf 1103475377529241626) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 101164465848332) (lf 66527500755017) (lf 66527500755017)) (lf 3375485))) (node (node (node (lf 1105927) (lf 1008906381418037302) (lf 1105927) (lf 1105927)) (node (lf 837765199746654346) (lf 900822185156345914) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 117112149942421) (lf 138003608961118) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 7453232287984164061210) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187981) (lf 1117018061242564708) (lf 1187981) (lf 1187981)) (node (lf 101717107957911) (lf 1117018059967332428) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 6272613635771236352008) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 7969876238833885413418) (lf 3244303) (lf 3244303))) (node (node (lf 101715631349911) (lf 119858310889516) (lf 101715631349911) (lf 101715631349911)) (node (lf 15235326147) (lf 1130493675819008012) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 5903624713299868942348) (lf 1859683) (lf 1859683)) (lf 3178841)) (node (node (lf 123705863954585) (lf 13422395464) (lf 123705863954585) (lf 123705863954585)) (node (lf 14564270217) (lf 138001058627616) (lf 14564270217) (lf 14564270217)) (node (lf 7315742797) (lf 6125012668180596998164) (lf 7315742797) (lf 7315742797)) (lf 819738704393715736))) (node (node (node (lf 900803497552822404) (lf 109956263641099) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486564) (lf 9372062984415078187066) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14967005383) (lf 134705073422430) (lf 14967005383) (lf 14967005383)) (node (lf 2056315) (lf 7969741125347505913888) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 9150359763266782461976) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 9372062998708729348180) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810525) (lf 8781388844198808289288) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 111063023288394) (lf 3490077) (lf 3490077))) (node (node (lf 7969714099905612644488) (lf 7822320301741961707564) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97926090784102505085681668) (lf 1130491477332590612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497681061) (lf 6125012663782550487052) (lf 130307497681061) (lf 130307497681061)) (lf 3514795)) (node (node (lf 12013854883) (lf 17046683724) (lf 12013854883) (lf 12013854883)) (node (lf 12249124504285601153092) (lf 1103490771363348516) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911023) (lf 720657311219318804) (lf 16040911023) (lf 16040911023)) (lf 1143997877564981272))))) (node (node (node (node (node (lf 155653) (lf 981879286095626284) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 14227947604) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 134701181108260) (lf 5302214727) (lf 5302214727)) (node (lf 1958065) (lf 738671709728833556) (lf 1958065) (lf 1958065))) (node (node (lf 352267) (lf 981894679258415176) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 1035937872303718472) (lf 1433647) (lf 1433647)) (node (lf 16577519767) (lf 5534653800828964536328) (lf 16577519767) (lf 16577519767)) (node (lf 2089211) (lf 972878685319921696) (lf 2089211) (lf 2089211))) (node (node (lf 5704425491) (lf 10201169944) (lf 5704425491) (lf 5704425491)) (node (lf 103916399583387) (lf 9371981940512506298464) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321749) (lf 7305658325498614562824) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 8191246189211708604484) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 9371846803936382615596) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 1130500273425743892) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 7305604284502109274124) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457381))) (node (node (node (lf 1204363) (lf 14228185172) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 136354743648356) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101190345) (lf 137999850209318) (lf 15101190345) (lf 15101190345)) (node (lf 2056439) (lf 891794097059708948) (lf 2056439) (lf 2056439))) (node (node (lf 647199) (lf 981901276328181844) (lf 647199) (lf 647199)) (node (lf 1958063) (lf 8486511190180933402696) (lf 1958063) (lf 1958063)) (node (lf 66526963769369) (lf 6493920521460625080328) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 7969786163542802956324) (lf 2089087) (lf 2089087))) (node (node (lf 10256632915856673923078) (lf 900803495471939608) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 2089119) (lf 1103472077786349576) (lf 2089119) (lf 2089119)) (node (lf 140202833862875) (lf 7969786148149640167432) (lf 140202833862875) (lf 140202833862875)) (lf 3506491)) (node (node (lf 6241394701) (lf 9371954890327439704108) (lf 6241394701) (lf 6241394701)) (node (lf 12027736546106338197510) (lf 138001058545686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941351) (lf 828753600296828940) (lf 135805726941351) (lf 135805726941351)) (lf 3506547))) (node (node (node (lf 9463472261) (lf 16644104312) (lf 9463472261) (lf 9463472261)) (node (lf 7046832137) (lf 954863182198439990) (lf 7046832137) (lf 7046832137)) (node (lf 1728707) (lf 1103500667773452336) (lf 1728707) (lf 1728707)) (node (lf 2007253) (lf 6272613645666841002010) (lf 2007253) (lf 2007253))) (node (node (lf 7600842271574581133446) (lf 1026943869403299936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 1035944469373550668) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493385) (lf 7969669054559328321544) (lf 123709622493385) (lf 123709622493385)) (node (lf 3514795) (lf 972878685722574886) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 9150593950447406153752) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685090977) (lf 1130525561388253192) (lf 12685090977) (lf 12685090977)) (node (lf 1585320401457348640) (lf 7969885227341442498568) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3195211)) (node (node (lf 14966595743) (lf 12214681654) (lf 14966595743) (lf 14966595743)) (node (lf 57729259970569) (lf 1130514567479771162) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258185) (lf 909804097522712588) (lf 7047258185) (lf 7047258185)) (lf 3506557))) (node (node (node (lf 1122439) (lf 1116992772475125814) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 8486403096093294919738) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406084) (lf 1103500669115629636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 882806692369694746) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319057) (lf 136348770959466) (lf 1319057) (lf 1319057)) (node (lf 12282388647) (lf 139646433312844) (lf 12282388647) (lf 12282388647)) (node (lf 122610379350227) (lf 7453205256490795139080) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162391) (lf 101166881767472) (lf 3162391) (lf 3162391))) (node (node (lf 88520954912905) (lf 136350985551916) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235375299) (lf 1130500272888872972) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 828743704692031500) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 134700912672800) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941733) (lf 7969687075554907602964) (lf 1941733) (lf 1941733)) (lf 954846692946640920)))) (node (node (node (node (lf 548883) (lf 1116987274916986924) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 125358956118106) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 1103478676869480486) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 747678908983590932) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 1035937874786959432) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8265096218100487585864) (lf 3154468903) (lf 3154468903)) (node (lf 1108004269683425430) (lf 6124949611188743929864) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 893021) (lf 972865487422292000) (lf 893021) (lf 893021))) (node (node (lf 117108257235091) (lf 125354526933016) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224218816401005428890) (lf 1117018059967381604) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761941) (lf 747672311913824264) (lf 761941) (lf 761941)) (node (lf 3457325) (lf 972885278631592004) (lf 3457325) (lf 3457325))) (node (node (lf 6107389979) (lf 1035922479140929580) (lf 6107389979) (lf 6107389979)) (node (lf 125908377182341) (lf 1103500665894404116) (lf 125908377182341) (lf 125908377182341)) (node (lf 65428391796839) (lf 6272613637970259607564) (lf 65428391796839) (lf 65428391796839)) (lf 3457383))) (node (node (node (lf 1597587) (lf 14630871130) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 139653412798566) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101141137) (lf 1130512369530224682) (lf 15101141137) (lf 15101141137)) (node (lf 2056419) (lf 999880488116797460) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 1026937272601968724) (lf 1302673) (lf 1302673)) (node (lf 1450159) (lf 8486529204579442917448) (lf 1450159) (lf 1450159)) (node (lf 12691900403601361141784) (lf 7453151213295266594824) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17114783967) (lf 101166076461092) (lf 17114783967) (lf 17114783967))) (node (node (lf 100615985504407) (lf 1116976278525280280) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114292399) (lf 1130496974085505032) (lf 17114292399) (lf 17114292399)) (node (lf 140202833862863) (lf 891813890416492552) (lf 140202833862863) (lf 140202833862863)) (lf 3178821)) (node (node (lf 1279072873453092876) (lf 1035922479409578028) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15503777987) (lf 1130525562327777302) (lf 15503777987) (lf 15503777987)) (node (lf 1071983720075411622) (lf 828755799320117260) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424633))) (node (node (node (lf 10000375941) (lf 837769595577647158) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1144014369366573110) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 138000521297968) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 7453205266386399789082) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 1117015861950873696) (lf 3288473613) (lf 3288473613)) (node (lf 837769598262853778) (lf 1026940568519524428) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136903762026649) (lf 6125012661583527231496) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211529) (lf 7969885243834116915238) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 1143997876692402200) (lf 48930482233353) (lf 48930482233353)) (node (lf 1597507) (lf 1130484879725854732) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 8191264170624869285896) (lf 123710025179297) (lf 123710025179297)) (lf 3490125)) (node (node (lf 1302679) (lf 116560715481146) (lf 1302679) (lf 1302679)) (node (lf 110514274869385) (lf 1130534358689366042) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076604459) (lf 6124994653782087483412) (lf 61030076604459) (lf 61030076604459)) (lf 3408255))) (node (node (node (lf 1122313) (lf 981886982677020730) (lf 1122313) (lf 1122313)) (node (lf 11068532857727317475340) (lf 102261695545402) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834291348) (lf 134703462809670) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693419988264583272) (lf 8191264180520473935898) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812111379) (lf 6862963498122637312024) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 8412724220483030745172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 6272631650169745866760) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 1071953475720249392) (lf 3326231) (lf 3326231))) (node (node (lf 119307280490633) (lf 819749695282135084) (lf 119307280490633) (lf 119307280490633)) (node (lf 55530505150531) (lf 1130514566540247052) (lf 55530505150531) (lf 55530505150531)) (node (lf 1035953273856082082) (lf 7969660049559096819724) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244383)) (node (node (lf 3422871587) (lf 14227767372) (lf 3422871587) (lf 3422871587)) (node (lf 981897982089117834) (lf 1103475378200330276) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324327) (lf 6272613642368306118676) (lf 69826438324327) (lf 69826438324327)) (lf 1008889888743620632)))) (node (node (node (node (lf 1138821) (lf 12482723851) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 139652607492186) (lf 125355399856260) (lf 125355399856260)) (node (lf 1827023) (lf 101166210834470) (lf 1827023) (lf 1827023)) (node (lf 811091) (lf 792714905257377812) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 1144024265844047944) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 9150539933640156676168) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332425) (lf 7453115184498247565320) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056381) (lf 828753601907441700) (lf 2056381) (lf 2056381))) (node (node (lf 116558434312338) (lf 139648178307096) (lf 116558434312338) (lf 116558434312338)) (node (lf 1532087) (lf 1103458883646619656) (lf 1532087) (lf 1532087)) (node (lf 15101305045) (lf 7231889363602151653384) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 972886378143219782) (lf 3309873) (lf 3309873))) (node (node (lf 981871590588432522) (lf 8265096202707324796972) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670170696942895236) (lf 137998642249748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65428391780423) (lf 7453205258689818394636) (lf 65428391780423) (lf 65428391780423)) (lf 3457387))) (node (node (node (lf 1409359877) (lf 15301959780) (lf 1409359877) (lf 1409359877)) (node (lf 2617548809) (lf 900819986133090358) (lf 2617548809) (lf 2617548809)) (node (lf 1728595) (lf 138000118644778) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 720658410730946582) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 1117009264881107028) (lf 1433739) (lf 1433739)) (node (lf 1450129) (lf 9150620998433449492552) (lf 1450129) (lf 1450129)) (node (lf 16711885013) (lf 5682272789415183171592) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 6494019617145101828134) (lf 3195139) (lf 3195139))) (node (node (lf 12282224791) (lf 8412670144302153367576) (lf 12282224791) (lf 12282224791)) (node (lf 1144016572148727966) (lf 138001058430984) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 140202699612367) (lf 101164197412872) (lf 140202699612367) (lf 140202699612367)) (lf 3211591)) (node (node (lf 2214846487) (lf 9372062976718496792620) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 1130491477735243802) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755045) (lf 7969786150348663422988) (lf 66527500755045) (lf 66527500755045)) (lf 3539321))) (node (node (node (lf 13221666949) (lf 954863185889493046) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 8486511180285328752694) (lf 102815948431523) (lf 102815948431523)) (node (lf 102762974726248130400518164) (lf 138001998348358) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114800375) (lf 6493992588950267789338) (lf 17114800375) (lf 17114800375))) (node (node (lf 9731940489) (lf 1144037459983581280) (lf 9731940489) (lf 9731940489)) (node (lf 1396180759362289686) (lf 1117015860944044108) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1794139) (lf 7969687068957837836296) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7969786166841337839658) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462613) (lf 109962706092076) (lf 101715094462613) (lf 101715094462613)) (node (lf 13356277955) (lf 1130491476795719692) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 1071931485487693832) (lf 15101304993) (lf 15101304993)) (lf 3473749)) (node (node (lf 6509830169) (lf 12483117114) (lf 6509830169) (lf 6509830169)) (node (lf 14564270277) (lf 1103478676466827296) (lf 14564270277) (lf 14564270277)) (node (lf 109412288167125515646877738) (lf 675621314945531924) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 10201653272))) (node (node (node (lf 684626317392527492) (lf 1116994971498381370) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511141) (lf 9150566947541339553850) (lf 103915728511141) (lf 103915728511141)) (node (lf 16577667271) (lf 138002266128458) (lf 16577667271) (lf 16577667271)) (node (lf 136905708437688) (lf 6494001599448057430048) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12013707411) (lf 8043555118842196099096) (lf 12013707411) (lf 12013707411)) (node (lf 16711622809) (lf 9150611997831264501844) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 7453223270889304653832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 999907981276201030) (lf 3244315) (lf 3244315))) (node (node (lf 119309428072601) (lf 837764095804915756) (lf 119309428072601) (lf 119309428072601)) (node (lf 55531042054213) (lf 1130534357749841932) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 5682272791614206427148) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408225)) (node (node (lf 12013838499) (lf 15435874380) (lf 12013838499) (lf 12013838499)) (node (lf 981897982089117834) (lf 134702523777060) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503516619794991923246) (lf 7305631310497920057364) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116976279532273688)))) (node (node (node (node (lf 1138823) (lf 13422911560) (lf 1138823) (lf 1138823)) (node (lf 6912663591) (lf 136354475212896) (lf 6912663591) (lf 6912663591)) (node (lf 16040714443) (lf 1130514568285077542) (lf 16040714443) (lf 16040714443)) (node (lf 2056437) (lf 882786897804951572) (lf 2056437) (lf 2056437))) (node (node (lf 94567664820362) (lf 126452897726540) (lf 94567664820362) (lf 94567664820362)) (node (lf 1433771) (lf 8486484168583169130568) (lf 1433771) (lf 1433771)) (node (lf 48933972287513) (lf 5682263782215928414216) (lf 48933972287513) (lf 48933972287513)) (node (lf 1941725) (lf 828755800930730020) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 8043681219631762702360) (lf 1237015) (lf 1237015)) (node (lf 1499311) (lf 1103464381204840456) (lf 1499311) (lf 1499311)) (node (lf 69825498701855) (lf 8191120055436793167880) (lf 69825498701855) (lf 69825498701855)) (lf 3522871)) (node (node (lf 2214813717) (lf 981879283881033772) (lf 2214813717) (lf 2214813717)) (node (lf 12027628456416746422278) (lf 1130493676490096662) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526599) (lf 7969732107153134878732) (lf 131407143526599) (lf 131407143526599)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 868359) (lf 4630618117) (lf 4630618117)) (node (lf 7046750217) (lf 8412616117599299239990) (lf 7046750217) (lf 7046750217)) (node (lf 14698586323) (lf 1103489672657010736) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 101165136936982) (lf 958565) (lf 958565))) (node (node (lf 1695879) (lf 1008926172627337306) (lf 1695879) (lf 1695879)) (node (lf 3691405331) (lf 9372062992111659581512) (lf 3691405331) (lf 3691405331)) (node (lf 15101272217) (lf 828744803935240200) (lf 15101272217) (lf 15101272217)) (node (lf 3260675) (lf 792724800862027814) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 981868288764755992) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515697) (lf 1130512367248523272) (lf 1515697) (lf 1515697)) (node (lf 1843297) (lf 7969876220142187741192) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 6375596055) (lf 119858981978166) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 1130496975293464602) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032807) (lf 882782499758440460) (lf 8121032807) (lf 8121032807)) (lf 3391869))) (node (node (node (lf 73735) (lf 1026920777309929483) (lf 73735) (lf 73735)) (node (lf 837764100167843978) (lf 7822320309438543102010) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510599237829) (lf 16443179112) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783975) (lf 6494019610548032061466) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715081) (lf 126453166194790) (lf 10805715081) (lf 10805715081)) (node (lf 12416639143) (lf 1144039658134208588) (lf 12416639143) (lf 12416639143)) (node (lf 104576584825608357357961290) (lf 6493974564656153624584) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260687) (lf 909820590197129258) (lf 3260687) (lf 3260687))) (node (node (lf 119307817394327) (lf 123156845821996) (lf 119307817394327) (lf 119307817394327)) (node (lf 13624729795) (lf 1130494775330652172) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 6051198665889813790732) (lf 6913040483) (lf 6913040483)) (lf 3277145)) (node (node (lf 15100813471) (lf 116561655005256) (lf 15100813471) (lf 15100813471)) (node (lf 972888033719779464) (lf 1130512368859136032) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742765) (lf 6272586620770541846548) (lf 7315742765) (lf 7315742765)) (lf 837753102634795032))) (node (node (node (lf 900803498022609030) (lf 109960491532360) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707655931444491223180) (lf 954873077803089992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14967005335) (lf 138003608305758) (lf 14967005335) (lf 14967005335)) (node (lf 1040507) (lf 747685506053357600) (lf 1040507) (lf 1040507))) (node (node (lf 12013756563) (lf 9371720692151699734552) (lf 12013756563) (lf 12013756563)) (node (lf 1414197357163462698) (lf 1144034160576118874) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 6510321755) (lf 6272640657369000624136) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 118759604682840) (lf 3522845) (lf 3522845))) (node (node (lf 7969822190145161576596) (lf 8043681230626878980140) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681079912863791333380) (lf 1103472078591655956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 6272586616372495335436) (lf 125909316706469) (lf 125909316706469)) (lf 3539297)) (node (node (lf 15235080355) (lf 119860995244116) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285601153036) (lf 1130512369127571492) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17114718415) (lf 6125057704176870785044) (lf 17114718415) (lf 17114718415)) (lf 11543863340))))) (node (node (node (node (node (lf 548869) (lf 1008900883591462956) (lf 548869) (lf 548869)) (node (lf 6778363941) (lf 136353669906516) (lf 6778363941) (lf 6778363941)) (node (lf 6375989323) (lf 137999715991588) (lf 6375989323) (lf 6375989323)) (node (lf 1941681) (lf 6494001592850987663380) (lf 1941681) (lf 1941681))) (node (node (lf 614411) (lf 1008916276754251848) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 109958276939848) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568621060294) (lf 5682227753418909384712) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2056411) (lf 101165808025632) (lf 2056411) (lf 2056411))) (node (node (lf 5704458261) (lf 116558433779736) (lf 5704458261) (lf 5704458261)) (node (lf 12550824107) (lf 9372063005305799114848) (lf 12550824107) (lf 12550824107)) (node (lf 6510321741) (lf 7453232278088559411208) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 891820485338775620) (lf 3309863) (lf 3309863))) (node (node (lf 3959676955) (lf 954857684640301100) (lf 3959676955) (lf 3959676955)) (node (lf 125908377215173) (lf 134702523645972) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 7969687071156861091852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506533))) (node (node (node (lf 1335435) (lf 14227767307) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 139653278580836) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695945) (lf 1130534359494672422) (lf 1695945) (lf 1695945)) (node (lf 2023651) (lf 7969903248337021779988) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 1008922873824018516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1008916274808094792) (lf 1450033) (lf 1450033)) (node (lf 66526426767385) (lf 828743704423596040) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884496544902529118) (lf 792723701350400036) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256632915856606773254) (lf 9150485864056349065240) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550856879) (lf 1130493675550572552) (lf 12550856879) (lf 12550856879)) (node (lf 15101321423) (lf 792708308187611144) (lf 15101321423) (lf 15101321423)) (lf 3522875)) (node (node (lf 10478164982626674442252) (lf 1026915280154820652) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 13490512067) (lf 1130512368188047382) (lf 13490512067) (lf 13490512067)) (node (lf 131407143297191) (lf 7305658327697637818380) (lf 131407143297191) (lf 131407143297191)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 16643981323) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1026920777310109750) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 1103503966308384816) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 828750302701420570) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 116555346772044) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493337) (lf 8191029983444245594120) (lf 123709622493337) (lf 123709622493337)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 9371954879332323426328) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685025441) (lf 134699302060040) (lf 12685025441) (lf 12685025441)) (node (lf 1585320401323098144) (lf 8191246156226359771144) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3244363)) (node (node (lf 10671579287) (lf 136351656640566) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745161) (lf 1130522264061280282) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032777) (lf 972854492306014220) (lf 8121032777) (lf 8121032777)) (lf 3539325))) (node (node (node (lf 1237127) (lf 900822189384204346) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 900822187169611834) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 134703328591940) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023607) (lf 909828290133966874) (lf 2023607) (lf 2023607))) (node (node (lf 1450129) (lf 139647305891946) (lf 1450129) (lf 1450129)) (node (lf 12282388631) (lf 1144050653250650188) (lf 12282388631) (lf 12282388631)) (node (lf 122610379350171) (lf 7969714090555602108424) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211543) (lf 7969885249331675054128) (lf 3211543) (lf 3211543))) (node (node (lf 101715631349909) (lf 139649520484396) (lf 101715631349909) (lf 101715631349909)) (node (lf 8338874188302428700867) (lf 134702523580428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 7231790286609372577804) (lf 15369789603) (lf 15369789603)) (lf 3473755)) (node (node (lf 2885984291) (lf 13422641224) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 137999447556128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941677) (lf 693635713455046676) (lf 1941677) (lf 1941677)) (lf 954846693215076376)))) (node (node (node (node (lf 548899) (lf 1144008872681259052) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 126458467762266) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 1130500274633703462) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 7969759133148945661972) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 109960491778120) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 8412670170690432434248) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568620961942) (lf 6272523563778688778248) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1711434936395595868) (lf 999887085186564128) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 117108257235077) (lf 126454038577176) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548475) (lf 1144039658134257764) (lf 1548475) (lf 1548475)) (node (lf 761933) (lf 8781397851398063046664) (lf 761933) (lf 761933)) (node (lf 3522861) (lf 8781623064364780814404) (lf 3522861) (lf 3522861))) (node (node (lf 85232590957989897410068490) (lf 94565114150956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276696404162) (lf 1130522263658627092) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029942616135) (lf 828750301761896460) (lf 61029942616135) (lf 61029942616135)) (lf 3359083))) (node (node (node (lf 1597603) (lf 15033524320) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 16643981418) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646737) (lf 1130514568553513002) (lf 1646737) (lf 1646737)) (node (lf 2056403) (lf 828750302432985110) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 1035944471588290644) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 1026930673317609544) (lf 11879686289) (lf 11879686289)) (node (lf 12691900407449987383320) (lf 7969660047360073564168) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114718431) (lf 882795693897973796) (lf 17114718431) (lf 17114718431))) (node (node (lf 10671562903) (lf 1143997876692156440) (lf 10671562903) (lf 10671562903)) (node (lf 17114292383) (lf 1103478674856214536) (lf 17114292383) (lf 17114292383)) (node (lf 14967070927) (lf 909828288926007304) (lf 14967070927) (lf 14967070927)) (lf 3195205)) (node (node (lf 1279072873855746060) (lf 9371981911925203976236) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 15503843527) (lf 137998776467478) (lf 15503843527) (lf 15503843527)) (node (lf 1108012517094375590) (lf 7453250294686092181516) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 900819990092513334) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 8265096208204882935862) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 1130534360165761072) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 7969714100451206758426) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731785) (lf 1117015862219309152) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 1035947767908483148) (lf 1499191) (lf 1499191)) (node (lf 136904298930329) (lf 6272586614173472079880) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227913) (lf 891803992664358950) (lf 3227913) (lf 3227913))) (node (node (lf 10330573015638421438472) (lf 9372062965723380514840) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4765294659) (lf 1103466580496564236) (lf 4765294659) (lf 4765294659)) (node (lf 15101321377) (lf 909801898499457032) (lf 15101321377) (lf 15101321377)) (lf 3375445)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (node (lf 14564270279) (lf 1130493677161185312) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133265261609034) (lf 828744804740546580) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3441023))) (node (node (node (lf 4899151881) (lf 1008908580441292858) (lf 4899151881) (lf 4899151881)) (node (lf 97318390292645) (lf 1116994970222952506) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564352199) (lf 1130534361642156102) (lf 14564352199) (lf 14564352199)) (node (lf 1693419988264583256) (lf 972862188887408666) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 7379472332187444281368) (lf 1812127763) (lf 1812127763)) (node (lf 12416639129) (lf 9150593983432754987092) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 6493992579054663139336) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424537) (lf 891820490707484740) (lf 3424537) (lf 3424537))) (node (node (lf 119309428007061) (lf 8412535047308448284716) (lf 119309428007061) (lf 119309428007061)) (node (lf 55531042021443) (lf 1130525561656688652) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 8191020978444014092300) (lf 1876069) (lf 1876069)) (lf 3277151)) (node (node (lf 6644097059) (lf 14630469708) (lf 6644097059) (lf 6644097059)) (node (lf 113263322349706) (lf 1130496975964553252) (lf 113263322349706) (lf 113263322349706)) (node (lf 61030076833871) (lf 6493974571253223391252) (lf 61030076833871) (lf 61030076833871)) (lf 1026904286984699928)))) (node (node (node (node (lf 1204357) (lf 12483387450) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 125359358771296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1958095) (lf 138001058676774) (lf 1958095) (lf 1958095)) (node (lf 679987) (lf 972878684514615316) (lf 679987) (lf 679987))) (node (node (lf 95117487743109) (lf 116557561364556) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450159) (lf 9371900862525073948744) (lf 1450159) (lf 1450159)) (node (lf 66526963769429) (lf 7969624018563054534664) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007277) (lf 7969741127546529169444) (lf 2007277) (lf 2007277))) (node (node (lf 954846693886673028) (lf 8412553050711841521688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1532079) (lf 1130480481410842632) (lf 1532079) (lf 1532079)) (node (lf 123160135155924) (lf 7305676339897124077576) (lf 123160135155924) (lf 123160135155924)) (node (lf 3359031) (lf 972888577166475338) (lf 3359031) (lf 3359031))) (node (node (lf 981886983952621706) (lf 954857686116761644) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1026937276495052932) (lf 1130534358286712852) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808136231) (lf 7969714092754625363980) (lf 61029808136231) (lf 61029808136231)) (lf 3506539))) (node (node (node (lf 4630585349) (lf 15436144742) (lf 4630585349) (lf 4630585349)) (node (lf 7046750245) (lf 7822320307239519846454) (lf 7046750245) (lf 7046750245)) (node (lf 6107603027) (lf 1130534359763107882) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 1117009265149542484) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 9371981927318366765128) (lf 1466419) (lf 1466419)) (node (lf 14564368537) (lf 5903633718300100444168) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 828755801064947750) (lf 3219847) (lf 3219847))) (node (node (lf 6715326495144419672198) (lf 954846691000483864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548473) (lf 1103489669972656136) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 1071957875511640072) (lf 17114587343) (lf 17114587343)) (lf 3227975)) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (node (lf 57729259987013) (lf 1130493676758532122) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 792710507210866700) (lf 57731273498697) (lf 57731273498697)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 981884783653765174) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 9150593966940080570422) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311307530437) (lf 138002266783818) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 6272640667264605274138) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 1035953267949748324) (lf 10805715085) (lf 10805715085)) (node (lf 1396180759362191382) (lf 1144037459110920268) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 51133398212635) (lf 693629116385280008) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162383) (lf 792726999885283370) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507029) (lf 11543347244) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624713411) (lf 1103472078054785036) (lf 13624713411) (lf 13624713411)) (node (lf 15101272225) (lf 5534689831825006821388) (lf 15101272225) (lf 15101272225)) (lf 3490133)) (node (node (lf 10625756950164884619280) (lf 136351925076026) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13490495625) (lf 1130500274231050272) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 5903651739295679725588) (lf 1941613) (lf 1941613)) (lf 10201686040))) (node (node (node (lf 7379382255801213173892) (lf 1144016569262653498) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 1026922976736215098) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564253847) (lf 1130534361910591562) (lf 14564253847) (lf 14564253847)) (node (lf 1121531563521802424) (lf 828753601639006240) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161191059) (lf 8264916047727113371672) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475160) (lf 9150621005030519259220) (lf 136351858475160) (lf 136351858475160)) (node (lf 9224362949183415074970) (lf 7969732104954111623176) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440925) (lf 108864000032838) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007049) (lf 9371783753541599313964) (lf 119309428007049) (lf 119309428007049)) (node (lf 55531042086981) (lf 1103466581033435156) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 675616916899020812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440993)) (node (node (lf 15235063971) (lf 868428) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 138001058660388) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 7453205263087864905748) (lf 17114718439) (lf 17114718439)) (lf 1116976279800709144)))) (node (node (node (node (lf 1204359) (lf 1105996) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 139653010145376) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972615) (lf 1130522264866586662) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 7453376399873705295892) (lf 2007267) (lf 2007267))) (node (node (lf 94567463469188) (lf 9329000524) (lf 94567463469188) (lf 94567463469188)) (node (lf 16040452267) (lf 981894677043822664) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 5903624711100845686792) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941693) (lf 7969759141945038684196) (lf 1941693) (lf 1941693))) (node (node (lf 84022336846697872777953286) (lf 8265042148516679974936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499295) (lf 1130485978969063432) (lf 1499295) (lf 1499295)) (node (lf 12913153249393756454942) (lf 828759097586614280) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359035)) (node (node (lf 2214813709) (lf 9150566939844758159404) (lf 2214813709) (lf 2214813709)) (node (lf 98531217785703672605851654) (lf 1130494776001740822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 738667311682322444) (lf 131407143526567) (lf 131407143526567)) (lf 3359091))) (node (node (node (lf 2483200005) (lf 1106026) (lf 2483200005) (lf 2483200005)) (node (lf 3288637449) (lf 900819988146356278) (lf 3288637449) (lf 3288637449)) (node (lf 14295916739) (lf 1103490772168654896) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 972859989864153110) (lf 958549) (lf 958549))) (node (node (lf 1433759) (lf 119856096428122) (lf 1433759) (lf 1433759)) (node (lf 3959840803) (lf 981901273039798348) (lf 3959840803) (lf 3959840803)) (node (lf 16711885001) (lf 7231799291609604079624) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 9150566928849641881624) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515681) (lf 1130514566271811592) (lf 1515681) (lf 1515681)) (node (lf 53332690018337) (lf 882780300735184904) (lf 53332690018337) (lf 53332690018337)) (lf 3408201)) (node (node (lf 10805829787) (lf 123157516910646) (lf 10805829787) (lf 10805829787)) (node (lf 57729259986953) (lf 1130500273828397082) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274569) (lf 7453376395475658784780) (lf 7047274569) (lf 7047274569)) (lf 3416479))) (node (node (node (lf 188423) (lf 1026920779927552054) (lf 188423) (lf 188423)) (node (lf 837765199679471754) (lf 8043681238323460374586) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510599237781) (lf 16845832296) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089207) (lf 828755800259641370) (lf 2089207) (lf 2089207))) (node (node (lf 11879456905) (lf 1117019160485757030) (lf 11879456905) (lf 11879456905)) (node (lf 12416639127) (lf 126450951569484) (lf 12416639127) (lf 12416639127)) (node (lf 104576584825608357357961242) (lf 828750301493461000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293455) (lf 972870984980430890) (lf 3293455) (lf 3293455))) (node (node (lf 101715094462601) (lf 125355869110316) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161600707) (lf 1103475376589717516) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 6124985642184786214924) (lf 7181475939) (lf 7181475939)) (lf 3342681)) (node (node (lf 15100813465) (lf 119860189937736) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 1130514567882424352) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 828747003763834900) (lf 7315693645) (lf 7315693645)) (lf 837753102903230488))) (node (node (node (lf 1138699) (lf 954873077803057159) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 981894675969966152) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16577716423) (lf 1130534363252768862) (lf 16577716423) (lf 16577716423)) (node (lf 1007723) (lf 7305703374689027883040) (lf 1007723) (lf 1007723))) (node (node (lf 14161240211) (lf 100065759117336) (lf 14161240211) (lf 14161240211)) (node (lf 1414197357163462682) (lf 9372063002007264231514) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 6241869909) (lf 6494001586253917896712) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 122058139566174) (lf 3178785) (lf 3178785))) (node (node (lf 7969822186296669536392) (lf 8412616112101741101100) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926681115941660810297348) (lf 1130493676355878932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497435301) (lf 6493947545257412608012) (lf 130307497435301) (lf 130307497435301)) (lf 3375461)) (node (node (lf 12013887651) (lf 123159530176596) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939107644646129676) (lf 1130514568150859812) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718383) (lf 6493992585651732906004) (lf 17114718383) (lf 17114718383)) (lf 819749699509993516))))) (node (node (node (node (node (lf 155659) (lf 1035922481355735084) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 139652204838996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731147) (lf 1130534359360454692) (lf 7449731147) (lf 7449731147)) (node (lf 15973843120) (lf 828753600833699860) (lf 15973843120) (lf 15973843120))) (node (node (lf 1155211) (lf 1008916277022687304) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 1117002666804346952) (lf 3288719399) (lf 3288719399)) (node (lf 999917878626533526) (lf 5903588682303826657288) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2056379) (lf 882793494874718240) (lf 2056379) (lf 2056379))) (node (node (lf 5704425477) (lf 119856968712216) (lf 5704425477) (lf 5704425477)) (node (lf 12550824091) (lf 9150621013826612281444) (lf 12550824091) (lf 12550824091)) (node (lf 794717) (lf 7969741112153366380552) (lf 794717) (lf 794717)) (node (lf 3162411) (lf 7969903274725300846660) (lf 3162411) (lf 3162411))) (node (node (lf 6107160603) (lf 981879282807177260) (lf 6107160603) (lf 6107160603)) (node (lf 117111478853765) (lf 138001058529300) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820014244) (lf 6051252709085342334988) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359079))) (node (node (node (lf 1597579) (lf 14228217940) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 15435907174) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1843407) (lf 1103478677137915946) (lf 1843407) (lf 1843407)) (node (lf 2023635) (lf 909808495569223700) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 1008922874092453972) (lf 1187979) (lf 1187979)) (node (lf 1369121227842879504) (lf 9150593976835685220424) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12691900407449987481672) (lf 7231790284410349322248) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1720444884832141422) (lf 8781442902787499622436) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 100615582834835) (lf 9371846792941266337816) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550856863) (lf 1103473177297993736) (lf 12550856863) (lf 12550856863)) (node (lf 17114603743) (lf 8781442887394336833544) (lf 17114603743) (lf 17114603743)) (lf 3350935)) (node (node (lf 1279072873855795220) (lf 9150611975841031946284) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 13893181639) (lf 1130514567211335702) (lf 13893181639) (lf 13893181639)) (node (lf 1108016365720846534) (lf 7969741114352389636108) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375481))) (node (node (node (lf 11074084997) (lf 16644137080) (lf 11074084997) (lf 11074084997)) (node (lf 32438613270563) (lf 100062672289846) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698569923) (lf 1130525564072607792) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 7231844337501482516506) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 123154362876000) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 1117009263874179148) (lf 12550824099) (lf 12550824099)) (node (lf 136903762026697) (lf 675614717875765256) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 101166210678822) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233365) (lf 9371981900930087698456) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416589985) (lf 137997836943368) (lf 12416589985) (lf 12416589985)) (node (lf 15101321437) (lf 891787499989942280) (lf 15101321437) (lf 15101321437)) (lf 3440973)) (node (node (lf 1302683) (lf 139650191573046) (lf 1302683) (lf 1302683)) (node (lf 12101532535098123517960) (lf 1130525562596212762) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 61030211084363) (lf 5682272796012252938260) (lf 61030211084363) (lf 61030211084363)) (lf 3359103))) (node (node (node (lf 1368199) (lf 102263910137914) (lf 1368199) (lf 1368199)) (node (lf 59926403964941) (lf 9150485882748046737466) (lf 59926403964941) (lf 59926403964941)) (node (lf 9002984002601856041108) (lf 1130514570432561222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 972878684917268506) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1144050654123114616) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8486484175180238897236) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 720650714149552136) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227927) (lf 891809490222497840) (lf 3227927) (lf 3227927))) (node (node (lf 119307817394325) (lf 6863008545114027376684) (lf 119307817394325) (lf 119307817394325)) (node (lf 1613893) (lf 138001058463756) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 7305577262904345001996) (lf 15504007363) (lf 15504007363)) (lf 3490139)) (node (node (lf 3422855203) (lf 136352864600136) (lf 3422855203) (lf 3422855203)) (node (lf 99740291179273090748661770) (lf 1130534359092019232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 6051252713483388846100) (lf 15906676909) (lf 15906676909)) (lf 981868290710913048)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214951990) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 14630600794) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695947) (lf 101166210785318) (lf 1695947) (lf 1695947)) (node (lf 974899) (lf 7231916391796985692180) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 1117002668079775816) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 8486457146985404858440) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568218308758) (lf 6493884492663606050824) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2056429) (lf 6272640672762163413028) (lf 2056429) (lf 2056429))) (node (node (lf 83572884127876) (lf 10201415704) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685107373) (lf 1144040757645885542) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 6494019600652427411464) (lf 15101305051) (lf 15101305051)) (node (lf 3178801) (lf 909835983359918150) (lf 3178801) (lf 3178801))) (node (node (lf 120409073868947) (lf 1116987273641558060) (lf 120409073868947) (lf 120409073868947)) (node (lf 954873085387358340) (lf 1130525562193559572) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029942616103) (lf 7231844329804901122060) (lf 61029942616103) (lf 61029942616103)) (lf 3391851))) (node (node (node (lf 7158066364012550996100) (lf 15301927012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 17046683754) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1843345) (lf 1103500667370799146) (lf 1843345) (lf 1843345)) (node (lf 2056371) (lf 7231844335302459260950) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 116557293109332) (lf 1695889) (lf 1695889)) (node (lf 1450157) (lf 9150611991234194735176) (lf 1450157) (lf 1450157)) (node (lf 15101272277) (lf 8191020976244990836744) (lf 15101272277) (lf 15101272277)) (node (lf 1148555360443678942) (lf 972867686445547556) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12282175639) (lf 8043735262827291246616) (lf 12282175639) (lf 12282175639)) (node (lf 17114259631) (lf 1130500272620437512) (lf 17114259631) (lf 17114259631)) (node (lf 17114587355) (lf 972878683709308936) (lf 17114587355) (lf 17114587355)) (lf 3342661)) (node (node (lf 1302559) (lf 1116987273641803820) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 1130534358420930582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 7969759128750899150860) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473785))) (node (node (node (lf 13221601413) (lf 900819990360948790) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 8486457137089800208438) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974726248130400632900) (lf 134703329247300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 720660609754202138) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473609) (lf 1144037459715145824) (lf 3288473609) (lf 3288473609)) (node (lf 1396146124410372118) (lf 1144034160575987788) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 136903761928345) (lf 6493947543058389352456) (lf 136903761928345) (lf 136903761928345)) (node (lf 3260681) (lf 972868785957175334) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929301) (lf 100067101294636) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033730115) (lf 1130488178260787212) (lf 5033730115) (lf 5033730115)) (node (lf 15101305049) (lf 972852293282758664) (lf 15101305049) (lf 15101305049)) (lf 3391829)) (node (node (lf 1826975) (lf 123157785346106) (lf 1826975) (lf 1826975)) (node (lf 13490512009) (lf 1130494776672829472) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176133265261609002) (lf 7453160227091591118868) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 83571943604235))) (node (node (node (lf 79791760533807327459983364) (lf 1035930178205564986) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 1144016568389828666) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967054535) (lf 1130522267282505802) (lf 14967054535) (lf 14967054535)) (node (lf 1693419988130267224) (lf 6272631663363885400096) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10134659219) (lf 774702703892070424) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 9371954912317672259668) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 828752500516749320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490073) (lf 107764488405060) (lf 3490073) (lf 3490073))) (node (node (lf 101715631349897) (lf 819749697295401004) (lf 101715631349897) (lf 101715631349897)) (node (lf 46734412161093) (lf 134699570495500) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 666609717644263436) (lf 57731139018789) (lf 57731139018789)) (lf 3318163)) (node (node (lf 11208532131) (lf 15033172044) (lf 11208532131) (lf 11208532131)) (node (lf 119860593516682) (lf 1103478676735262756) (lf 119860593516682) (lf 119860593516682)) (node (lf 61030076833839) (lf 828750302298767380) (lf 61030076833839) (lf 61030076833839)) (lf 1035911486239457304)))) (node (node (node (node (lf 1335429) (lf 13422878792) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 126458870415456) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 1130511269750145062) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395718072385586) (lf 101165002719252) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 774698310208405636) (lf 123154362794060) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468655) (lf 8265123239698251857992) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 630578721601978376) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007261) (lf 747687705076613156) (lf 2007261) (lf 2007261))) (node (node (lf 116558232961156) (lf 900803493458673688) (lf 116558232961156) (lf 116558232961156)) (node (lf 1532063) (lf 1103463281693196296) (lf 1532063) (lf 1532063)) (node (lf 1826911) (lf 7453250292487068925960) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 999917871512141912) (lf 3408183) (lf 3408183))) (node (node (lf 981886983751221386) (lf 9150539918246993887276) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026937276696404100) (lf 1130488178931875862) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 108203214782563847118798918) (lf 6272631652368769122316) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 15435874315) (lf 1409392645) (lf 1409392645)) (node (lf 3288653833) (lf 8043681236124437119030) (lf 3288653833) (lf 3288653833)) (node (lf 6107586579) (lf 134702523875376) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 7453232285785140805654) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 1144030862645379156) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 1117002666804592712) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 6124994647185017716744) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 9150539907251877609496) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 1130511267736879112) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 7305793433487435923464) (lf 17114587295) (lf 17114587295)) (lf 3260743)) (node (node (lf 2080595991) (lf 12214435894) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 1130494776270176282) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274597) (lf 972878683977744396) (lf 7047274597) (lf 7047274597)) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 1008906381149601846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 783720904639398026) (lf 9371981917422762115126) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510330785989) (lf 134704671424600) (lf 121510330785989) (lf 121510330785989)) (node (lf 2040055) (lf 828753601236353050) (lf 2040055) (lf 2040055))) (node (node (lf 11879456909) (lf 125353654567012) (lf 11879456909) (lf 11879456909)) (node (lf 12416639155) (lf 125351439925324) (lf 12416639155) (lf 12416639155)) (node (lf 52232909840411) (lf 6125039683181291503624) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 101166479114282) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929289) (lf 116559775957036) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161584323) (lf 738667312957390860) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764448) (lf 5682263784414951669772) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3539285)) (node (node (lf 10805829785) (lf 139650460008506) (lf 10805829785) (lf 10805829785)) (node (lf 119310502109321) (lf 134702523744288) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742821) (lf 6051225691885624573972) (lf 7315742821) (lf 7315742821)) (lf 819738704125280280))) (node (node (node (lf 900799099506311300) (lf 109956263641095) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 1144016568390074426) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16577667223) (lf 134704670769240) (lf 16577667223) (lf 16577667223)) (node (lf 136905573990584) (lf 7305658338692754096160) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10403111059) (lf 8412490000317058220056) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 9371981933915436531796) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 738665112659066888) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473693) (lf 1071965575314260038) (lf 3473693) (lf 3473693))) (node (node (lf 6789122479188201341064) (lf 900814488574951468) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55530505150469) (lf 1130488178797658132) (lf 55530505150469) (lf 55530505150469)) (node (lf 107598678076773038304034852) (lf 6051225687487578062860) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490145)) (node (node (lf 11476983971) (lf 16643981388) (lf 11476983971) (lf 11476983971)) (node (lf 59928551661581) (lf 1130511269615927332) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 7969714097152671875092) (lf 16040911055) (lf 16040911055)) (lf 1143997877296545816)))) (node (node (node (node (lf 1335431) (lf 622603) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 126459138850916) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714439) (lf 1130525563401519142) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 7969885233938512265236) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 136348770959436) (lf 253969) (lf 253969)) (node (lf 1433767) (lf 9150566955237920948296) (lf 1433767) (lf 1433767)) (node (lf 66526963769417) (lf 6051198663690790535176) (lf 66526963769417) (lf 66526963769417)) (node (lf 1810621) (lf 765702103586127908) (lf 1810621) (lf 1810621))) (node (node (lf 10256524826167014998022) (lf 8412616101106624823320) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 2089143) (lf 1130488177992351752) (lf 2089143) (lf 2089143)) (node (lf 12913288357382577569822) (lf 7231916385199915925512) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3391803)) (node (node (lf 1812111373) (lf 8412724198492798189612) (lf 1812111373) (lf 1812111373)) (node (lf 12027736542807803314182) (lf 1130496975025029142) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 127008828350631) (lf 6272640659568023879692) (lf 127008828350631) (lf 127008828350631)) (lf 3424627))) (node (node (node (lf 4630683653) (lf 868363) (lf 4630683653) (lf 4630683653)) (node (lf 7046832165) (lf 9150485880549023481910) (lf 7046832165) (lf 7046832165)) (node (lf 14295916691) (lf 1130512369932877872) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 6051252716781923729434) (lf 2040053) (lf 2040053))) (node (node (lf 1695903) (lf 1117012563684425818) (lf 1695903) (lf 1695903)) (node (lf 3959840787) (lf 1008922871206674508) (lf 3959840787) (lf 3959840787)) (node (lf 14564270233) (lf 7305586267904576503816) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 891813892429758502) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768329) (lf 8412724187497681911832) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450145) (lf 1103500665089097736) (lf 1450145) (lf 1450145)) (node (lf 1585320401457348696) (lf 8781532959386884407304) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490121)) (node (node (lf 10805829783) (lf 125356540198966) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745221) (lf 138001058578458) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 891789699013197836) (lf 66527500738633) (lf 66527500738633)) (lf 3441021))) (node (node (node (lf 319495) (lf 1035927979182309430) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 8265042167208377647162) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 138004682702958) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783927) (lf 7969759136447480545306) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187977) (lf 1117019160754192486) (lf 1187977) (lf 1187977)) (node (lf 16577405111) (lf 1144040757645852748) (lf 16577405111) (lf 16577405111)) (node (lf 104576584825608357357895706) (lf 7231844327605877866504) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326223) (lf 882806693846089776) (lf 3326223) (lf 3326223))) (node (node (lf 119307280507017) (lf 126455380754476) (lf 119307280507017) (lf 119307280507017)) (node (lf 15235342531) (lf 1130496974353940492) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 6272559594774731063308) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 1008894837821472912) (lf 123158724870216) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 50032947060803) (lf 1130522264463933472) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693613) (lf 7231817312605183361044) (lf 7315693613) (lf 7315693613)) (lf 900803497418096664))) (node (node (node (lf 106507) (lf 954873077803057163) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 1008916274136842312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907031) (lf 138004682096744) (lf 14966907031) (lf 14966907031)) (node (lf 1007707) (lf 792721502327144480) (lf 1007707) (lf 1007707))) (node (node (lf 7748434236364146507923) (lf 102264782405656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414197357163397146) (lf 8486529217773582450784) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 6241869901) (lf 828753600028393480) (lf 6241869901) (lf 6241869901)) (node (lf 3277089) (lf 130854232637544) (lf 3277089) (lf 3277089))) (node (node (lf 7969822190145161576584) (lf 900814490588217388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 117111478853827) (lf 1130494775867523092) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099008066820260036) (lf 828747003226963980) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391845)) (node (node (lf 15235113123) (lf 125358553464916) (lf 15235113123) (lf 15235113123)) (node (lf 12249124504285601103884) (lf 1103500666968145956) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1144045712428351662) (lf 828752501322055700) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 837764098019508268))))))
set_option maxRecDepth 524288 in
private def p29193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169a389c24318b91b7605286d90d721b9c09246bd814a1b7415386bd0e2531fe63f8bc703762e5a63fc1b703722eaa600c08101062eea4cdc99b1801317e2f5895e989b1ed43714c018d060a7c343833305b631fc0218c5e9337266c349868f053e021c5a4827900ce1c6c05581af039e072c0e381c11f42020c1468c01044e0b6c6268fed8086025a600c06717e22e6c5da8bcd180203442068fe7026e04e409f8b7d164a012c0394fe780ba3f9a7e5c0a51f961b227f1c29f1fb3019c7dfc2db044d3e8614f8067044e0b6c614499b8d261a3c14f8087169209e400b8c7f0156025a381c23d04c21ad462a870316791ad614680830d0a101c2e5899b049a1c2435a86d7014a03445d984d717c131fe349868f053e021c5a482790d0e1a0c19982db17ee025a62fcbf5189b30e411e8b32986b00a47ef802d0d0a02fc0e781cb07e62e845cd8b97174e2eac13085cb09ae266a5fbc69301aa0d225f3cbf7164a0edc5fd4b498d0e30d238dc6930d1e1a1c38d8ff1010e2d245f3829f1fb209e461ac1f704b930961e4839097cf2d246038c25046a31fa5a4cff11fda1c6c1388275009a30d46268083050a317c05b81af039e072c0e381c118fa2ebc5e58be71f8e017406880a51f42309411b8b4900e604dc7f14c5f9f9e2f2c7f8871b04ea31340268fed1f42309411b8b4918be018c0398f4702d23efc5f34fa180ce0a7c0f78fa1044d3fd614f82ea9fe7018c0394ff18e363f647f7c6930d1e1a1c13e828101160a6c7f54fed8e361a4c3478687014e02b415680d904fa0a047f5c1f104b91cc63da87309fd31edc36b471b8e36317a7f1c0ed00ba3f8a7d8c6931f613f8634986870d060ccc14a834896e718bc311806500ce0bac7e2471b8e360cec626471b9fae30d438d8261180e098c5b9804d010e3f845a480971f7a0b6c11b8c249fcf03b47f2c0a51fc71b6435c86e7023d3f86026808701a6025a7efc1c71f4d3f560268096972b03bc09a470382d201ca374c6e90f2e1c0a370c7b70dc11c6e62f833b189a2e5438d86870d06083c6038231184a3f7c16d8332972b3f545ca4fdf8e360a7c14a8c25189a08c41078c06972b1a1440180ab038e07045ca4fdd879e12127edc7c90f393f6619d8c5e9faf1a1c10bc08b042d3d460468f508e0b1af43824fd58d0a18b431181cf0396071c63e8bcb09ae31d47b7848e9fa705bc02180729fa31f2c3c7c7bd0f1d066634386850331085e14d8258841f083c00b82169f9f1a1c3428fcd8112065279cc08903311c6e38d8fc51e71066607b81989f971ed436a4b9597962f9c0cd819d172a2dcc7e4c04b012d3f1e3428409080a31b47b78c749f8b1a1c34180b701720cca79cc68f1e723f0e14a86069e731c6c7de86870d060ccc0e381c11e722d2462f833b189a08dc11e8c251f6a301a7e0c4bb09113ce679c807318be2f9c5e581691f7f066c5ca4fbd8d0e1a0c7ddc0ab015a0cca7dcc0671f6f0a7c7dac1ef044d3ece03180789f6303741a44f398d1e18ac30d80470092161238dc71b0d1e1a14315861b0b0215fc79c83d307d625ec4bf8c7507c225da79cc0551e7231fc3158623077a31b479d8fa10b513ce679c8b489f5f00647d6c02d04193eae0248f389f5319347d1c6a70d8f1f1c36387b98f721a3238dc71b1f453e9e34386851f4b02240cc4fa39f421a3c316862b0c46186c2bf85a91e76122a791c6471e453e8616d8c5e8e370b7462f46c58c5a188c24546c38d8a1c6a338c643096619d20fcc1f903f618da263c63f098e19c2336c4510eaa19b436187b09f1f141c7c74f9f825e0baa7cec6490b7219a20d3c18b034d3e6e3238f929f2b0b0c01745438d1a150c7ca87ba9f3319947c34f9783ea00ba354c64f0d511c563e487149f2b1ef43b94f938cf61aa27c8c6390cd93e3e0e985408f3f1e7c30b4f8d8dea1d463d687508ddf1b0c3774f8b80a208427c4c7670ef21c8a3afc7c90ebd3e1e31f86708d831b0438c82d29f0b3e0431b4f8385660aac0614f81805200ac2b54f7f8532095a7bec53f1ef71eac3d687749ef319042bf869b08c53dde00a802b071d3dd60f981f11ec93dce03180dd00e53dc6079810e9edf023420b835b07e53db60a78f6b81de043a7b4cac70b822b027b3c10f0052084a185c687061e0c2a7b2c68706153d8e3418f6186221a827afc0af017e077a7aec0690cc20eba7adc06301b6058c03a4f598e6e3d5e3cb86e89eab02d405d802e9ea71a343c087ad0f7d07d60f981f50c6d3d4620c83f29e9f195c3384f4d8842030a7a5c6250c6212227a4c0db037e055c0ef4f4781b6018c0b780729e8b036c031817107ae01d20b3c16709a13d0e0a780ef022119de31f8676891b018c06e8076890f123431384869e83154c3504f3f8a8e1a8279ec489090e198479d43eb811a0d541f54f3b882201a41e48353075d3ce603180df07aa01da79bc1c30a9a3cd620985389e67018c20883cf075d3cc603180df07aa01d21f5c40f07d53cbe32584a30cd93cb627f867f07c2176426d868d0ebe3cae3e487b89e530a7412c4f278c7219ac2b98f258f521dfe3de877e885713ec26e4423884610ac0614f238cd61a9c790c7a71e3f1f243e34f1d81fa064a78dc6310c4e16b42d382a1044d3c6631c85c5093e19ba21fc6390c9619b221ec43d087e00ba334c6390cd1) (ReplayFast.packedGroup 6 0x1a1c10c89d292770a7c5a442198432270a387c6470cd5086610c870f203e2efa387cfe1038e2efa10cd02f12821a0c343833d1f7a0cec49d833301660a6c14f82a300f20864809871b17662ef45dd80d1046e2c7c80a80470e1e097c1318097169d24ee7e28fbd067a40bc1018941038e072c0e78bb3172e2f1c7e082f5127604e409f8c35163d3f0634286230c5a283c28c8fc1143101e603c8c0c8ec31ef43b0502f928240cc516902f0cf240c438b502f856e193c33c82d3023640bc35490310f9540be3428a0f0c4618b428b8519205e2862819c64f0cf218e4815866b0f5240c63de871f18b940ae30d862b0d1e17042c08a20a0271a14343902a92970cf45d98139028a2e5c58f8047202525063418a2e9277145c34286230d0618b44a5893b0a322504817c4b9091140b62f486068f571eb43d5502b838e06523a7c7bd0e9d40a625d8556a04f0cec5df5023838e0cca80fc1bd1f9d06660e281989f6303c40cb4c5d856e0bf23e3c7c90f8e3e6a479cbbb0b962f0a35cc2a511e61ad435c8c15047231725b8c0db1f6123ce35c82a50d2618bc31186830d0e0a8c5b883330692407c1758c15046208dc5fa8b33008e055c479501f8d0e0a8c3418b7106661ae4174901f082a17fa80fc693054a0d24311862d0b4a123c80cc6850d063cda5b8c6b9054a07045cf48eb882a030a404c4210a711ae615288eb00f20a8c8128b71067a408c40486b905b62e745e78bb7201a2ca409f9018a01b011447946b991d60a9403c8b7120460a8c19e902520023f5c60086850d061a1c7e28333039e407c5ce8c090d72307c02e82850d7a1024202900ca03f089c00b81ef11e6407c5a3823d180920261519025067a188c34186870c5a202403382db066608b40e785a5091d4096341868703960b741995023854a01e415186830d0e071c7ef83330052005416d88f31652083411e8be89fdb034c7f6502181e23f7a5b8c2a511d601e4151833d0d06402c05f81c70396073c5b885fea03f08fc1218b29164a2e360f7820c96e32e340b48fc916e240740ce8b2104862f9280ecb1f2037090c5e44b71962a090c5b84fc9815602c47e44b8d8c4618b424785a510132f3c4048bb696f32de45c68b4b03362d3a5c6c1a1033a2dda475cfff11d60bcc5c6500b8d061a1c80d4b8d8bd2258c31c86790d0608e4791896491d7402c19e88f3002a01140238b8d1fbe405c475823116fa04e45cd48eb846223aa479c06301be01ca475c68711d61a14479804703162ed280dc2ed0665405e03281cb202d4066342868711e6062c475501580c606bc80a8015067a40040ae901785ba04d280ac0632029404e0319012a02b3d1c800901382ba0b747de8072a01708dc8055001a0022e5c0d88b989fd3047407680e916ed093612680a51fd21c22387c083050e017c35e82a70be21c3c12687078f6a1c1a7ffc2a51ffd403e0698072a01708e45a34fd38d0a30b47b78c2a971b005402180451fbe2de65a98b79033e2eca358c6870d0601940e582dd067a3ef419980c105361ac406880cb20062d4c021815d00e51ac60cc8c010d611b363d286cc8d6306643588fd302ba2e327e9c19900ca04d400a8073171b08dc58f46b180ca1ac409a801501de01cc805819b046e2c62358c13702ba054c0b08fd30d621bf45c6900b846e2c825c6c6850d0607540cd853b171a14e429e8b8e9fa7017c14486d5014a101c2058237182f1a1459e8f6f167501e635a807900ca072c0cc82dd067a2edc5e78c17026a054c4044c1783322edc5e780ef1013066c5bf40798d6a202435c86850d062e7403c81b303762f3c79b8c1e90131a1c03e808101062edc60481c710111ae606280d1019e2f3c59480631fa501e635a8b9d00ba1c6c8078289014a1b6435c86e70e6a01e419e8bce87a30b3436e407980ba403c8058137027e04e40a08b2916fe3074031804500f20f441eb8c19182e308c1a6858d0745402e805901180ba047a807c685080e102c806cc1b1ede306236ec05d0db93f4e06780cb16523f4c5ad500b81ce03b4805471d8f921c72805cfdf176d402605f8332a00f1a14802c08d07dd400e06880cf164140060d981b717653ffe34786069eb701147ad4ffd8d0e1a0c317862303820cf417583329ff7306c2ca8c669e57185c3468f2b0f391b1e31c86c71f353f6e30b8fdb0ef93fe63db87089fdb021c7f64ff7880e102c6334fbf8db202925fbc7a50e692e7e349834893370d441d148099f4e0a6c014825c833302240cc46b593363fbc7eb871b0d6a30a438d899b0d6a1a4c1a48b9f0e36266c35a8fef053e1a1c34181c106660b341748b671746019c5fb81b701da202261ac073008a011c5be480980ba032c131828d0106202407180c308021b72404c08d1012172c62a4bf79f9e2efa5cfc71b13361ad461c4b59808a01ca381c08d081e030a35acfef1fae0a7c03386870d0a1a0c16d833d1f7a0ccc11380b1017e06bc0e781c7002e00b40f081ef07e62e7c35a8bd5177a06745b146b580ba30045fb87030d6a09841318b588e070a2402e8bfd17ba2f0c63880d1081a1c0c7f3813917112fde5af8bbb033a2f425cfc1cb01623f5c61a8b9e93370a7c033899b03de3efc3498bf703820d227f8c7a50dcd1c4e3898b3297ef0a7c5fb899b03de021c03380c3045218ac3118fa18822)) (q (ReplayFast.packedGroup 6 0x2e9e20586850d06062429c805b07360e8c1dd8595174d2f1e144828f18192efe033829301852d4e34286831e6e2d4a5dec6850d063cdc5ea4bab8c56188c3418baa976b0eec2a48c6e975f104c1274bab852e2db25d3c54918392e8e5d38bae87df02341f7424f9746093c5d58baf983e2ef435a4bab849e2e9e5de8237188d0fbe20783ee973b01e460a4b7f811a1a145bf424f849e103c8034b7f881e039449dcb9d07e5024e0188092849f135c127829f052a2eaa127cba309ae31d449d8c2d051a2dfc0dc808100b6093c05280cd019e2e9c5ee424f9746135c0dc818900b61a0c34386d90f4a1b9c19982cd175e306c12786b49277135c49d424f85d20cfc1278bad17b924ee343808b12752ebe11b8c550676310249dc93b04ba306c0f8823317f92e8e5d18603188e090c63d4b63819e031c5b14bab988208dc60d4ba389ae1054301900717452e9e19f8c4096d72dac0ce8bdc974731041218c72973b00840614b8f84c21ae25c4c4150c56188c341868705460ccc2ff82e90b592e0e343808b053a0974016868508360fca5b6c5ad0bfd06260e081888e132efc3018c3e8daf155421841898312033c0668bd506762f620c4cb9d038e02fc05e8685178e06245e08f6f177e31f20c4c1c1039e2e7447b818917ca1c6c1468b83067630a20c4cbe5173a2e0c5e38b6d0676072c38d81c7173a23dc60081af00b6029436b87b70e860624342870917123dbc5c7800b01da31645d34b8f97b2071c5ce88f7180206bc02d80a50db21e943738ba297132f1c6294709973a23dc61446df8dbe02920c4c1c10311093e5d584d7174d092e5d78407174d06260e781c7173a23dc6008b83178e2db40d7805b17ce2f9438d828d014a1b5c3db87090d0a062c0c4824f18d106260c581c7173a23dc6008b83178e2db40d7805b17ce072c5f2871b051a029436c87a50dce1cd436b87b70e121a1426b81891ede2f740cd819d17122dac7e0824b1f9106260c481af17b6047c5d24b6d8d0a180c5bf8c6917d22ed2127cbe11ede066c0ce8c71171e2db42e58fc904be093a5f3cfd309ae30c25e3c1cf03962f9a5d1c11f1745092e12f81c7173a23dc600824b049e079460385cb178d047e02d813f023d3ed6077811698fb2e7447b81c7129623cc5e54c598b960fa261cc0ab01620262602c51717cf0e64311862d091d2f963018b82977b0cec62c4b83973a071c0d780bf017a016c3418b83177a07040e581cf0d6a2f545d08c470bfe2efc09f80ed0b12312c61f83bd0812047c7ac83a0977f1a0c5f34bb59ede31c25d6c13f203d2e6e7fb8c6d080631d25c1cb9d00d62e0c38982db17352e760e58b9c84db09b41198bb496d306745b44b9d977e2e7411d8bac96fb1a14203840b16f92efe05e811b177e30147fe8be498470abc7eb4be584762f92602cbbf179e02f408d8ffc977f2efc602833b182930165df8bed18192efe5df823717f708ec6254bf182da043a5dfc33b177e08cc5fa4bbf838e09d45df4bed8486308a5afc19d16bd2fa605f80bd0d06100c2038c6918fa2f9e2d285fe979b016c01a83c300dd2f1e05f80b100b601ac3428bfd1ede0fcc5fd834b06aa2f9c1cd4b9b817a02dc7da4b83847a090c6024b7f881a3f1a5becbdd1ede2f6a5bbc6830d0e0a548114b4b81163faa136c1f104d92d260f8827c922b03bc80b473b8e4e1cea47bc08b127509d60ce8fc116cd09b6343808b04da096a0cac5c50b8208ec12082431706065447b827505b62efc61c8b87067e2f641748145169523de13a806711ee019c48a8fb717e124560338b49068e2ed45be819b179909d65db8c15181a2dfc1a3819b179d06565c186850d0e022413a819517d230345bb82af2036083247bcbf5169230e20cac06701121a1434388f717e207bc11380bd032923de03380890d0a1a1c80d8fb084eb060c4a581990112186c315868f0d0e2f1c49d827517362fc42c08bf516fa2fb4176813b122a0abc47b4bc7982a0cec606427596ee2f1c1068fe304ea3fa616d8c389fc7022449d868f16ee2f1c106869317530abc13e4b838d0a1a1c5d98b8291ef092447b4b8397062fc461c8c0d173307bc7f14b8386760cfc5df8c15204e2fd25adcb9917512d2e5c18b4b20020b3402d900d00de2d6c3678f571fd12e0e06680c717aa2f347e08b5296b7186c315868f173a2e6c5d081ef16b6083410780550afd2d2e018803316fa2d2c7e08b82a01b400402d8ba317b22e1c8068fe8a04f2f640f78051041a09d40ce8b6696b709d416d8bcf033a2d6a369c6cd0da5407e076811ca03b019c5a4501b8052065a806c0cd0dc600cc3da86c900dd3f7e041824a8e1f18e43874bc780523f7a5bbc0890d0a1a1c5e3494b8432071c7e782188e3f1ef438f42198432409c5de894b163e08dc5df82db176d252e80d894b201a2dda80dc94b16ee409c5de901d02d22efa80ac15120270f3c2454fe1855e08327eac051021d252e10c894b05da2efa7e0c08701ae09d47ea494b84322efc177890f145a252c8158bc89297252c5df4fb18526089a61ac66b17bf1a343d487bd0f752f1e00a8196976702247d84b9997662e640a58b1c9767050c0a08b2097532ea45ef813f16812e5e311862d09112d6680d8bbc969f02ac05b8b588cdb18e421a849d09fa19b25a4c2931f6925067bd85408433) (ReplayFast.packedGroup 6 0x1eee3dd868c8f471f0434647a18f7e1a3230bc7a30c2d1e763d086168d7f1e7430b400f8d7e003a35dc6bb001d1ade35b800e8d671acc0074b7d85360c6412e4b7981a6010c7f94b7780ce3ec25b9c655098d19c632b867096db022c7bf4b6b80a23dc204ec087013916063208580844f019c11343ed811a0fb21f8c08d07e108be033822e8457019c115422980ce08a2116c06704590976045825c84ab022c12a42578116095a12cc08b04b1096e045825a8d5f1a0c35744658c861192278c68509e113ce34284f289eb1a1427a44ef8d0a13ba1d7c069075d04d6032813480eb018c03a407b80c601ea04bc087012d026e043809a8aff19042bf45878c82161a2c1c6410b051616320858488d7190c23544678c86119a231c64308c511a6321846880ef018c03b46738c7e19ca33ac63f0ce92da60448f1c832702240c94191811206420cbc089032d13de34284f696c701e460b491582a624525afc6551f0d1236023848c96b301247a24b4380f22d0a5a0c07916812cf603c8b3c967701e459d4b3780f22cda597c079165d2cae03c8b2a965301e45944b2580f22c92590c07916412c7603c8b1c963301e458c4b1580f22c5258fc079163d2d1e03c8b4696a70a8c4754b4f80ca06fc0ac8134966706fc032814f17291c2e3cd870a9297012c04c48f3862209e23fcc0d50133021c04c47dd80ca06fc0ab81348e3712f47a746b58d6a06740cd8d688d6b364c0cf8df48cf3010c03286b4874314e422084f4831318bc31183a1033206221d0cc230fba0e8419d82950d061a1c19981cb0e6a010c0e78fc51f7a01dc1ec8b9687430e8414a86830d0e1f7419981cf03960cfc311862d0ff219e21d0c33b0c060e8438d47f996f22d3c0b584888fbb1d0c311862f06760bac3fc833f01ba1f723fcc0dd04d91f765b9807316f11db60238f7280e70114039474386761cd233cc079164219e410c411d81d204e408e473580f22cca389c1bf01851c26096848a8db70ea424540a5814a1b6c3cb876d0a391bf60458f288dcf012479846e3853a17fa26cc063008e01da26ac4d909aa3caa36cc0431e8d1b5636d80a48d6b057480746b1808e3d1a33cc19d162917c6072841101850ac607282a58826030a136c08700860262039c15100e506265bb833b05d501e60c48fcf04da01e45ac426d8c06062413688f705263f3c2f8426d854a1a14802826c854b01e44a5818901820a9447b867905621bf22f8c079129606245e58b7f11e50ac637185cb16fe104463342a5818206245bf826d8c0606247e7807912962f2c5db826d11e509d639886c880f3062403c80c5019a033c13a8b6317aa021c2f882a3082a0cf45ee427580f20334158407980f20a9435886b504e91ac6152818900d61a0c34382a306661ac416d87128d630a945f68237054b01e415285f18d6a2fec60642a580f210541518c4b054a1c2411d8c0c854b062415184150d0617fc34383330c56188c1cc8fe90b5909d611b8b9c80f301e40c486850d060a9413a806705261ac420086d50e121c6c07280c3118217c445e46d585260e645bf860317351ac613a829303121ac419f8baa8d6309d414988f700ce0a9403c81890d0a1a0c34386d5067e0ccc16682e90d621c2438d86d901ca2dfc0618087117a172c5b546d983122f4407280c3010e2d7a358c08100b61b8c37e828d014a1b643d286e708221ac237ec415082231b2371c41118551b5613a829303121a0c343839906660ba436a8603180a2e9c5d146d584ea19e60c4868305261a1c19982e90cf230142098ba28cf30e64311862d0cf11ac65d28bad17b519e6210848e8743172c61442b186760cfc5ec42758676305419d833f04662f6413a8bf4849f03940c3424b8e6606563db8742830f022c14880c2823f0ac406140798312093c03c80c5019a033c0638bbd16a60a54043833b08262f7203cc24f03121a4c341868700f2047c14f833305b640641a4411f80f21a14127868303122ebc29c806b0d0e0a4c80c833b06660ba42a480e516b605fc5df818b0fb901e60c38685049e1a0c0c48baf0a7214ec0c1806b032a17a41d08bc71e6e152433c8f6f08fe40045cf8b5b00f21ac45be824b01da047c37187b50dfa0752358c08100b6029436c87a50dce08dc5de8ba101da047a33cc6230c5a30645ed8c3f091606c43588c528743061c127868303122ebc31786230d0e406414a80e506660cec5b982eb018611fc0438b6917b506561278baf0e36180c38d8683054617fc0c4868706661a1429c806b0d2618ac31186791e6e152421783491f3216b4812900b00d22d6c06187f90fea18e40ca8f22830f2ebc0c383a116da1ad2002c0a50daa1b643da87a50d921cd4037800507352db61cc8685049e1a0c0c485390c4618b42a48b8909150e860c38baf049e020402d86850d062db438d840b07422f1c39a87a50db202940d88bbd1e6e08dc5e74b6d87322ebc151862b0c461a0c5b641878732093c0c48baf030e0a4c5d34bab83061a0c343900105d20cca5d3c6850d0614e431186870c5a152419982e90915061e1cc8baf17561c6c205808103122f8402d824f07421cd43d286d9030e02921d0c40b07321a1434181890a72016c5d3834b06a22f947fd8bb507412f9634283f3811a0fca5f0c283051a0a3c604833b011603945eecb730185))) (q (q (ReplayFast.packedGroup 6 0x2ea43fe4b4f8c960b4a451c6812081206e40a8023016204d440d815502c2228c0ad9060901f0adc40748a39036124482a88150236215415b87b2903702c40119055102a04d408d80b310363dcc5a78855056e0ccc83188a30f67192c3d9506383ba4172828c71f0e2d2d3e0588023026a02cc5a781dd20ba0cca5a7c02310363dcc40a8087011241945a7906320a2411a360c18b02361b02832c81b1ee62054831905103162082831c11b1b6d208604380891042378a830c18b20bf021c0448e451afe06846ee47b385a63e44361c6c30f6536de32582b703161b0617e86c10e41208672681a11b09206e058802320aa205409a80b302a62ccc199905d1056417c21c84631b6e203c31c8681056e20b4280818b093e0bf440d8725070a1a3441085dd1065417e0118013022d41762938556a0b7176c43050598046004c3218116a0af146426e5055811a0224369c44109e9024e018806f0da6024a451c8a3092a22ea829c8b1092a2322828c853092a2162827c311055e0d22826cfcf089d412e4cd85270aae180c733c69f069136de04380891cce36dc0ce8e82a093195c26086749b2b067c6ca50479c2a399c0cf8db6a08b0a640fb8228a0870a4c81f4fa98cf6176c2f58fa8a083176c12487b90e3a0bea0fec1fd03fe18da81fc1ef045140f61218ec6a077071c1848190a073038481bc1c101852e7e06d8b9ea06b011c03a47c78f8e1e9a819cf250cd50b5603282d48aeb15742ba4c31a04e030c0448f648c1f30c41cd42d580d2121a167c2cf0c1e0b52818c051022940be2e583e6a0571ddc3df502781160a6c0615025889a12a2811c0e901da355a7f2c05d1fc9407e02a802ea03707941328fdea033036c0b88074a01f102c2c6839c9fc7105c7f146f78a1a02441ff86f70355403625784b7071d401e04c827ca00b0a5419950018ab615ca7fdc5130d413fde2898462823303c40c84113823200540894feb8d1a1c9417f4fe98876118a7f1c35b075d3f4e3bc8790872f178c350438d871a00641cb4fcf8eaa1efa7e4c51909f615027e3c51108761192638c5d718e1184e3a7877f0ae2184c2274fc5887212bc2324787887611a22e8c7b90f0e17427dbc12f1f6319942474f99870a3dfe21c84669ef31e8c3c685d286af18c42c0857f00aa0d5c1c74f73887211927b8c5630afd3d9e332812f096a12227a7c3851ef13d363b987750e9e3d163d584510c1a3e42798c5650ac600ba794c43b09dd3c8e22084f0823f0aa408f4f1d861e1a8262cc4fd18b1364e2fe80c298fb12bc2ab4c7597be19a2638c08501063172637c63b0f4531b65ef8f9098d3104c633c42f018531762ae85d298b310d42704c5585360c2481146f78e921bda629c0150419311e02780989883014410947a58386038c152412580ba1e947ac8124987f19041094c3184ea01ba616c01d032530ae296844109dd30a60e280f703212da62758b6898471104287852109dd307e07881bd032130761ec807a983707d43c945a18b36168431b4c198ad618da1aec35f06ba18da60bc359071d303620883ae981310e42314c0780962e9a602c5fb0d5d2ff67ba821297f701940e580c297db0d0435047c180a21f025f4c1cd02692f9e0ae9017002a3fca5d0c04517412f860ae876c8e27019438946058c0a1a825eec28d1f7d2f6e060843097b30c5c06142b1852a073c1584bd5839e2f1a5e8c34d07352f3e02a838e96a7072c0328b52801b00341cd4bc785463d325dec3d71f652ed63648c4d04f52ebe0168212975b07d410946bb9eae1aea5d5c41108612e9e06c8098974b0d4c1c74ba3805a0e425d0c1691fe508560fa8214973f011c7f94b9d8cba1aba5cdc1cb172f03bc09a427b836e03b4808427784f61a7413b4b959ea615d25c4c75f09b52dfe1a9839286b30d641ab86369337197429386ae8ff3036c3e4c1630f8b01147f947c381c610c23e0c0ef0f7b054c08747bb809a1fe23dbc04b0ff11ed607681248f5b021462c47a5880a266a363c67b0d8d1e7e33d8f228f3718fc7a7479980a23d9a08ec1b3023917c603485f0812701fc04947978d0231723c9c05104191aa633d86a880df016c03745d18cfa17422e9c67d0ba5173e33e85ce8b9b19f42e644df8cfe137a26dc67f09b515d631d8574831b02040c6439f80c20e7a1cec06107390f9e04283e6873701841cd43a380c20e8a110c05f0441049602e812482430174090412380ba048a1f2c08507c9114e31e845288a318f422843e9810a0fa2335c6390cd51a9633d86a485f71a0417d44e18cfe138226ec67f09b910ae33f842a86031a0418042ff8d020bfa17ec68105f919be31c866e889f18f422746a78cf61a9a2bbc63b0aed15c631d85708ae718ec2b9471b8c7e1c6a039c06500e51e263d6879e8f031eb43c447198f5a1c62376c7ad0dd91de63d687808e831ef43dd46b78f4a1ada380c7a50e011ca63da87408e4b1ca4392470d8e521c3237dc7290df51bc639486f08eef1de43bb47678ef21d9a3aac7790ea91d2e3bc874a8e7f1de439f46f98ef21be23c6c79b0f251e2e3cd878a8e931e6c3a447838f361e0a35fc7c90d7d1e1e3e4878c8ee31f243c347278e4e1dc23aec7270eb91cbe393872e8edf1dbc3cc475b8f2e1d6a37fc7970dfd1ace3db86b28e5b1edc396468d8f8a1a323dfc7c30d19) (ReplayFast.packedGroup 6 0x18143ff808710ce02446dc85c508522192392c639093e141c63646718c0a0f7e32b8672820718141ef810702050f7e1ef81038206211a21fc2050aed0f7e30286710c0a02c405380230026418c82481df0222417c0c580b1014e008c00988030ce241240ef81111bd5099e2ec8e52848f156c31d8f2a83530094113411da0561502083c4b90ced040e30285c9011a1fec21f826710b21c9441388530a16416c3e886390d02021c03e808b0112062c34687b90df61d7c62c885101220f7c6bd8d73035606a4123810702061aec08e47258e4621540c5808b0112217c72e42678c0a1fec3d982670e4620aa133c639010e022c044850103160adc3408e5d1afe099c39248618872149c32e84888fb307741a447b38ff618e43d987d9101e21762868894901f0adc45147d9856e142c31c88a28f6710fc46488b10ff618143ec808d010e0224285889d0bc202446bf880f1b1613cc3d988e48fb31fec3ec82b70c7213e445147d98ff610fc30287d90a1e22744078d968fb3181444c8091010e022c0448dab177235fa30bc6170e1b1d54227443f8ff618e434086050b92022c0448507087e1c3482d88530d1a1c8c37d8855031621743ec84b51cbe217e12488608fb314ec05880a7011235f43ec485d8a0e124425187d910a202440d581a9020207440bd470d8ff6181438647b38a2e1b1a386c64b0a0e14ec31c86810f661d043d48f910e1a0adc28388a28e1b021c04490530e46203c4318d7e887f141c3fd86390d02181424a843f0e1a192c7c887a90e82176c2ef88d6909f17a4353470d892a141c31c80870112416c42e874111761ea408081050cde411c3ec85bf097e213a21fc4950a0e18e4340843f011618e4340905b10c21a34124870d1dae16ec42f85e30ac21604101826b0122214221fc43f0f522ea43a04ddd897e12226e3cdef1bba06746b14d9f8a1e362a6cbc08d010e009c00980891afe39941fa8e6308520e3a6bec1df03a63912302c605102a1fea392c68d0e4a0bf2437c68d0e4a1e5a436c0870026022c012821304fd130e2618462902b0c44043808b055e3faa302c605102921a6436850710d21ea43a0867d10e121a6325843f1e3219ac248849510ca16ec434886f0872336633086da9743176c4384b75866a1a825a7c5131f89218e048889c8fcb379c0ce8d5a8c0b1814012825f002608343f280b3004a089c0458e8f10c63a6411c8e9e90c702240458e51068e365a3f2c0b3004a089c043808b0fca218c5a78cfb1b3e08f47598347033a39c25a7c087011608cc5ba8c8d068e067466c4863814e004c7a38ba1169d1f9604580891caa08d4730479f8c721e7a302c33b0492181434d87e5108e02cc012822704be02c419e8333177235f4431879310c2410410d88db0bea181a5dcc24909f21a0431c8861101e192c288850f20a622742f08c6c8c0b0cf43024b75846608c4687460584be37b40098025041a0cd43028bb916ea178c7378d96977309244204605866a1814124825f010e004c012808916ea178c44e82111b8e235a302c33504be021c0458089177235ec3608e5104d2181472d4d7d810e022413282611af939be10288329bd722f41248b4e9b170234044852309e52d3e0458b4f1b1606740cf8dea9b172d3c043808b1abe066c6c54d97810e022c6cb819d1cdd2dd604680890d42187c82c84f51056021c044818b169a2dd40d08bb09bdb02cc058868306653756043808b0112062c04888631afa09846bd4dc7812208146bb48bb8a0618e424a87bf0f421d547a247e58fca229e259879a8e47023404485110e451f9617988210fc9209e611885490431f5408288268fcb208401182f30026043c0598025044e172405880a70fca41940ef47e585e61f9405380131fe6021c0448dc71176050409f81d3195a12e445348bb9bd2327411b833b1bd9208640a802305e6004c08780a71fe6172405880870112418c3ea906503be371c41084bd1176062c64d813f1ba922ee45d888303a601b464e48219042062c45d849703a637da410c0891936050c4104dc79b8e35540ce8dc8a0cb195c25c8f86a0c702cc0589055066541866f48c9d047637e2729c55d04920f842e94863810e022c0448d771ca2098c7294723887613d2360c013004a08322e4c0b1004604d42e486c105e6211a360c0b3016220542e483330046415432e81352092218c45f82b70a02062c17e87230ece1b04306865109ba237c28b85f50d5d1b0640a85c90162008c09a904910c60adc059833320aa1b0445f5041810e02247208dd9034235e27f5c5e504f9390e2608ddb85e619da6dbc7a30f0615c25a7c087011602246bd8e430342376a40dc78d0b9d1ff62b086368e2f004c01282128b93206c27c869f0c7220543408023016204d408d80b3066641542e4815316660d241578717031636dc43087fd20b63faa38bc68110aa22f440182b72081172605880b3102a206c19985c90e2d203e0c588bc8e2f203c82a84f9023618e434087410d1a1c5c39282fd03162d3c42a4feb84923faa82ac08d0112110429784f6a0971a043a045c990361a7c34d80870116172413e8ba98ff61ece2ed88408b93206c05980b1102a0ccc5d4811b06760cfc15b808d010e2d3c82f87b30e2e062c35a84910e3e412c17d85c920a6144445e4ba98d3e1a6c043808b20b6)) (q (ReplayFast.packedGroup 6 0xef468c816d1c35346644d83b7077a41d470d489b800e0ec40108011017602a4403d00d0861001e00386c58a2e0b52139c3b9077e34da0f6c1ed1e020f1478241ed87820f0c7894165876e0ef41dd8f0a800f07b42d78e1f000e059440383b1076e0eec44d86c5077a01e4785907d0d42019c00f82731d5e08cc767489b9c56151c78448079c3e001c0b283bb077a019c76782371dd11b1684e8c6282cb387c003806900ce0594765823b1e2509ce139879282cb001c7248007078a0f042d781ed1c3e05942a38079076201a47828c6b20fa2dd20b2c3b100d23c4477983c11e0638ac0b2855684ab1f1c387416582ca41d2003c5af1c3e0b54034806700ca018c2a680071a5633fc697817f20560ee429381070fee1fcc323870f09321e9c3f18f1f21161a942ca87ee800f16bc0f68e1f05aa153436283b1016e01a40338063003a095400383b9077e2ce46818ce11a6e429c83e8c911e7e346430185ab1a92163c44d8091033a201c6688d23861e064268cc06300d2019c68182391a45001e0038063214e325a003c06700c6342c12a806900c634646a3807f0a9a01940318059198e339c0a081b3019234943018d53051e102c2ca80069a4b018c2a68ce7019201946638141016e0074692852103260fac7f34d1980d2018c005cd47076634f2003cfe5000e002c1d1425580d2018c6a182551a760ed46a7430387ea0f9212ac0630762429c64a802100220e446a786c50a8e42a42a6806319ca02dc12a830f0232334a12ac0630d8a151c854869d0a9a339459f90a100ce018c68380691a86164405c801f2156098c68c82550606334e0ce8cd2a157420c40350a980c62cfc0348d4307621a846a7907d076a34ea853c0a900220262852c4391fed348e03480631a45428e3298f869fcf019c03280630772331c6858ce71a9a335414381b3010a100c7f346c580d2019436250a180d2018c5f28f3f0682348e6928d210772348a5f2c06317ca2cba84fc1410366075284ec0210022190c32083929c5700840088461071d2e3e5c78b2a97cb02ec033806300422f94710c1891679387e2d781ed095e3642694cd33076a34a26f0cde11be606746b341eda13207b403180691952388471183c51c3e152475988cb0b7242820f6c3b1017602a40f683bd077638a47158549086107b603181ed1d6612e465683b3213a329a0f6c06300ce3284657909903da427c4658cb10b2242862df88c51187420c461509f80ca018c2a684bb02f107b603181ed0766329c84e87e9094a232a84ec3b10042004484dcb4f071d07b60318cad0a9216ba0f5c1ed03d61afa003c73717ee3d5c7df80072021426629d85ae91bb17a403480670b1a16ac2e288dca12f354c1da8d3ea12b2fdc1d150938aba175c2b947ed8fe63e447ce866f0c8a1fbc2df87eca12315842c0508f8c6218942454f479e8e342a846c16d20e9422e33090488b5f0ec474c45ab8b5e18942d55087a10e0f14844c3bb1de9421e77883bd1df5421684283c3076e3bd2842ceed077a3bba724c06900ce3afc11d8ef49b23007400881169b07360c724819f1b21360e0d0819b1b050e5e3208396a107198473150818c8e1a9283fc19b19a141f601080110bc60e4283dc17303bd41e60b6845f09a13d1632d8f44a0ef066c6595075803a0044087507386a20f92838c1b71fcd30b605b8c2c999319748244c87990a3274640819d193532166428c87033e3322642c1a103363212837c5e30afd41b601a806f06f61cb4365443f8bbe10fa835c11503be37be03280631bdd41a636487310735419e32c906385de19ca830c21320bf179c350488996be222282dc06900ca122a82cc2310466348a823c0bb016e01a403290470a71414e32b90489b97019c032806320a632dc0a48dcaa0a7019c0318143027a3282824c06900ca10e4245485790ae086c46250478882122a815d02b00ca018c820cd2f028232ea6f7cdef208232940328063027232ea820c0651bde40ae0318cdc9bdf37bc09f81451b9937be6f7813b1c593fae00e801102293f1605b80a903bd3d1e1188d249e8b01a403385f50b5d3ace38d8e99817602a421847ed9cc61fb2747c23919d939fe66b823919b539ce11d82431ce52e865d087d29ce3019c03190609c27384c651823b1c0939be32986729ccb08dc1198ea0909b213410d88889cc701a40338e618ac216b272fc66506b939761a683b30735396e02180d300e92ef60248bbc9cab3d541d74e53883e0eba728ce7f046e39ea275c4eb1f4937ae18c852f1f4936ae0fc82268f6b06dc3da4d9788860d8c31b4d8b802e043a6bec28b044112de0698076884712dc16a842290c3106c1b183ec8b37149c4cd8683095e2d3c82e886116660b9421c8643090a118c79d859b0c6d35ce3d1878d0b9931663c687649773242c08289fe9743041441148e58f521dfc2b848d78d0e0c3435048c98bea196c35748bb8c9219a2458c439113b199431b4899808a3eca44ac55d0ae121a622084ef1fc6123a433c1c1204d218e323866890bf15842bf48598e961e1242ac5e10122214e3d1874907fd2146332848490970e041c4802e904f013c04e480399fe3af41db8ebe8fff3ad476085cb1d911fee2b087d1875216b23d9c815020519c632a86728207040c33888730c72212c3ff8ba10b9221a4081867110e6) (ReplayFast.packedGroup 6 0x2f040418bbb11ee2edc5c18bcb0c56188c74c4be58d0a1a1c59dc1c71f990f46343801f0172097400e80b71f4e30040328063163a2c7c07680691676008434280bb07e62cf42018be500ce2ca41438683036e3ff480183d106653ba631c8f2e89d7072427544b78966414a021c043096d2da60e48b689bdb1a1c6f64ee7802e0064772c25701820fb2767c55f0ba53b362588c089d97108414e80c29d3316542d888369d0f19ec3d14e818f5619aa73ec1ef044d39e63d1874907f539de4288b329cc712fc243460f8b6e08142ef900080130a4c1164005805200541094001800a0004004860e9c9b07bc1154e498c6616b271ec63505d50e7e1a6839e9c57036404d4e238842073c35685389afb07a46be4e1f8cba110429784849c3314bc7914deb80a2045a6dfcef91dfe172c76b4d9586ea15d2691cd231b2a39326bac51308c924be280892e9a4b198c2b085a6992f339c64b81a1196113ae07e84ea978f018c0698bc699c3057c1ec8e5a84db034c1364cd7808a03bc0a88110994f07c41084c9180da2532642c43b09e130b60e48118834f14040d34b6d8c6e0d64472c569005d23761998807861a3d923f6c1f716d91f3e0e3830905ba1f3c07b8c5502c23e942208deb0cba12123e7c0f7202d1c9e00c810e8daf19842d341eb852608a20b9c5dd0ae10166324855b11ca19aa003c065000e1b5c02c817303d60eec1de8e3c83d70194031810119860ecc65e90a71906338416a806500c615340d08cb482e701940318059100e1b5c05b80a903d61c9c0b9907b196905ce1de806502e638ca393c0590dae001c3938059000e019403190a70342320a0f5c0590dae001c0f583bd0aaa01947198727877a068403290a71ae907ae2aa806500c6016458e86d7000e2c6c65a81eb1a421f3c3938c828f9f01940318c9120ed1c9e032806300b215546538cb483d70ec483e8d2480b301644038173000e1c9c36b83bd076e07ac74390a718591c9e0f587cf00b2001c1d887270fda3acc26847ed820202dc0548063003a004421c84690a22077c0c9809919091c9e3e7800702022d3c39347e989fa10d422741eb8762016440386d7000e040405d80a903d61fa409d87ed169e10c23f6c02100220e4c841806700c61fb441a859102e6335a3f6c06302e6339a3f4c0590fd212e475947e98f9e1c9c3e781eb00b212446df87e90fda1ec43bb8d1883d742640f547279742001a0f5c00702721f3c02c87e90972001c09c87cf0fd20ec40d9836700b2124407486d7004200443f98dbf07261f8c80886eb0e4e386446e8f91081214743d484fd086a07aa70cc6450c92398c3f748dd87621f3c02c800702721fcc6df87e3004200441c988dd06ce12447c887a90f4e1d3c78f8e191f261fda70cc06900ca19742938e63091e21a421987e709fa113a6dfcda5000d36ee3528f211f2136960808b4e9b4313b40c94d858c3e18642474d298342323a690c54f0d4132fe1068584985b06846dd47cf80b20ec425d8e988d8b06846d445af834236820f5c74f089d01662d78007185a04ec36b83b700660eec074810100ce01940318059197e05e43e786c51a422d3c29385210fc61fdc3f3863d086a19ec27e844f0e9a1d7c26d84dd08060d440db90110dca1bac359873b074619340f5819b1cf1348e0d0819b1b09348636b83bd07763c5a68cc5070a8933260328069090e02ec05b8cc899c30ec405d80b700d201940108011090e0e3c664cfc7199214e2616c00719c232fc09e810100d201940318179090e348429090a7185a3462690c7e91d66127c3f94d1980c63212670c063000e32fc67290a70342325265fc3b1017602a465f8430900f1b5c0318ce1100e34a2670c00702020ec405d80a90042004468c480780d242141d880bb015201a40108011100e421a654c1b317e303a480848a58376404236bc8a517e20ec405d80a90dad22960038065114a2fc4031810102fa32fc7e248a597e22294034834719c232a477283c51dcd32a667088a500d2019c65483c5046e3b3268fc3eb1f8e0e3a68cd09b086133860b98bf0997f153416a4ca980d2019c11b8eca98c30f0c6304bf180d22fc47408ca9067639f2654c8a517e201a403382371ced329e0d08006992302dc054801d0022348c04b4bf18152004404c88a5000e068403480671b4a08ec6df41d5819a0752452c06300d2001c69588a519c20684648806300d202a4008809704be329c5f88d14994f018c0348065197e06cc074813920221b947fc80671a0602dc00e828b03d23f7c17b819120fd2fc60548011012e019c03480631a062fc41378cf1046234825f8c0a9002209c404b48a580d2018c4528d4302e705cc05b80a90aaa077a452c06300d20ec40108011114a112c226838f1a6d22960318069020222945f890a719212fc60318069185a067c66848a5892201a40328fc7090e148475988a5093e22ca46ec0210022144c1c7489b8c6211a2003c06900c6001c44d8d191c3232a4033806317e2329c6808d3d02da08e468f86031fd6425c25988dc97e3018c00e8011076a2fc46584e199a32226c03480631a5234aa654d08d1951351e143828b1a1d34960328063197a0ed46634d199a4a0f0c68c889b000e01a48428069211a388a692c069113634647768007211a386268cc89b00d24214003889b076e)))) (q (q (q (ReplayFast.packedGroup 6 0x18f42f185e50baa01644b186530d5e17a487340598bca178c46485d500b132fe19583dd1c06178c2f2850b199232fa73cc3dd1cf11d563aa87849c0719f419585e30baa0f7477290ed21e20f7486e85e30bca142c87b89f70caa19cc10782f3040a044c48181051c06170c38d89d8a1ef18f4863c205218d43b64f880910a1218f473c50dda1ee43b431e85e313f2142c86e50f78cfa18f42f185d513e2289450f85091f5143b6284867d1d313b9619585e50bc617541ee895d12aa14241ba90ed1dca258c5af8655092219cc17988e9020a114c87ac7530e920fe2879c5ab0ad22dda772c32b0bca17542f1895d12aa142477250f18a123a62877c3ed06c218da876c5e50bc625742ae89550baa317c4af85cd0f221de42db8172a1d71dc43d350e98922428a873cd732161270632489c0a1b3125450b4851888221423fec6650ff9413631e904ca1ab1104869c665025e12223abc7570de2053262fcc5f12c9434632986ae86570c6419550c98ca218ec2d98c348e8f142c4fa8961131a288451383750122156c1fe87470ef205cc2d985b5145a1c6c4f250b18cfa287c511855f0f46194c3c686af0bd21732633c9f713e2194c86486ae8fdb3c1433e850b0c7a01643df87410e961ea43f689f393e627c4564c64921a901664ae895500b2257a195c32b09d3142c564432b89d2280c1958c6709d20cac85850cd809a0272858c3dd1e0a19f44ab89eb13fe024431d8e78a11b191c2e0866aa11707742ab4e9986ea176431e87bf0f423a643a5877907fa09945e144e9865613a41ee8cc918ce32fa7d4c7a30f1a213a782c5d7211513a619584e918cf435c56bc02d0032319a427c55f0bd617322e8c5db0bb22552274c5d1219e0cac1ee8ad71e0a1a7c2748f650c5218cc16090e90c7a213c85883752199213e33e8a25144625744df8fa90c9e1d0450f87cb109e4232866c67d21a53c1656b832b0d0e43a433e863d07ba1efc3a5830d1ff2288c4fb896306ea02441fe4ad78ba2433c19583dd15ae1a7c2748f650c5218cc87490cd0cfa18f4512895d0c8e1d047d487cb143e3c143534ad7a19e0cac1ee88d715ae187430c90e9219b3b94858c63d13f243746b98f058bd2169a56bd0e90cfa18f456b4ee586ea157433e863d0f421de42e0817295af1efc4f8895d0e961fb604883fa8ba317443f68ac98a1a27aa3f6c50b0ba30f7419582451dca2b24782832b1dca2b243f68245219e0f742e849a5812239e24c6c9a50bbe17744c649a5934a178456b508b8bb617644c445d1999232fc31e85d1219a3a642f485592162422a780c62709e13b9e7808256997f18f465f4ee5805200ac7724cbf92c228844fa85e106ea02443df874b07f92b267738ac9005a319e1b18355197d2b261f681ff1ea90cae868830f0d0e2b24196832b18ce2afe28585070a1a2afa564c30f1592439a806c04d01312b2686883dd048a1a1c18784f91ff2142c62e8ac91ed314345634c5d8a1a2b12564c687061e13e47fc85070a1a2afc56490d90c822b0462e87910f563da43874c67811a143c80683ed0042319a45dc5b3117543a62ec85d713e1434618790d121cf0abc872c27904fa438e0268ba6a1c311047d850df8bb2175c56c4f2582e63c9443147558eaa114a789c6131e2543764f889f30bd635ca868d0d121b7103c7e283eca1b3143c78e50d1863209141ee8cc921a1435e20783eca1ab16cc33550d19e0a18f48688f0313ea0dd42ee90d38f7e1d2c1fc50d18c7a0abc510902d0ba101661ba8058a197177402c508b93e2288450f85d921153f3e7e784528ba3432c2e850cf86b6105c1f650cd9e7e432e2ec8f0313e143262f48d72a18f1704862c67d0aba175c861cf530ae535ce33e855d0bae35ca860c561217f198431b4f1d8d0e3c7273bce77090d42f6341865d0c6d15d67e98574a17718e431d8a22a173307c2ab50b781be01da85ac443005d31762eb8c5ca16704bc73150b18cc216c2857c657090942b63aa87849f8b0d8c1aa857e83ff07fc0f885809e030a4478047cd9f8a1f32855c445005d42a631886250909429e0e290a181ee064a7bcc67b1ef142763d4866a9d03191c7408790a1371ea433750998ac2423284bc4c10225423632a85a6a117157c79f5087805e0b24842c4450c6d420e3298c04a0ff18c4247500da01a301283ec44502623ec283dc631026203fa83bc13120eb111407f50538a32095281cc055042519b6082866ca0570064109500d8c321a827fec01f017209727fcc63f0d413fae08f82808f8f1f1c7c84fe7841616127e2c7ab0e1d3e9e3c487909f4b18e431e8a049f2706f40614f798e821ea43874f3f8cfa3de2797c67b0e823c4e3d48862902f001c40b4f11892612545574f0b8c8e3c9a784c7a90cd13c164ff8a031e0718ec74c4f01853a181a779c1f705320972776c0f1022d3a6633e85d70aba3de2739c67b0c8e31b25efcbdf0cdd271e323864b138d3946340867d13a5174633e85d09b2b124c24a89e6999319ec33e8a2e9803125424b891090ab143442a4bcb88360fb202cc5b300b12f1e7398e508def178437b4125837604925e1c5d71b2907b60438bc682cb05940f648b18c8622c25e0c29520711eb620387ac8987144c2614bbb839236825dbcb4f199115d62eb85748b3719742cd4b8381021a140428bc31ede) (ReplayFast.packedGroup 6 0x44e61508228951744e448c84a3151544e624e849512393c863238f209b77191c6dd4aed8a0a1512553cec31d5208cc6974925954e249489c8aec958b1764562516d847a08c467f516b9a663b8c11b8ec695f3199422282c50c6d2bbe57c916b15dd3e7e09790d3090e110c1d7412b825605e252ac6651f3d294652a8a5095f32aec57c8493160945ae24c8495155145a675b8e651a39459e165835880030184000516581e603d431b4bd997b23adc11d8d1c86cb110c1b251638b7623128b0c5290266123a526c66b0e1e29325ecc239048633fa3e6c7cd210124d618a8bd880430044010806300d20e541ed48ed926a126424e88ec926b25e425288f0924724d424c849d124524d654884a51269457e33085a8a2bb122c5f48484a2b718043574c31884e10bc618493b8aba173220dc41b127545561ba9154a2b3149c4645157840a255a6edcddb0f7145561b98a86a2a70dcc2e1843ea2a3157c2e74e798e8239e262ccf830691137e2e68c5909bd239633086370ace23928a7c61509b91d1e2ae85d70e8d1f1e32387c6a24f145c89345d58baa235a5e1c4b11ee5085602a82148e8f17043a3475586ea1d545e149af8bbe175c4d7514d8bea2324158860697132e243be493b811a24ea8a5c4b31ee545262ae85ce9dcb19f4772481b8f46157440d5147843616628a2cc590b991cf61f083f8878f184c39e83c68e7f1e1439f83c69e0b133c7c3498d9e0a2632862c63b218942b63f490ad0aed450e244848b083a14e28a0c04b022944fe1508daaa27b15fc89dc05504193c867c88f210d4d44e62508a92a26f02fc21851358936277a899c5e90a2e4342898c443217939ce31c8e72a25f110c31b4ddb8ebe137233ac4cf1bb50bc61788674a25b01547d6cfad071d1a963a087cb0d492c4633d867d1621106620c83eca2571ebc3c58598a253158488751278bd21aba3e8c6610fa1449636b91238542089a887c3a90dad43d62f190909efb178c2c04ac5886a0f84249836f21ea113a4cacf7d1f2126164c285e10bb226524c2cac50bb626122e8c5d1221e2582890c017005a0e3a88fc60d20991ff632087fc95f719f457d5057886a415a88dc5bb22352a9e5538924a23b125424c849d1239446e2e28a8ea233192c3248a4ea22f3dbc2424f3d8c9e1a9a553c49709362a9a577caef093e2a526cacaef094624e252aca55092628fa599cb331e7929363248a2a9287250c4f38a1b092628124a1c9431b2a127c4ed494393be12644fe4937949a126451c49259286249424989368fbf001c3ef4a578c8e192c3248a56a22b106420d90d0a22719fc33e8a0ea22318e45ef510f8bc227d2886c43921790b2616382c9005d442e3208687058e159431b4ae395c617642ed899095c726c42f08ae2a21344242ec85db131d44264d785e115c1440e21c9102a20f0a842d650f783ea083257dc67b0cfe2bea633c67f18cd2db6343802f058e2db2346c4b3162104760e9811c86c31244233405987de016432185110d1a01641b0843b220d0d8602c8511087613c40c183610c860f7446b85d50bca178c18c89f521ba258485d8cc921ed42be2f28f1c8df7178c2c343fd8d0e1bea1b0c3fd00b244247b783f106c242ba884c05908760ff4883d0cf215d44162598b5ea15f12cc85751038966118a880c2930c0d431e33185690c6d0ff61fe83eea067141c2808a089e4b18e46364c758c7231d24d2c491181125064a08f908df70b0445843fd8cfa016432183dd08761444278818311ae17542f285e307fa42ec4fb89630a1a43da346c8d70bc610a42578e8087fb440402c843b0a2213c432188d70632178c2f285d5030619f41ee83fd0d1a170437d80590c86144446b85e50bc60f7433e843b09e2060c2ea910107fa15744d286470962118c1b39032934b2554740895309223c9237dc3dd00b219f421d851109e2060c32188d70baa17942f1910107fa18e4863468d8c7217942ea867d13f226944b243fd8c7243c44f887a30d1a1d2437d83fca20314348804f258b7e3c92880c0590a22190c46b90dd0bc610a474084912192157418c85e50baa27e44aa89d90c8e16fc33487a90efe08142b94e818a2210ec2318fc706aa014c1c8484f8b723a0442750ff86aa435a87ec5e310bd43ee323864915bd43e62b282090b0143de3df80910df21d2c1fec3fd03560d9c0808468a1e327c4048895c95a714342838ad2a1db141c2868ad0a1cf141c2868ad4a1bb141c28689eea19314344f850b18a2210ec573c05500a211a256bc5e315ad2b0e57384ff158542362f18fc49fa314647e84fc59f8a0fc2819c5d720662252792c3711e493f464278fd1197d420e2ef87408e1b1c343c24ee59ea622523b7c76f0e713a6611385ac9cf31f2c65f4e0380aa0e4a65fc5eb0c9a1a92633c435209927ce1ba86128e8f0814793405980b20fba195c10512250c1e31486330b4d016619585d50d2a1a6c2f180590e8e0ca41838a03119219f44f589ff140226e4502850d21911fb63d4908c8e8f0cac2f2805912ae33244f5850d0122178c4ff863b13d6175473c40598656178c2f283dd197e232402c8746860f1a1c32990830d5e0fb4430836109e20c1c31b4059865632fc1ee850b0cfa232431e85e30bca175402c87410f521fb474c89f318cd1fb6285863d0fda42c202cc50b1192)) (q (ReplayFast.packedGroup 6 0x8fc11a8eb69b1f3a8411c8e9297630dc40b94b518c7a142c3a04b4d96a22ec40d08b4c96a3067c0cd8b509b0336040cf819b1b1d36066c081a11c8d36366c68d5c9bc7006403b4dd99ad6378c0ce8df69b1b37640ce8de89aff36340cd8d7e9c8b067c7224de59bf235bc0ce8de4a3ab08145115041808e43da0d4c1a9018538e6820814b027e38e28e9c027072131060fa8c408f7b03bc02987bc9a8b351426b8d40a3a3134c0c951cf83fa096a8e6d1cd0d9d3a0674084f4a39b1d6c25451cb86a2100c1ce51c9806201ba8b3c09111f1458e00a802b07214526016802b22cd307606f8c1c9e6b011c109820d0bce15fa14cc1cd1e6907de0fb8299044d445e73e8047015a3fca7b5c0451ed5432e022811495ff2bfc5788495160d42760729007879e01da3b7c58d074617ce3b785f291e7179447944f18a1e148c2784f89854208b2768c12f02fd263e47a917114a92626768898f0b7617042e2898b131225dc7a8c3a90cc2158487e8f5121e93b46453871b1da13d461c48b8d0b593b464bb85bd0b86262c8c989889327142c082845291eb159c1d585ac86c718c427884f506c610623abc75708a523c64c988f5092a23c26c8c9971342125c47c4993894612744c94cbf888a122a642c5010e8115ce31c850d1ef102e62ae87830f1a02e42b94bb79ea2445a26ecf8909b9206e31d881a8b2b16542c78ef495c32c2c2ee8ae0928307e411548cf83762fc2370c4091cb9042637286e1021122de06f8063039e0a92457c40306a20e6a456c40f013200641f64159837e05640ef433986721a8241ac3d901be20be2a4916e903b0364207809900320fca3fbc51119091fce2f28f628fdf0adc16842d5870a41ba05dc65710861fbc32e8661017602dc41a87f3096a0b5429c8fe906ce205c1c2881d219620ba3f9c01d0022205c258810f176d1fbe46782d50a2e1984322809700ca018c00e80110fe632fc3fb88ad0fde25040e888b68fef0b5428b865d115e1f8c3fb84950f8d22be457806500c6007400888b7822e05e2457c2d50cba074428b8645128222dc2dd87cd0bd622ba4a0c503092a250265fc0970fe602dc46780a900ca018c00e8011026e128c08a8ed08fe702dc4678657012e02a403280631166364465f87f3092e3b460ef8cc2997f01940318179067a05f2467c657108612443228f91102e1ec425f87770fa6025c41185031197074c2a248c785ea37ba462c65d00d2019444bc441112d230e2589048912f14bc2474885827604e467348578c66189417548058a2213ba04bc0971196001c38d888481734524101824504f1025e46188c50c92458c84e88c3118a02a4008878f012e17941578311117217a444b88c70abe17642e78245200d025e05c88c322c602a40338011100a225c04b831f10ae02446d448b98bca0abc30340b99186458c46286490cd61e9c78f878f112e233c46280bb017201a40338065118e17fc2af85eb197e17642e68ed10a2e0f8442b8fb1088222e2461d1c90b82230a8e4c06900ce16ac7a285e90f3e233a44dc89b0b09471e2f191c5870a217a8e1c5a5227132a609c8ca89277175c49d51498bae452244ac5d7112907b60e781ec9da7143c76950f98bce43e253bc67b14ed3fa62888fe8a38300f41dc834d0ade11341be5071810241c2841c63b21053f3e31e8fcea37f13fc3d0459b8a26166a8decf77022146ee21791b4a373178c8a651b780a60e3a7c6c0e311d535d62628d749b2717ec6c9452b8a5630120d3c501086a04142288f8d034d46d619183210185422e262908a9c2b3854697813b1c7146ce28c86a8a36301247d94d4382ca34ec6a18d4ea35f04c484751ad8262122c8c18488a35704c41755175a2e245d28d4c3ad0bee1b5a8d3c2a10c0d4696313862901fd319e2b183830afd221e2c385810ac60e3a3f5c4fd18cd1f863f5849f09461f823f5c7eb094a221a8d1c6650915168e2d1863694a3198c2d64937926e29428d0cfb30e6907fe0ff825ca33f17e412e519d97b609728cdc5651ef9466609480fea25f1994897508584fe0a04154825c9faf08340f78a549da714847914e9d9d5636e41328ed697bf17145ef4b15965e3f5c58a4a778d0219f453b4a6b8bc2176c5354db38cc242126d7c08901163d926cdcd9b1da636cc1328ea29b37366c13082691b5d366e6cd82631d392e3e5978b8f16490a461488258913b110444e5197874213ca8cacad707d9464e2f190fd225a424289bc0ab226d45b68b68606a2f701542bf511ba236125424c85bb15453f5e7eb86b904c62caa89ec1f104b53cbe31981f32279314e0e280f702692f6e0568bda94e300a46294a5f9e5e297c24c8a709e5f12548bd4dd18c723cba661ccc31bee32b409f8dd09c630abc1404cc3a322330c0a28e30a32304e409d8ce4a31f0abc8c6c27922ff0a6c12e5177a2ee258a5c7c217171d24de49b849f22fd462e0e68178a31329548c3c29f04513f8e7f184190909461615185fea30710741d74d43876a350a8c0c41909e945fe51a8a39092a28fa8b9d1730c0d45f633191710c6d45a62dd8ab49ccb45a46778e651d2545ee24f8a5aa2f3073c243517793aa092451651758cca4212636c63914ae31b28b8c2c322e13e5683e8f95116145b605680af0bfd45a68b69168a2e710542185171858a00ba8b7c4130861) (ReplayFast.packedGroup 6 0x8c04580890e0a352c66288dd026a390c31a862911ce121428c84bb1199331604682dd1a591c1667888070e0a1ce605980b1011a008c04580890e72237409a8e430c6a13dc45f4739811a022433182dd05d2294431884f70ce622fa382c3510806162405980b101160094044866107461ce43828cc511ba18cc74c4cc5859a0ba46be8ccb09ae34221f4c80707d23312659c45f07250fa60468cc106a20224659840909ae021c64185891a2a0fa41f283f51a22351465e4d15881242543a24d118caa023466080871906009c00983f5197a0e4426383949a1f02d405890650a7133c66788e6f11c602340458d111a5a17d42e58d3499e317d405980251fb216aa646cc8d19d609a46874cd1916a236404680270026227c1ca837507c234e2403ccf1100e33442fa8d1499a333444714d37816602c4045808905b6237268ac08b1a2a02346a08d490b96238a668c08d1a8223646688429113e351444783711a6d201e32a867320ce1954059808b004a022411385ad0c66201c30251ed8b6e23626a2c0270026227c1ca83e10e4622fa668c8d9016a02c4013801319a214e4391889f072a22d41ba8d3699a30224668808d1a8a22fc8e6c44109ed340e6a4858f1a0533c60598013004a08a46818235042633c28e1c08b1a2a02346a08d490b96238c84c88daa2af00b401582ca9ff317947fc5107821604a425a817c9ffb19f42ec850d0e81061e13f82811ffa061a850c6830d413f9e2f3838b1fcd417613f80d70131416e2978b9c8f9f141c3a0426f84de3fb2389c7cf1409186e34b861b07420224061441f883e1c4a5b7c319063e1eca5a6c4d7142122a60f791c28f9f0dd44fb42d39152316c19e82d288472efc2d4412181d20482169c8a90c82190c169844d084610a41c68c6488471244211810116de05e409782d30f9e2d3431f86431286080c2268491084604045b7817900ca22a430c86990d2a187c57f91f7025a1214209811f04f20a0406c9026969b190431f8b4d092a2ebe511820512c52d3632089cb942a08144ad47cf884604042488b6f02f222a4320812f0f9e083c60147cf85a6113445487cf0c82190c2148c65180626e602a8baf07251f3e2118b6f0c7e190c4a189b9092204040bc8aff0302019430c86990d2a187c096848513962d34850852d023e1f3c13e49cb892247ea4dcc2d31152113431f864323ee250a169c491084604045b7817905a6190c09789b885a71244454842302022dbc0bc905b0236186431f86430c3e2814242864b0a2e19ac3d387150c8618fc502864b04aa0b4c50382b70632272a82dd05b1152190c82e89fd17c614f463c505d8922108c0808b6f08fe05e282dc491084604045b781790d2e155c29d847f16de108c09b88a917c62d146358033019a0eec7f5d1cd00dd2dbe4548be3084622a45b7815d18b52dbe45484910c32187c24583cf00862dba7edc641008e084c0f8820f0d321a54021848d04f93006398875896df06845b74423915230040a38be3092230044548fdb093a2bd4251905b0c821a643218695220e2de45cf80db00f641748fe8bb923da108c0608feb0c86455a8fec64313f9441e4548c0102922d1282ecb9f18053f6e08291069803300431f89109803416c45484910c7e190c4828c010fa6242422684991fb62404489905d0a2e0952494c3711251417630c861f23ee121213ac275115d3f6e34b899b20ba0a8c8f68f8c8ae33f6c2b844238846030a8fdc3db23f3036462351f787923192772c5d71dc93c4629a8c0495432a847888a8ca3eb02e44bc51f3814e02d421851f180922dfa8f7c6410c862dfa8f6c6190c3e070c0df84888847149421151078c7e190c502505b8c86208257fc6210d3222aa57ac6190c3e416a455cdaf0b9122a624888a90b6e17042e18af515fe186430e83a90b4e187c2428421091607342d685f9085a22aa57fc63f14512bd631f89e695e317e47c648b38bf2181a454c4911152190431f88b30932288a459c6410c7e288c2dd88b315ea0ea45784af58c822782459c64113c2187c30c8491090a122c0e6861d085a104c459910715e3190431f864308522bfa459c0650c82187430c88ab018616b446a48ab80ca190c06181a9025e2082454c6410c3a186431f86430c3e22cc4558af3115216ec2e28af1151a47b48f748b38c3a186431f86430c3e16dc2e085c315ea22cc45a8a93075247be24585a7090a073421085f9085a030a8f6c6410c862a341d48af089bf17641f084ff09bd47ae24784890962394a8a3c651228d43462f190d10c0d3e267c480090c0d47a60788bbaa3cf0a7c6d54f09985a13ba309c6131e114796129830aa20f441c2d34ba3802e2e8a8f1c2e3044d391e7238f72a2eb45d423785aaa2eb0a7c16d8daa9e8f179c2c04f13a2ea00ba361c64b0b761fbc361870e9d770dbc28485dd0b7e3c4a3f7c21b0fdd33de74b8f4719ed3a5e74b823704663a9274bce97047a3aea8f0c4390cca04bc24551df8c861a1428886a0a1a30ac486851dd8a3242028edc69b0d3e09f23dec4391ee61ef42314f6788723d9a5c4c4fd086a15741ba817307c22e228eccb4f0a2612bc723c05308c5391615b82fa9aff391c7228d7ea3af012c04e4ea181160a747c64e47834235fa6bcc1a1033635e26f4c29d04b9363e6c78eab1dc608c47634d8f9b1e))) (q (q (ReplayFast.packedGroup 6 0x29c00d87e509c6233401382b5117e0fe40ef87f50e4622d424b847d03a60fea23ec7230046004c08a43fb820a37da1fcc08d011211b423784f6856b138c47184e3004e1fd43f288cd03a602c405381df056a0f8444f42b5811a021c01180130112392c08786b4804f02d43f280270e4602c415a8b6f0a710ad627183f900360ea446f88e30792009c21c84c90fca1c8c45f889f07c20ad434f869b0c8623347b383fb1b5e18cc2bf91ec87f702340118025011221cc16585c903163d2c73590bd0a32239a1fcc7e523e50ad601387e5056a006a1c9c3851d990ad60538bab07923b32013c4e30fca006c45a8807056a238c4668503004e008c0098025113e17645ce85e90726395446f84bf20aa157c45f83e10b9a1e543a583f906ce0dd430088d90afe18c47a590d3063217221c9c89f119a0e4c82a88be8727140c562876a856b138c40388e30cfa1a0c3f288cd116a140c31e81370036009c01285170726237c23e847920aa11fc2af88bf086a222c44f83e10bb221d426d858b0b1e17b42f787630eca1e243a482b507f61a542f18c1887f7009c04680890c0e3ccc79d83f907f60dd446c8587208639646828e37018e41c2445c4e320aa22fc47188df0abe145c2f4889f10eb0f842ec914509b50e4e3f2801b0726029c87e880d87922eaa1c9c4e311c61f94466801b101a236445a808d004e004c045846f0752223c1c9849306e63c3476c85cb1e0d20362fa880789c61f940468089100e203428b91cc901b138c471801b0fca2032435c685016a02c40468089232d203646688e70cf622d4281863d113e176440683a91cf2237a406c0a71755201e47188cd11ce22d431e88bf0a3210d4796889e89c7006c013802300260094271871b1ca9181611d82431c09138e40380b3014e008c009802520ce390c3388077044e1e6c30284b3067604542718821041a1c1464f823f1945201e1d4801a8fcb4194423476f861a36ba3b5c3a9111d1d6631d8d7281d702441ff401b81d6006c42347398fca375a0d4cd871c7e067c6f3401ba0ce1ecc00d80b1016a029c05990670352004c045802501120c6446e86290ce60cec271820d0e0b08ec12182411d21138e04380130116009413b84e304251bce5fb88ae899f21ac12488bc81d703ac83388468743067c6c44303804a205410640eb81d60e84181802516ee133a181c3a101d60c0c009808b004a02242f187b3066e3d9430dc20d0c661602181c3a10c36022c04487b306320c2c19d83030c5219cc46f43a18c360e8233acd831bc1186e053801300ee3fcc33a884687431ecc18c83a089c7021c04585e709c50e8630d80eb016a02cc05880870116022446e9185060618a48e188df074219cc19e8239191e333c0ce8cda8c3703ac0598025044e133e05980b10116022473084cf0cb6237228fcc8d0a3e32241308c8e8a3f098c1328cec894f178c3034303816602d42ff8025045e340c2c883a081d703ac18184a689c70c3c13e44a7894e23642db88df016a02cc058801b014e022c04481a90b5617d446e84cf8c523922253c0a700261c6c03b43e990ea23044508dd510190c0e07583030cb2029c00980771fe6133c178430381d623640538013011600947f988e30626205417688730422202c10282491d3503ae075830307d2419c46f43e981d616dc83388d8831b3a3c67440eb8606201c1f480eb0742164446f84a7031a3e1a253c0b3016a17fa1d0c0b3016a17fc0598025045e0234682808b074103ae0598025045e023404580eb094e34141d0c3a11a1a163446d44a78b22237c851818d8b220234013801301161c6c259888b07260ed46898d391a7e0a2c20183510b961dba075c0eb0b22235446f871b0b86222a075c0b3004a08bc0448ccb0162008c2538cb7026a06340758ca102a633fa0c6c0b3004a08bc2538cb70b920bdc0448ccb011a34143568d0909ae06e40c644a78166009411786a309c61ab4684418d811a34141a884030112332c0138013031a129c37944e38112332c0db808d1a0a0d4420180270026135c28f876b094f2fdc1cd83b1076a0e4468043e98cba18a405980b10116022446e43a199f6172c6864303816602c4045808919e20c0c314866311b90c0e1d087050606046c83f80b3004a16b48f185ad19e234dc3398cf107421c1446c88e7117e170c4478429119a146469843a1811a02248e68cf1094e0fa43918685016a02cc058801b014e023404483a10c361a7c2718661016602c404580890e7218cc46e8daf20ce205446c88b5113e238c439880b06ea09246894739816600942d691e30c6d129e04680890a1e13d431386310c6a16b469b84290ce623642e1888e87d31c8c013801307290c0e2c4880707d2129c382872309a6023466083510806021c641802700260e8c3998395032a0c0c65e4705894e33c405a80b10a72343c33087050a9232e2382c439095e122a253ccf1100e02d40588087004e004c044847b08e21c1429c8d0f0a7622fc39c8cb90896118c7b98391122a0ec479b84a7192a334c67244a7811a129c3ac8731115e34b265cc8b511b2201c0138013072a227c1ed8375111e0ee469d47398a2633444714705816a029c013801301121c8c769839507b610c21f4ccf1011a022c04483e9199a345c65c8d1b09ae1ce21f4c3e919e21ce405980b1011a) (ReplayFast.packedGroup 6 0x1c9a1cec10513f503fe07f8db51b3a09846d8435f9c2a0d7c6e6814919750d7e0a1813d19490a9671c88b4852712d47b9424f8c4a189c7a7423584923912117c2a3206d07ae078819281ff03fc76a82651d4903fe13482631d3d03461a7902e800300046408aeb1915033e0fc8228800335bc06780011ae2006c03180d1049e03fc6b0412580923fca067c0011ae235bc00d806301a20a8406f80c3045e00066b780010b1216346b380df192900066b781eb0002357406f801b00c603444928d61052a10940614001800220dc0f581251ace102c6b78fab1aca0ed41a6839d0e76037c030801b192e356406890451abe0a3411a8c8f0dbe033c65c8d60846b35bc0048e4d158900060928d6f0bd2006c03180010b5608d402381ef005e159c36b42358bd204942d58d6f03d6037c00d80d119722b120f5c125196e037c5f08d6317ce121a092c4111ade006c0318001024a358411c823f1aba356c02381ef005e0d4c1af8f34824b35bc00d80d101ba2efc6ae83cf046903fe0728ccc800300ac5e38d6701fe355c00084010812100c6b68d6909da0fca000c1251ada07ac000424f924a35720f5c24f1aba0a540f5424f853e04946b68001854a0a4c6aa801d004603443d284131ab2030c0d980df190204fc0928d6d01fe355c5e38d670526355412780e71fca000404283b71ad2359427683ea854b007401180d1018a0a92092c0291516357414f8cbd1516357414f82931aaa06ec07f8d57049e039c09286dd0106357c1848ef2824b00a40928589045108be20a8d7081ff03fc66241eb924a3582092cbc71ace0a4c6aa80e7003a008c06880c50186104c2078d6d024a35a207fc02901fe08bc06781eb1ac108be0c180ff045e00a446c88de845f2f1c6b382930052102c6b882a10b4608ba07fc0ff1add237e1498d55010206dc073824f0db903fe0c18bc70526007401180d101fe0a8446f84011262030a46fc293178e060c07f82a111d635540db808100ba093c36a8f5711be1ed207fd1a5060e169c31880fe978f00546468bc7216e3202646c3cf19022f1e5e38c8b991635825e3c295004603442f848df805232f246cc2cd0455168e16290748527168c46c8d610526357446f8bc71901236664685a3015a005446c45a38b4633166ae8a8b924a2bac6b048eb803a008c06880c511d5168e54585a29263039406f8cc48b4700a4113424f849e0a0c01482271262093a147c59d0b45093e6ae801d051e35c40688415049d333614b88ea998303340a5806e996f1d8c6b14be197c235846b780df09b208fc6ad4be18826037c0688d6f00362efc6ae8235846a08e46ad848d1ac12f1e11d8d6e81a32f1c6ae80ab01a2320464b8d591ade33046b082351ac6356c3b184d917c235ac6668d550e6e3d5c0a08cb6999b35bc0688c81178e35741d883cf07aa359c6b28591073d33066b78bc704723572068cd6f178e08ec6ae40cf81a2033c6ac8c97190132de0d781cb038e35548119010978f02ac05e8cb71aaa33345e38227002e236646c8ff2978f2f1c65bccc1196e3332660c0bd044e005c0558ccd00ee0f3c05e822703de356c6678d6f047e3302667c0bd044e07ec36b822c996f333c111811b1ade32dc6b0823f1ab6011c10985611f563cd2667c0ab017a08a411680171fe60bb46b14ccd9ade320405e82411ab6358c16d8e7c9997072c8bc4cc59902090c6b04cc18c06358265ec2cd044d32e62128bbe996f35541498229196e037403b83b11fe604dc64b8d591ade0b347d5909d0c0635946b38d71069a048c7ac900e996f35546b180491aca162464b8d5901ba35bc16687631ad60efc0a082ed00f60f3c6b381231eb20e7a64bcd631ade1ac46ad823f068e358220fc2a1083d32561e78de31e651ba60b88c1c8443088437487b4991f06cc5e34c8d9902322e1218d6e990707f412e424f850e0a2c6b0824f1abd2f661ac901e978f358c1708d5495d70cec6b14ac59ab608fc6b04a8b85c2358a498c2db1ac5249611c8d6e922b13b47b748e78d5a461246fcd6f046a356c5f08d6291b305746b148d59e22030a466c92515164474252849f126123062ef85dd132122fe21c91ea917b12742518aea88e735fc6e3446d88e611b431b48b59d0633740a18e2c9143050c0a4814b1b91227e4788d90911f04cc445c665091121d6474810512ad21ce37f909e90e30d348074807900e315a435c045022d21761698c56824706cc0914093818e024a41cc053022d20ce0258116900f0b4c5c247f5967e0b4c58b47e58786316a362c6c51d563b1c1198d328d8b1b1411d823519dd1b16749824119fd0c2e0e3830a8c37154c3e1460597b245aa272c1c909ca3f322d7c6050f2a16bc64b86c5046e186a2d7c7e50476090c2d747e59a5208e40d08c8a8f2b2f1c73f8ce68edf3cbc107476b8a7221ac061476382ea3072302ce130c0a32c411b8e0a81f703ec0c8461b834236d2302c605047232820c6ccf70c361c140c646b5889a0ecc48c461b99ee08fc120823519f918062ee897688fb012403b402780260094013401b902a11f400d8013004a083487a88388bdf004c012861b0edd006e2dd801a8bdb10e485f44e3879215fa23ec01b0b8220ca1fdc249011a021c0458089012236b46bd83e1031621c21fccd231bb10ad6285885c804f083487a401b8162)) (q (ReplayFast.packedGroup 6 0x31d402883611405093645c8961043a419c5168639030a332412642b9830a33240628a210bc6161c126c36710aa27d210fd0fd21ea1584331805511722e342d4421d818a28842f1821d21ea1584303901d22bd08764e180c51442178c513821b043a28b43038f890e3627942de81d914323b1c1798347121e074c73d421d818a28844e1821b030a28bc32781d91432178c65c883b107e16ec361866b13a61ea43d3830d0e9e3c7c38a8f9b23660b44167851b141e185415c82bb23be280c4fa849508a2113c0828bf1007e0da435d4185818a288441e88412372289c0c290d1063e28b44e186490b7619ac3d3871506321fbc4e941858bf617f4420883d018a28848dc85e303b228648da80ab056606145168e43121e419c7c481d31f1a037c3ca4185908220f40628a212372289c21689e5196e3e743d387150c92210441e80c5144246e45138319063e274c3f789c2818b32e431d80c5196e279438d8a2d13ea177410e81850e821ea410f85f51592289a10fccb90c7627d42ee821d030a1ee438e831f20b60c644e18a0f15be274a10ec0c5196e279438d8a2d13ea177431d8cb919921d043d48a2f0e1e031465b89e50e36170451640c583b2286465c8cd1030a087428b80c512c2420c3b9853e818b33440c2873f145a32e40628cbb1386192c667421d99a2061439f8a2d19720c7c46489c3144e192c2d98ccc830b0c6472840c584be22e439f8a2d19a20c7c4e1864b0cba3c440ec8a19197220ec41e88410bd217d48da8a27018a156c2d988bb0f521ebc3d8871f0f161ddc2cc85970a82087c10e84090632274c3cb82b7030a093417d4cd18e7e28b465c8cc9145e191c667c5c1199b31d42ee89f49977076450c81d103a6413c176890e8e7f32e439f8b5f0ce20bcc48781d91432074c38d84b313ca280c0368cba8e7f289c2ad871b1c86279448785bd00da1cfc4fa4c058a663012545c5e5055e2a2c718473f97620dc439f4cb783b2286424f84a1196e28b2150c6552132398484882a11cf933160c184f4997b04341c3846699770dcc0828756997307642838a18996f390c4874cb38446080264bc5010316376a4f9c50913e52f961d48661087212125e2c6391ef12cce7f490ff1e5119b6320905e845f1054117454796663fda0edc63b0b6a156c2ee8f53176107660ec90651459076621489e5192e332451781db09f2144c2878a0313ea283c24c836f1d7610d4510904d211a174415781d883b710a44f285470b8a076a2a3c42913ca151c24884a5178a155a0edc1db192e28bc664866d0c72218c3d58be4992f20f44208c95884e46ea5f2c9f50a1a1e842e885dd1ec21904510466d885227942f185e5144227d44b0866d0a8e19748ad4bc583ba243a336ccc90c7232522dcc513211508663218ffa83b317940ec8a2f0432218c3d4874f13ea19b43f48c23141d086641e88410852181c4f2842f084e16e406185f9144d076e343868517ca08644e9818b141d07660ec8a030a26151c0ed8c7c83b307644fa866d86de10a44f241d9945e191c5e281bd03b23b4c487866d141d2f162858a2f0c8e151c7c887a90e9e1fa42298a0f020a143c814890e8a8f14a42a38521141d151e4208427107a2f1408f89f5085227942a38a0306de32cc8328a2d192e145c3f4874d1e3e149c517902d21012f164fa8547140610a483289610a4e27941b78a2d0c72332442a45478c8615242a385210a522d3c21c846306ce419451689f5141e444c65985490a8e18e464b81eb10aa258485789d303162f147b04cb3885227944fa85490a8e41945168639192e126450185210a522d3c21c86432226283c0f5846306ce21544b090af13a6062c10c8f60992f149c66485e3144218ec2f2896113ea10a44f28c9586e22152648c6610915323e0b7807a991b157c2f58598991718ec31e8a8c8caf18fc32b90ee990303e41654c358bc21f3a126c083049930062aa87c297cf014c6594be1a1fe308a599cb330aad2f7e8ab835c978f122c077915c977f014c22f91bc960b117c0894afd85d60a7c0674aeb9cea38d409f8cfe95bf062c3cb41f983f244e256ac64b159f18e461a4ac58a5e435236bc12f1f5e1b5c8b88fd6957717ac8a84a8b841e084c2f28b4894df0f5c1c64a4b8a0a14fa506c633058a0b0c425906e929b168c2b58f811b1524c67cd87cb0e3e1d848a782fc925b06440cb81c909dd034620380d0924b27641ba89da91d7035404d48df881214f41cd8c0109511476202853d0a3903d607a90b491970c442f291de8d1b3c24369461b81e206f40c943fd8a220ff434688cb0c360f842598afc8c370ff42888513096612d425888df1ebe186a46fc3ef160a25340e98abb1922307467148cb89662b92346c68d07fb28bc1fe89f907c2144450943fd87fa12c44f443fd8a222bec22d851309f21a6c24888df15aa0ff42eb8adb21fa23ac87d86690f621ddc25a88cb12590ff622d84f909220ff456d85bf092244421fec511159e18e427c869b11d61efc63a87670c1a192c87d84e1149615840c583fd14dd23ae2dc857f0ac22b7a46fc51115f612442ec863909f22f7a36dc4bf0db5236624a8c74916b05ac44c481b861213aa3d2c0471f651c9e2eb881a8c1f282c4ac860f14191b7e1ba81728c23184479345678ace0eac2d346d780a2011c0be45a38056) (ReplayFast.packedGroup 6 0x8631a8a0e803f205c21480211a62231421480bb1186007c214851480431f4c01084290176025c09b82f511860c4c03188111046069c4144063918610a446283431a89008621480bb016e02a400e8011004204dc461906a804310a405d88c30fae1f4a00fc01f0852286200fc06900ca0084731801f003a0044088806700c60bd45d08ca51c0e08ec70b401f803a00440888d2317420cec00f8ca2804310a40108665053e0c7c1a1c0a9016e077c28b8097208e12444218ba107a2140c1a143d1803a004408887e303a639c21a1cf4d1f1e1f4a14fc06700ca0bb414f8d24804310a40108d31085200740088111015202dc0ef82f51bde1f4a010c51708520f440328063003a004418c84dd097e2bd43eb811702f20d0c01047d780ca12fc5c744dd918a02dc05481df118e1f8c3ed87d709ba1f9a463c01d002204444634d4580d20194870402180421a8200fc011003e35241064ca380ce018c6a28d4b194208c46514d4b846608f47024d4986220f44008801f187e41826a2c06700c637ec64f82371bf935067028ca3046637f269fc6430a26428269dc0671b963822010c5e300411e1e28887869a7317645674d378cfe46fa698c0bb00d2019425f90471cc534b604f806e9a532ed442042b98bba0ae2692c06900ca12fc8d14a1989622862691c06900ce019414f8fb09a0f156c8954b07847a341a2bac2030ae916b62d68b070b862aca2d6c5bd0b6e2aba183c6330c5218bc31a85ad227e0c1a68dcaad114625f268bc29b13c9342e15b89bc8cb33e2410d8d0a83b319640ec4d158c821a1c88590869a2713247cc4d118c86459422c83609a1f15940f785809a1b22547e9893a9a13011403b47398a9a45ba0d4c1a90e7134160448f92835306a40d0819b1aed340e6dc8d0183423a1267ec6990691049e0238127216d33ee2f3827c99db144c235459fa25e3c4a093cfab03de167c67d8ced03de011c0318e4d0452049c10980b31e623cd267dc3d91f5607bc1e78cf7a11e3cd2678c9d308cd0df6226803f06f933be36d8443215533b602382130ac23cd22cfc0471fe602b481f8fab03de167c2ce8f348b3f167c88b80471fe602b4676903e8b3f011c7f980ad207e3eac0f7859f1e6933b60f78d25042533a66dc81a11c2d3396026821294f319ec3408a7882db05b45824ce381163b2a619cc331e9530b610289649793110424441db8cf6076a5d8c50b1ed12c2e0e58134849723cc12588ae935f179c5e490f9109513ae2758c2d09ca11922d4c6290c6616a24d3c9af134e176c58544978b6a156c5d841a783a6125c0d3476199c61d8489a89fc99c7240448484931209273633f868113991d86250849713b518560cb8fcd214e03f401580bf075e123a215c63b1dc90bf638f876105fa18542154cdd83923f32435c439096a118c41e8cdd1ecd03ce25f812f02f621ac014844501e61b6c8c44cdd86a6460a66dc439052612d441e89d306a6118a669c4b1022533462dd85c513c5333e00991d2999b19242dd866a997b12447b988cc9977157c8a34cb98a3224c265bc529111d326611285f922bd05060a08c98991b3eac7684bc9979215fa195c32b140d31ee08986b9021d31ce0158019022d312e319907a971f004400e8063171d21ae097817b10d63b42619d183211d309634c869321ea15841c1916506c12f26798820b0b0d1376285818b086a13743cb4931831614044984b15816645c458a4b8f822e05f25c6c08109ae10140524b339eee20e258ac6651fe90e761ce8906880f101c36e4adf9222041450249f3895e27cc5a7463d96a21dcc31e836f09263f3c2a281a110a528be6fc88851c6528b63198afc944f03ec7c28190944311042978e190cba30a42444a1981764122507c6290915280e1e98f3b211d21a643489f588e230a479149f39da6148485c49e58c52188431786351905274e085810d005d270e2888b3292c317744f9422f81c608ba487c64d19191b6e33086da8247050409145ed8c8617b2382c7051d2d23d611b903c91e7100c83948b5899232f22b3c6610acd22767f78b1490e305447b54841818e472241fc2af11e520f625a91e09077198447a4805827a233a3f7c4b11f3115062f285408f2b1444794477b87b222d23aac65d1e211ae621c91d8899f071479c441b8382038c34282a308360f44117801b18e602245e486831e6e31ec26b8687067e312c34980870d1e3a8413e86b9099e30ca3a7c5e5231d1cfe0f8919c8c2f18f430b46f18a121d5235dcf452299193e09e91908c4f1a1c5c746138d0a22722a0c3111c6114fe33291608a3713f482b44cb8586431a228c20f042607c48ed444f8c7228421b4c439100a064a1b0c0511f2d0bc60b4889885a30cdc35042cf876a21c214fc6271c7908b614f822c85770d4c61242b98a0a0dd424a8612849b140c88f88d8843f14bc2888e1f219e3ca20ecc4cb05e1061632887ee818b076450c8cb9018a28b40c289e5196e390c3cd890f0966074c0368a03020a0534378877b0a890616062871b145903160628a21043e061410e85e903b2286451785e3082a3c8424a8a03238a461210fc1d91432279424f821d0bd206147908a2e843b061451780c51442087410f8a270c9a076450c8cc9197220f442088b920ce258451686390b760ae4538824d20de17443188f3111b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c423c85a68b3b1ae443742e78b4a1674648813305ce184c404487d8262043a43cc6670b8a170455044fb8c8e13ec28c899490ef1ae4257886f87224292433c36108d121864f485bf144921462908850909b0dfc30b484b84462942421c67b1f451fb633d867d16191fae18e80c28fcf0ea441e47e38886165a3c0c0f102210bf616485ec84ab46cc28c818b05fa1f2a034c639002226d43f387ed04aa27244f087811196060c03487710f711e064ee8639002232e43f185dd14fd09563f387ed0f021fac2a385170b8209523f5c7eb0a2627ca3f5ca991262145c2a347818a2629843f589f30f0120a61b38811895e42922a3c51308722d3c25785468fdb1f9c40889e10fda208e286850b14f51fb631c87ed2096205e2eb80c49023298452d850b0fd729642ee85c117891f9e00789e88f2f10ec74046a98d36181a05cc5d70171060e78f871d0d52145c3cb81830fed1f8e0c5850110dd1d66285850115110c0613e81f519c9045631d8db6801f003c08a82b78966428a08ac9e70632278408a831f0fc61d644f08639001e00443f389c913be141c3dc871d136a0adc4a989dd08761444062855d04923cfc18083dd19891f9e00788cb13b91f8e18f89c90c7200440c5850110de26d23efc0e305c90bee82882fa8fb7045454085d915591f5e2838ace8fa716ec555479d8872165a3c8c5010a1a29f23c4c50714711e062808a5c8ee314342838a7e8ed70c7c08183d08ecb45241c8475f83ea40e23acc59b001f0c64007474d85661c9e3aa83d08e1b035c04d4007800e3442381c00719c51b5e0038d048b3f001c2cf46bf800e33c232fc00719dd195e0038d148ca3001c66d4361800e0d8230bc00713a518360038c248c03001c4d745d3800e2c522e6c0070dad08be003822e8b33001c50640f5800e03d22cbc00711c9162e003898e8ae3001c38144e1800e2f6226fc00711a91376003917c89b7001c79844b7800e1daa21ec007210d10de00391b8886b001c57843d1800e46d21bbc0071f190dd60038d9286db001c49a436b800e3e521a1c00718610be6003917085cb001c62c42c9800e0b2215fc00716d90af6003884a8573001c43342b1800e409a14fc0071781047e003811e84cf001c6344247800e2f5210ec0070561071e0038f828187001c061402f800e00ba0b9c0070879041e0038f1a8177041448040b786ea245a007c00f016e194c602863f0d061104297905b119202ec27b8861219e0fb432b8e1f091e00ac26082e5161502ee0e381910892289a05bc0071392003c6458011016e22045468a7b1526177428687a3152214bc3aa905b236a23242f482b3151e041c39385b30d361a7c12491f4816f003c285817313c214bc4648011191604543d087ab016e322c00f8ab70b5a3b9205bc011016e02ec88d8ad4816f22ec54180b7154505ce00785230a1e232408341158bba175c54241078cba21a451040bb892223345628936816f1704054c50906ea0ae4305860d0e1a05ca04bc49d015101a62ef8600801f27644ed800f13c201a44ee83750a12041c04b90671479025e21a8011012e2ac42fa821c812f156c15b865121d2185a034ca5d020e2992007cc8b012e29ec53e843515022964008800f1192145c54285d7192d003e543843509fa2a0443c887700222a0c2ad85b30c922a142eb90c51dca1efc3dc824700d202ec020836d0ece1dc415f82bd0bd2003c27085970e7622ba04bcc8b012e0d0c08a85f5063e02dc54e8a89146e142415b88b9114625ea05bc00706420c8c18f84ff016e2a444408a35056e1d548da8f83114625e42f2831101b215045a5827c816f13fc46485170bea10d405b8ab707c2136c3b288b90f1a0be205bc5c1063e196c05b8a3d0c960ae414f4115800e0d0c08a888315122a7c54d85b30c920ae464a8a96822b0d0c64584ff04ce2a445498a8f0b66192408a831f146a0adc45188b912f10456548855d07c221f443f85dd0bd2069c49d836b06ee1e443bc87812002165c2cc81e3022a10dc007873b073610240c584de822b004408a4267802210d41e88ab71566157425b84dd0bd2162c18f88b9147e260415b8fa704cd13762ae83e1002224ec3c8831f147e0adc3288788896f157421a83750022225405b877d0c8a197c35f82b7147d0f462e0843507a2197405b43d186ea17740088ab10ab619242b882b7063e28f21a1cc8b15322a3427f8aad06862aac2fa831f14760adc45c8d1a86870f842ec8435155e00442af8649068617a418f8a3b056e1e743c685d3049222e44be434387c2176400885cd0f220c7c3c482b714750be61338980853f456455241a787c2343204bca6114ce297452d83750a12177453283e10fd6025c3ac41158f120adc18f8a34820f0f8427f8375086a428c24887e90ea61d343c6875f127644cc26d40bb8aba00440348f2b0bd20be439340b787c20dd45c491271a19025e2f480968153258484d40979336297a034c01111b2266c53f406786220d22032c51111ad004633d80110cfa2ae2031c09d104e012c234401f95264554557401d896a3f1a008c3190d0219f4532400780c6007c25c80070022222438d801e8023004400f8063020e162438d80648023019c008801f1c86007425b811500c612e45d08d3a80cf007c721871b0fbd0196003801f05de2132031ceb3003d) (ReplayFast.packedGroup 6 0x22ce461897d21ea43f402a85e3024e22ca461d19312f922ce87c88b310760e3a459d01d1166089a152c2a504f10cc6252849912650b9e320857b05cd035e06b894a824f0c7c093432f86621d5419788c2935f111427b437787060dda428cc23219e21424cac67b0cfa2c3a4bdc21d0aad231e32489ac88ab12d460443778ac20e2c4634127824e10a41bb812708aa178c4bd899492c3185c6ba4867802a0e2c4b08c670c82006c2bf86310c561894433499598ce144c21c84af169e1ae4435898989ee043a4bdc427085e006c2b08c99018610e42578cb68a7f19f43a08ffd0bb62622296c42f084e2fea22ac12708aa04cc217801b084e030c1bb85e305562d4c303445586ee049c22a86650bc6109c1ab852d0a923ec41d78f3b1ee111562b08c990cca26bc2f1801b085e0d5c22a80c3075614fa490cecd096214444908488927f073c29c4935845244e4880412792f6049a490c1cf2285159e2ec80c48a5b178c1ab858b091641bc1a9845489ef19948d644558bc641bc5e7858085cf115431b42e588320162152d00d04f9049e093856705ce0b94152836305ba0ddc490858b06ee178c49d8b5b0036319c837838b09bb0be445842a586ee049c2b3892105ce0b9415288790bc624ec26e84f705d214b453886c48a5b0ddc2b286250c6618ac2f1864100362584270893e89ef178c837858107163cbc538810f06d7199421c8464854b178c49d836305490b961bb85e30ace049c26e8667119a0dac17243639ebe1f0a172c87905ca448489d8377024e159c49082e7126a178c49d82e90d890b961bb81270ace248417389350bc60d5c49d86410afe158c2b2918706260c7461486250cce23345a08fe305ca1454168860485cb006c1b184f70d3e14b43e182e4926b178c49d811306bd0b9e1bb85e30ace24ec09384dd0cce124426882e706d70cec8168f2085cf19941bb85e318ce190400d887905ce04c4238847512c224fc22d80550af6209c46b89f5126a0dac1f588d4927f0ddc2f1801b12c215fc26d90b1062617142dd8aa3153632e453142e785ce3cbc49f4567824e0ddc2f182ed10f2159a44ec6331139258600d85870b020e2c26d493f8c82161c2c084550c5618cc3128afc8acf0bb42b388818c66220249dc7a52362161a490c5bb0b8a248249ac5e31a1e44e445c820c913b189417348819e5e160243cd04f003608be11788b885cf0b9c17546138aca185a2c5c5631865159e8c48d0f14a913762e2916885cf343c8c342e38c664622093c66706ee43f487a80550ac2198c2f18641003626bc09382e318ce10e426e831d038e263c06f80d911390b8e3318641071e0d5c268883b0ace0eac1738484824f43f487a80550cc6178c00d82ed0b16088c09382e318ce441c01742e3a1ea0bb4331801b21fa01542c58561135e178c320838f06ae0eac7db91370a720b8c309484d8bb20f847d447eb8bba175c56e47df89923f1c4268fe88fa724fc24a89328f97143c3504211805a006410846c78a1a2b022dfc5c10b7d0dde00d83770d8d1e5e21c848e8d8f24d42ce45bf8b762c222cec5c10b8a1f4a1bbc01b06260ddc217842708af0c6c3f54377863e115c1768639003629dc2ce85bf0bd217e418e897b06ee21848278647131a2afc7d145bf9172263422b82ed06360c7436386630b4e18c418f801b126a21842df8fb68f2305ec0bf8045216d16fe28b85be8d8f006c2f884110c0e030c34e87de8b3b0c7c53b845705da18e400d893510c2191c2ce85e9045e1a9c82788810f95167618e831b08ae0bb400d859d0186071c07188bb069116fe2df86c68b3b115c2098f6688af0c4c2ce811308ad167618f8a770f2e115c214842f084e218443c86470b461e44248859c8f2f0c4c22b81130f2e44dc1d48133087212c46484791931a168c3c883ed0d1b10ec288868c8f2f115c089843912f624ec22b831f10c2191c331898d14ee006c08c8961038e1f0c4ca84910f2e450c098810f1c8e1a7c16e8348932b115c2d190d702320c7c4bd88610c8e263453b89950f22117427a49618872104c1d687f712c212124cac97b131a0c7c53b899508ad26be2fb8fa0932b1e4408c87978a221e5a4c7c01b038e22cc06144578626115a4c0c1c70c0d115e22b842912fb17042e289e090f3006c45c85f90fd5115e18f8a7708ae25ec43088791276191c4c68abf1e4925ee00d893492f330a48e64937815602bc29c4457969e24dc22b893b92760abc18885e5002e2a2c06c917288af115c7bf84570f0e263418f893710c2191c33d896189221e42444c3111515115e49b831f10c2115c5a784130a2e44dc29c8fc709221f1a22bcb4f126e0c7c331801b226e25844448f730d3e115c8a18485075a1f0c16e82e492770abc45c83110bca21bc189919e911324dc5d186430922116c49d82af117217944448f1d233d258687f87948f233c942e287909277263418f88610b7e39ca49bc937122f10e448b493792620c7c21483d307923f1c14c8439192124d618e831b118924c62588be4922f12c423344658c8618dc348846491cb190c342843b0c6d2356710889c918f190c0b984dc918b1094461c42d018522262f2888891771a743034325864a0c9c06148a3862209fa444c31110dd22064c687410b7f43b42df877090ff13e43ed87b890df09e4672827c88f3)) (q (ReplayFast.packedGroup 6 0x25a2441cadb0bc226a20b2c165110632c245dc2911175247e2179034816f246405b891e8d4b19ec3524a3da0ba09e251dca3b15e60dbc1b98ad894770dc41b98ac68f971a143e54a398c76430a497c50b125d28de258837f074a0f6a51ac49d128928be1ae848a943f287c244491b9236249c28c891c833306c40d98b1f03322c723acc4990eb228d24cbc5290a4a071a0d4c1a9190d23e61a98f5c84e7135c6a64165945e051409f8dd28017350c0b28273001519d633a8c87076e360400088f9033a377a3f1cdb30fc600ba084c0e902122fc247ccdf1076e37ca118cc9f04623282476c8ed132e126c47c4a35978a1c2250fc0bf172d22360e18808910b118c34d85849107221466343a19fde3ef480642338bc615942c241a9835208cc1d0487b8a1a420a432ca1f1df508be117904e82873b0c0a18e349003200482c8cf5046e3a8a400ceb9160e3a52117c815045d0fee446887b10ca20041fd888294673a4c6d182651d69137e19084de944f3b8476f83b71a3902f605680bd03bd28866798cf90b9633aa018c03300620002005c1650015287e8448d32930f037c03d40c1818240222c8cef71d92164477f4759925e12943ac44dd89b613722d3cffd0b4d24e628689388a0314342808986931f143453444f58876263c1aa84f49433127c5768f7b1e31283e3408ad4941b010c140427f8116021c13f49f3808633fa4e9cbe1102127262af85eb228d21b62f2886c93831414567489b8d3e1a7444d42c7861e36bc16386169357143456a4995861e0b1a3b5c67d0ed50b1e16382531eca0c2c0f545038bb2140a4c7c43b23021fda477c5db0bb223ba4bfc905092a24224bec5610bd922563d4877f105222524b0c507222123661db8d328fbf38a46a781451d151f3e04882491b611dae2ed87ce8b1715842c544798cc211e22d6c3190ed502a624a80a88b3b16742d646118c1218423a7c7230fbd0c161828d16849b1254126443d8d0e10f2281c50311b11a26188874e8c231a24308451d836a147249cc50113d908662f2821892530d64029839491870dcc49448798c6e0d6422c91b68e13126425289388dc729dc88846218ff6448c89445a98a1a230a2d3c501157914fe2858c5c8a6314441c94107875243e42b091250ff5001e083853f000e006c2168425055e22e418383d10dc509461c286fa82e718d43148dab0b51041e0838007085a05cc29f85e5238a0c4415788b90a62005c04c8888820f14fc00381270b4e0c3c21685e500360a941288107118914de29b8b9c8b4f19841d485a68a6337a443741078752041a0b9c007085a05cc2128006860f0c442f282a482e7006c393853f024e199c0b98878820f041c3108306820f19840e7830b04a6041c0e5848e82e714fc18880070bca0abc45c842902e612fc4c785310e12145430f862d0d4122f632e80c317f614dc24443a19b1a35e41d08e408a7f001c29f801b10ff10b439346c78a161b1a433c64b138116fe2ed8adc8b2f0af4837453f8a7e10a4003453f917a001c2df887f092214fc2cb90e712c116fe29f85970b7d14fe45e8597000e14fc248886710ff0b541c28f990aca1e4c37d48678b76170450f453f90fe001c45e83850df60b542b281270b2e295c43384f90a7d219e2f18867041921fe2cb887f024e295c29f497795ee125458148bd917a165c2dd90d9140125a65298495149d22f62cb88bd157e2586571812718da16ec4ca48bd824e165c52b8abf0a7f39cc2dd853e8fa722f43e9453f8f1214fc56e48b38ba21d022d3c60321e6169a384c66107521c22298c6610a6212fc0968bc890ff170487645ab8bf216aa264c4c91fd1165e0038f510b2d2186285850d14851fee33087fa8b2f165c00385c1085243b23f6c50d1489165e4c6887f000e18e42cb85c110c21d043d4890b1dd225822cbc0070fda124471581270b8243c42cb896890c31a0433e88b310c125a64ff849512c310a450a45978872165c36d86910f7a2d9a2cbc643003610e41d488b50db60c1c09485968fdb21fc32585c11e4a1a0433e87ed11670c6453a487f824e17044df48618b821fb23c4c5e10bb226aa39fc5210a8d001e0038cd08a7f18e47c8853f0f510bf6094858a82e71b8c152406987a24612003c01b024e22cc00380690bce43e42b08f4718ce3f9c0b987890e7e1a1c17e47898c86199c28989611ec20bd43d287348e7f001c03485610bce1cfc7a340d581aa09f239fc311055e1c7639f86a793a645ca034c12711661714003871d0c9617140078007024e22cc03480110c8618e445c90af0bd221fc78f86a710c11c7600785e500d20c3c3438219002218e451d8a3d0f1228e452085d70f723c7c46588b9146e17a48ee400792fa22cc87a85e30c86049c38e8513000d21563468fc68e3b006c4be85c51166254c87e838b06ce178c63381270c721dc438e885492a7254c4bb85d912fd254e2ed85e115091c762b080110c721ee438e80c512a608d433084390cae272242ac01112d22154519487985ea21e24e9c0d904f91e76321879c92673bc41de8d2e91cb185c14948dd896a0bd2003c8d7227a190c2f1851311ae43f41c58c6721ea006c21b85610cc22d3c2a389f31266001c5d985290bf218bc46e40fb8872144427784f511ca14c407d4933a1ea178c2b0915f1a1e0832461c5011595) (ReplayFast.packedGroup 6 0xb420bbc5d10dc50386004831f001200e4070871105da178c17182ed056605dc0eb87c682ef11f4435845b08c20602070c039055e001c01c870d06ee0a4419b866701c213440898edd1d5e3714714826510e90386004803901c206a419b811306ee1c3432085e323360acc1558585045201ec315856310ae0b4419f8c290a1e05da19bc1a901c200242f182e3a3360b8c2c241a9867600e20bbc3f908ea04c41f440e18cce038401c9121035205dc26882ab236208a4553417783522ccc01c8009056611f419f8176835303847bb8b3306ee00e4004866705da46c42688b4106820d1c004870d072e14541fc819109ca139c44740e1835200e40708347068a448432085e305561f2c23e822907d638841cb8551154d06a67bb912116660ddc01c82b3055611f411483370bc61c3432087cb032e06a21bbc313001100e687a803884b346c42b0862706ee085c12c450183ba131416fc12f0f2109661618cb284671f8c01786350756123a01cc009007203ee18985e706220a0434491f9046500e6004831f0c82002401c82df07f61f6440083131136189c1b183490d3e0ad407d86650872096471580070b72140428f884f0b0608cc319918715fa28cc23a8237144d213e59d8bbf08e503ee332843913ea28b407d4801801200e418687d980120c7c004831d00721c443e3c86b0a221c02388c51310d51c0621c84b50cca04bc8a142df80120c7c19a82de84b32f6c12c45b992a628d2280c5010c8e231a15ac4391ee6391c15a42df801216e401c831d05ba0b7c2f191df05da190421c91430e02160c31585630d420ff43e38517181a3ec2380d1b108b6189c1cb45b980120bb418680388a0329dc28085d1159d0fee2079194861b2d3c35c8439095e0ad62d18988854f0c4c8bf403980120c4c01c825ba3361a22103c89d0b0100e63338009056a0c4c01c82a709a2466c12d8206854f466c8c486331ef900e62f18667056a002417684d12336096c01c88270b0d081e7158039822615b46cd8875000238047068e110072079414280cb054e1c443808206856b178c2dc80090b0a159418982b50622463215ac641001216e42c286330c4a18ac318830d15fa04c42dc85850c5618943208631001218cc1868afd025e0ad21f4c057005e19d41fd430d861a16e4004858506260bb408982b50c4a312c7e685290c290ad618685b900120c4c18f81130b0a158c2b280071c5610bc03d8057005e0ad45d48dd107d10c36320830d00111bde17687d88b73178c890842f08fa24d40c6430d8cca1f2c28788510a420c344344177825e05da12ec5d912d1086e33e8d38801316e410d90f50012466c2f186410cce28044f586f7062215042fe89db12861f2c4fd80c504ba17641f0884f140d1bde004821b13d613a487a9119000e255c2f086f68b73002410d84e913d603142ec85b88bfb10b462386fa8437086c2fe8499092a26d421489bc8bfb086c4db80c50bb2002443085b8843743d48cd822b04361744157854104da06322dcc0070b71086e003800921ea466c11585fd043613a42dc421ba1ea001c3338495128627bc50b842d0df6086c62385411b5202444ad45fda3360974003800909d2466c48790f50456199c2fe82af0a8209b440045fd8cce38ac6e889f912ca28ac048821b1b4617f46d3490f818a43d400384990852278c10d825d13d21c3c875890e9003399440085fd89760bd212ec319133617f450c825d107d28663aa842f0b59002612880089413037414040099412002452e89b7137a26d424f8a1903a623f42a0883f055e010c0fb84b5100129760048a09000e192c33587a90f1e299c53090f5107e232c52f824514ba03142ec83e11d9d299e50486670a8220fc157804303ee200446e8e649413002450480658ba243d42f180070c82297c32490dd0c72333456787a90f56004424f80648b7318e433785b90f51282631c80090ba2001c33787a921ba16e62dc874080cb43744f7904b1a6e273c0328a088def2b3c2dcc67d01890026128851300120c442f3866d0c561602004c5b90dee43d400446f78a26037403d847d00ee131437b40098b72144c32085e311ae040c0048b4f021a042c532c4db1ef90026333800905ea1b1237bc10d08d516e62f186410a26235c53284c50b72104c8ca88550206001c5a78101021a042c26d858306ce166c2e88939178a275c4fc89651426062c37b4a65800e199c17a889b1d563b8c11e8d32913746c403d889901b6226c1a44a63938e2b3a530c9ef093e276252fc9e3093e285a52eca09093e277251ac0110ee244424c7c47d01b605ea4c2c4951469249e33282dd09151fb651e894b015a0972384c709152a127449347a792a612644c241838e1e1e9c323867b0306263456741838b52263c36381830fd925ae361896a83f707ec26d80b30451296e53683e114e529665bc876d04f9295649e83e11255294e25a8f7e86170c2c0c94a5183ea30624b4c9692221293e86f8ae0948b1a0c0fe917e92d325a456742a98bca02b4154829b0549290e1028a3894830394218459789b6165a51fc32303210f1e1b983c6803f28ec00f45a78c762e521accba306b215aa07ac02f01ea03bc244453f8c7231d4334853f0a16169c3d448c18a4e12ec7cf48839182220a27ecac309fa142456649a98c1628e24b4c6490c96))) (q (q (ReplayFast.packedGroup 6 0x381c57580ef019a016c07280891296368c03f81d3214e40ec2698eb5014a0a345a98ec8918f068473a48c3833e395a44cc1a11132381a45dcebd07863b1a450ccff1d7e22761de8ec691370f147634899833a395c0788da0911f06745dd8e56910714f4762487b88e22baa43ac4711c69039606f8cff01ca23d475b48698342381a430cd0f2245215e5c98b910d411bf637e88ba817702ec4ed485591aa2e6439a419983322c82428c319117210548c2484f9772139456f484d81b6323a414c6491a0e2b22411c1d31a3120060418bdc8fdb001c3cf402d803242dc39a8019216e00b44008b2906761fb400c90b704722cba400c68f16ee469c11347ed803242dc5a347e98406025a3f1c0071e151f8631d89e08fb3082c104802e806300c403747c78bc6436a3d3c1f319011e46030808508063efa3bfc4bd00f63ecc055801502691d6602a804f210917de2fb85b08e7f001c3238ace868b13fc1a24711875219845e3464f800e19aa23dc47b090207d20a0ccc311420504327814719690506450814119391c066cb90d68def17945bc8a0900f51bbe75f84091d891b8e093879e8d8f006c046808b1b7e238a1c0c389070208a415e405780ae1612148c66505f20a440174229826217042e982288d7f179c2b282090b09035606a82a48b8319942e046af94e2136a0eec2c520ed06a60ee81a88d4b144c328463d84a21fbc31aca711fa90fee7f688eb07f5184e2f182d51a26319c30946118bd6176c352405780ae136a1fdd1d7030106a61fd81a88c1b10e426586508bfb08144ac45d5840a23a22e0c2c5235509f613e828103e20a9a1a4c69d069116e61b989ea8b0719ec51c456783fa28f22a8cdd112251516045808704f905f64c7817c8a3f07d4017451b930a36521b0c4f706c114064bf849d094627f227bc02d205513d6107809689d3177c52144e78316146a272c5c109ca26dc3258097040619ac186c7a90efe0c32272c0070a1a177404b82030345130e86e8ace84b7096c84244538ace27c221fc681147110ee0eb870087f7131464688108353077409784bb03521e4205bc8c3016d0fe628884f487d300ac4d743778d0a0cfc341841d127e1a44237897b0036004c84e8b46868b19f44264343887224821a0c60d21f90cde284863c837306e45c64307855e0c1a17ec56105f90b7e21c8e76812f001c04b41839e021aba054c6432219025e04b80a90a82205406c87268153025c18f80a9012e43740c1831905be0cdc10281a2866f253c3258acf03461a0410289508307025c18f80a9012e0c6400490ed12ba27c44df89d10bc2283a054ca19012f0cdc0048a2513f217042868097143a02a448984a303a619bc3d887770a8902a62e080a9140e14342ee818313ae332418985c10bba143453141838c721a048258961159e1ea424f89c7149a1f9c4f44097866e27e42868009144a17040c180c50682244c04b8a07105210aa1a0c311055e20fc2a086f705360c141a086890666005c61c434186220c5c1a14337800e060c19b80c50e1e1ebc18885e5055e02e681680b8866f001c00489f10ace15ca0d1c61113522b3a0c1c00903060cdc0d18127185a18444fc88830c7214347a9830da12603120d1c183066e0c340d1812706ed068e0c1833706820c34093870f0f621bbc3d4877f0cf638ac1a28205087e420c1b3893908763fa43c384c309221314080889913b2240c036814d034632221a2c70f0f5219ec43d430d92aa1774093830c8683060c19b84e9024e1c3c3d4867b210625544ab85dd16a10cde0048a250306002409386470cf626348648ace8307001c0048183068218e41a28c2d0c22259450e83370f5230d44fc43458012060c1a2834106ef1c3c3d4867b21ba420a1a2c9550012060c1a082df0c8e19ec4e0895a868328944f886470cf60d042f089c114290d064cf850512da19ec4c68ad48307060c1a08c2d00120d144fc861110f61ea419b4345985a18444418971135626421a0c1830012289219bc9c70cd5060e0c18009066e257416f84e917890cde38787a90cf60cdc2749082866f1b1c5e285e113e10c365e2850d12a9060e0c182df178a1cfc49c41838a26190c00481830baa43245e242e381be45ca16fc5df0bba255215ad1571b2d0a460988afc84b7012c3f641ff887212d435f40fb8c561612079c4530fd20e72004d0f501f60944079829106760024189831b01f6001c2f185fd055e07fc12d40f3801203ec148833f067603ca155c6310c5628b2148c0fb0bc61bec8cd893507aa063212dc1131d3a21d470b41a985da077407940fb80120c7c01cc0fb055e00e2070c49f04b5019621c838309ee096201cc0e1007206a4032425b894a251212cc38b070613720d4c0e1001206a42898039092243d415a41a9a1ea1c420bbc58b1ef903ee00480fb02ee00e424880090352096c3f083130872096415a869f06c60a441a442598ac2096444242918cca10e41fd8855063a0b748a1425b835200240bb8313169e1ae4408830d021e008c12c41a9801200e42488177063a06a4189883d0e02433c42a41a985da14020bbc0e100120c4c12d40e18cce00e44a1800900721e9c248800701c221443848bc50eb2208a070c2ed03ba0b7a01cd0f500720abc004831f01c200e4159807b0bc60024003864106760c4c0bb84f90e6a) (ReplayFast.packedGroup 6 0xc70380331d7e04e444e806e8077000c01d8e06813f0d5402483d51a3d0036204840f0a760234001813901ca023c0498e750aaa06f436b8ec30506029404f81bb1c6a0a6c14f80f71d6a3adc131819105ee0c943ee8cff077600c436487070e6200347ef40a59d8601fc207808d014a032c14f8eb6814b10240308fbf014a2fdc26986e107d63af2049c00310d101ce4678e348077066c72b400380e6000c0498811007638d407780731d7a03447618cd719fe0f040884093807638d40398ebd01a23b0c001853b02721b3c3ad881119ae33fc1e084ad00e600ec71a8003102203bc6f58096807704e404980f11cae048c01d8bb511e900ee072809300763afc1e780e71296368a091c0731d7a03447618117877e3b1a049c0731d7a034476180e501260ec41e088328127046c03980030126395c091814919fe01144088116829339d4068806b02fe238a091c0931cae034476180030a7604e4072827b0dd63d5c3ae86cf0952112c08887c919fd044609c8794812701740498ec50376044460f807301a2186c7f4811302c633fc17b84d300763afc07284110dae045c14180030a7604e402580511b463a4c03f8841018e1b240528707081a406c4758ec882230344761811b00763afc0398ebd000614ec09c80e51cea044467f817f006a1b3c3ad84a90896044a049c11b00763afc03980d1000603945b48ff70226024c0bf8111808a401a049c54d000500d601a8cc08077000c01d8073102100ee0688ec3027203944a58da301263b0401d8e3519ae052201dc0931d82100c072894b1b4601cc75e83f500760d340688ec30766000c29d813917a2092c399873709a61cb47ab875b06f609ec2568e5709ca03c40f58327032d024e072894b1b460e6400181111c6a024c377854d1cea06748f48e568223034476180731d7a0ecc001813919ae33fc42086c90e621b84762854d039a226473a409381a23b0c0398ebd0766000c29d813917a21cdc7ab875b04f612b472b809701e237aa039c0030246143c0888ebf012601cc1f58ec08127044475f80d11d860eec049411182461184088883880e703946238da300060344761853b08060d440aa8cff00e61f1471a81631cea0e6c06488730e6d05560728c471b46034476181390285048e0918ebf01a23b0c7d58cff07763eac67f91f91b46014c09c88410d921b3c626875b02aa112c08b80ef01e2070471a415581a23b0c001853b027212a2091c1111072116479d866100a6305415d83970e5e0d02088c11123f2368a088c0ef1c6a03c472b813901ce0ec41e58d2919fd039e0778e3501e2395c0db80e701a23b0c09c90111eae1b3c0ce8e751eb633fc44d884081a3000c25d887a81273eac67f400385be000c63990d680070b7c072800301de01cc0498ec302aa072408840938126048c6d140939d8e006c07282df000601cc45d849102ce0f6c67f8ebd1d820d3c1d881391082031c1fa86c9012641b4394825f0ada15bc74980511e86329c73a8eb5033a098c0688e571d6e3b240e282970be1048e02582df1f6a000e76081231d86000c02281c980a21b12091c167076204e43bd83cd19fe3afc09e8676800738d4760880d0272059c1d883cf1d7e22bc39b8f5704f6395c45d8ebd05be1e040b18e750366048c80882cd00060724487c3f5110709b46d141c982ce0ec445787370eb61ccc39688bb1d7a0d3c09c824b06f6134c27281eb095a0724441480d9c6a059c1d882df027223d43648c4d04f6203247accff0272210433b48bb82ce0ec409c83d5079233fc75f90ff1d8247e409e8da28e5f006c76346779b4618147e086c482cf19dc0b382df212d059e33b872f1d7a0b7c268816702d639d467f88f50cee0b7c268816b19fe1cbc45d48f5806a033409c80e500de1b243988bab22de3afc447c6ef17a119de16f867712863b0a419cd0919fd1cbe39782df107120367768e568f2b21044198da28e5f3ddc16fc13901ca203475e888f1d820d3c3978bab086245bc762879505be1dec40184b50eaa246a16fcec51d7e112c09c8ec30766237c16f8e748e5f20344478ec107623af41a7844b0272301c6d1803b07ea0de4395872f0e621b4445788411d7e0f3c67f488f81ca103c218888f09623b0a447c0e5081e10c4406844b09223fa41f98f6f00560d2c6038da31d7e12441d8813907b61fe473a88df111e3b12406d0ff11ea0f5467f80e5101a3afc22f8ec300a63b0409c8143174e368a47ac0e5101a3afc22f8ec300a604e489b8bdb0ae23b045d38da3028601dc67f41c184f6395a0a4c14319fd051e1dc8ec682870eec09ec351080641a4420413981ca04dc09c8e75027a33fc0a38143037e077c0a3813d19fe050c76181491c0e04dc0778c7a828f04e473a813701ca15540e081de827b04dc60e81391cea04f42a68ec51d8604dc3738ebd028e0f3c7638ebf0dc21ccc39687f9173e381c8e08e92827b04e473a813d0ff2381a475c29d1d6904f676181391cea04f47a48e3490f712bc08943618e2e0d820a3c13711d504e609b80e510f633fc0a38e3502721f147034147826e21ec67f8c1d10f633fc0728ec3028e01cc70348eb81ca01ea43dc1d100d6052c5758ec308ea01ac0e881451c0e2bac077813710f6395c471c10f009606746d1487b80d607440a58ec310f61bbc76281b5028a)) (q (ReplayFast.packedGroup 6 0xdc019803b000615542a98e071ee6208418d852c807704bc0194037806239d401981bf001a3b0475f80031c0e04e40728f4903be33fc0ad8ec302860eec6d188af23f21cdc75e875b089a12ac8068096806700cc01b8e35001a3b0475f805b115e00ec372819511e6134c01e8ec509ae395c0188e75037a0ec40c980152032051c761403d9d7e00347608351080638d401b805b0746162401e80618842239a01ecebf001a3b041a884031c6a00dc02d83a300761b940ca83e70abe23cc45783b10066000c70380e900c202140728c0f18263b243ff85930b8e1364749803d0d66079c03784d51cad01be030800d1d8202140018e0701d20d4401e86b303c20c248bf403b801a3b0475f8e35006e016c45783b106a2100c01980031c0e03a403080311cea021409c80e517e20484452827b035e0b347628e5709b23a4c01e803b07ce1d1435b81e51d6a0ae462a83090a663f3201dc0e50112091c0068c110075016e0018e0701d200347608351080604e40728c110e661cdc0ca8f5707ce0484452827b059a3b1472b8089048e00ee3ff881b18aa0c243558a44806738d475f800d1d82000c703813919fe00cc450803b115d00de0018e071c6a00347608ebf080604e401b8ebd07ea368c1368cff100600fc5e8803b8e6e1cec7ab86d11a5a2fc201bcebf006239d407291f91b4600dc67f8b5907aa1ce42434037801a3b0409c889d027900c601881b5001a3b040018e070272034475e803f0126016c01b83b107b20f3467f8ebf019a01bc3668790806f000c70380c900b6024c0688031036a003476080031c0e01cc75f80370f22028c7f8803b100501ce02d8093001a3b040188405036a021423a80731c6a3d5c02e80a10da9028e0498031036a003476080370de61e4201dcce10075028606689f280b7024c0068ec101a23af40188405036a02140018e071d86016c67f819b1cae028426980a3214e03f2051c00d1d8202140688ebd006210140da809300b633fc0018e07089a0d3c09c83b1079e237c75f40a19d860034760803101a23af40428405036a024c02d8cff069e14743b48195121e0f92049c0a10006381c0688ebd007e00347608139012638d40518cff014a03c423a8ebf1006032a078ccff1d7a00c40e880031c0e04e476181810a7a11341e0891d19da2462052c0031c0e034475e803f001a3b04018840502720ec403786c90d9e1cc43ad8bd11d7e0f34761853d2049028e0498e3501463adc0528eb5051a180c76440a5812638d40518eb70006381c0d0826f1b45028e072828505123ad4764808b16a5024e0688ebd0006381c0188ca9014633fc0498da30086000c70380e9001a3b04202813907620f3c0788ebe81473d5c36780a101a23af409c80a2806307440068ec10006381c76280311d8603dc2018ebf014a042467f803319821b24626847f007504267628031001a3b0407b84031d7e0f3c23f80fd8006381c0e8817b1cb60322052cec30006226c67f80a5022e3af2052c0a50dcd016e02d83c1019a3f2c01a40f780623b0c76281d1001a3b040018e0701ca073c20982b11d6a034475e803f089a0d3c07e8cff0302016c1e080cd006a1b2436586cd0e521cb41bc83f51b46021c1238ec910021eb40d881b309a6395c71a84cf01ee0c945f440fd8006381c76280fd1d9207b406440fd8006034476281cf01ca104c158803103a203f410e8089010e11ca07eceb5051a003476085cb0bd2000c7038ec31d7a113476383bf01fa3afc1e786a908d62a4207ec2cf0b1a17ca068c0031c0e47e406440319d8a104c018854901ca10c2064c1a11b4500de06480cd13e6368a018c46f1d7e003476080031c0e0ec423888af006238d2006c00d1cea03440498da280633d64654400d81ca00344568da2801b00dc374808f001a3af401b813919fe031c018846f1d8a01cc7ab86cf01472f34763403199fe003475e80370006381c09c8ebf100600c43648731189a2f4405186ef17e221d2078c8a50dd61cec5e8400d801a00de01b8da301a3039445640378006381c46380031c0e230c01b8cff02723b0c0788ebf07762104367875b0d961cb4364873107ba034476280031c0e13b41f58ebd089a0d3472e839f09560df420585b3105103c61ee803701a23b1407889151cad03c6001819f1c0d00de8678036813f0d6c20b8f5d013e2eec5e48192813f0d6c20b8f5d01fa24542444037800600dc04f8ebc806f3afc76180f1021238d41d9803682133b0c0018e07027203940ab807500923af47bf86b481e33afc76180031c0e04e41d8809f1d7a3b1c22680371c6a055c0788ec50dc21cdc3ad819f0956395c0938c5281e315347a440379d7e0d340018e07089a074401b8139181e304c07380f11cba028c08440f1889a00dc39987370e5a1d6c1bc84a90a0a0fdc2a140e7900a3d6437040d199fe031c76080031c0e33fc019813901ca103c0688431076201bc364873121fe3b0c75e86e1219e3afa068c40f19fe034429d8ec30006381c01981391d7a0f042268fea81a30d541f640cb84ea01ba052c47f02f501ce0018e07027211d4039400d87a6433c207800d180239d201dcca91c69003675f840f01ca00ec0528cff07b220d42188ec5001a220a052c03b1d7e000c703806b014a1b2439881a11b4620748fc84ed1d7a200c44740a5819a) (ReplayFast.packedGroup 6 0x2844828653098d037608880f712160374050890481bb242c2ee890106e215dc3be871501ee23fc18f88fd030a441448640a18bba112c06e80a11219044638d80f79216244418f84e481bb156c2ee85090dbe1e0c06e831911fd03763408c6e811707dc7dc8278801b19042f1800d0f96308c1888427232900e616c82f4801b419401c80f7001a04f201cc4290116048406e8125007228440a383e1029100e6045812115be044c06e8125007210a400680f7195e048c65681410222429c26b8c9a8247044c56f8ca51632178c320854f16e903762f190db0242022c01c800d01ee037409e811315be32aa06ec5e321b60484045800d01ee037409e811315be37d206ec00d0852022c09080dd0bc6436c48880f7028a04fc0a589e7077a04f40898e251c3a11d46e740dd827203dc2f190db02463a2401c8d4d085e048404582f501ba43e4153830681bb026c6e180dd028a052c713887b1e29048e01c800d028603dc0458121024a05540918cb082ab339c080819b02ca429c66a4143811604840928039001a03dc0a18101028a059474690a7169a393a0a1c0f7028637e4045800d0245050e0458121024a00e45a3842f0852052c0a185130a9e044c71441438bc619041cb88d70622026c37e8143029301b454341438286051e0368ab68287296c1f087cf133904e601c85e321b60484045800d01ee34cc7428ef9024a05140918e16824b29544a44123827a044a090c08b01ee178c0048121209e0c4415782f521c609f2090c427085e16b4004808b0c6a048c0928a57085200e4003808b001a03dc09081430272155c3ef84f9094a1c244a98bc482732bec00384910271050e07b813d8a2631f2090c1230852022c0068547000e24bc09e87090242248a09ec0070ba21542092c123001a151c2f18561022e43f400484291f59048e2148039000e2d1c004808b0bc61904092856121fa045c57c810f024504962148009062600e404580f70c6a04942f18357001243340038b470c8229c47d7876f032e303433286370af619d405d8de48273174429f41258116002431a8b4e82472d3c896412191de2f12088c93d15d2126c54f408b8976178c0458117001a10a400c8110822f45ec2c0408b8852178c00680f70aae144c2178039110e045c2bf9121041a2ccc0458178822f10a400685630223158460690a8811720545a988b8807310a400680f70bc6190401c808b0b021bec31586330c4a012460b8513098a155a045c429008e10bc03b40398852247c37386fa801b149c01c89970a4a00348c284a6801b149429485e30ac2198413385f9001a181a01cd0650a4e10a4053808b060e004c012820d0072211a084c56121fa015410681ef22bd03f606285eb146103de2f185530c8203dc349833881ef178c3208f4108360cfc30340f18ac61612072c50d0bc21e8206ed167125503463268610819b1904860403783e23b9a001c0370005032e2ea890a81930b4c5ff40c79ebe3002059c2ed035102961a280c481471d1c06240a18faa028421b890a814317d445c88e9120a097c2ea871b1336416c4808761120e0dcc2e190ac812718c42bd846880e70d74242405b90be00fe84882a100aa2e9201ed0670bc619045af856121ea0a843b7846c806300fc01e80030e361fec0938a290b1e00c4302823b0c0634d201fc05b025e00f40188605007600fc2e086010c7a0cfc8188fc100df33a4742405b807a00fc332859905d500fe01e8003059a00c4044808b00fa021c046801b1b7234cc76b8ef91cd2031c1458605007e180c71d8eff036e03b4203403f825e00c401e87fb007e000c045801b1dae0a2c69980871b72031c0448e69011a3be402f871b0c0a180c01b86c71b7e11d423f87f11df63bf425181b8807f023400d808b11b618143018dbe807b00ec1d881ef007a16241d48621059a00fc044808d00363be477a8e6923961cdc7ab87b505d238ea01fc641007a158401d81ef0c4200c439a8af9057a43f201ec03b1c9a40fc05981ef070241bc01d81ef208615e489c8606807700c437d8f7d21ea178c1c4803b007a1b14103813103f500f601d8f7d21ea1bec018833b031a0b84501403b80623df42b290f50456063419d86c4806706340fc80330076354c11e8eb08077090c11f8cf880673bac69382411d4d00c6019871b0c821bec7be90f507960e241eb86310c561894847803109b646bc094894105ea3fcc06e8d8e806300cc37d83d71efa0f2c84785e300121c6c0458023010e006c45180311016057474e40338066011c01d84db07aa41ba01dc047060500de2ca859080670f54019822f14e100ce01984bf0eda2de438d803705e900ce1e78032806f00a4153833519f629c2019c029008e037c7f9812919ed00c62c385810712049405384da801b02b414b8422800700cc2088ec70036000c0188e75053e1812001c0311cea1ba47d58033079e00c473a800d0006381c01b8e3502ae3d2472d8c231b46429c46140378006381c7618ebd089a0034760834f007e00cc1e780311cea039476383bf0086368c1fa83790e56313440287391d8900ce0198ebf006239d40068ec10006381c09c80370a7615542a685531d863b1401d803d02ae33fc0a183bb1b4622bc8fc87371d7a1d6c812403d801a3b040018e0718a63dcc6118e5709ae0e7201dc0311cea)))) (q (q (q (ReplayFast.packedGroup 6 0x6ee39a8b7100ed008e011810e837315ac528816d802e159a05ec0bd05ae413a05ec2c1058602f40b684b50d7218cc7f385e5055e06e20b6c01900260c4421c8e470d361d640ff8f7f16d6096a05ec2c50586205401780bd169e1a942d140bd86220b0c160816d063e17948ef843b017a27941098a3c83730b0c160862f0cca0c4421c864310de02f4641416d8c66179c40a82c50c5e09642c283110f7605ae157827c80eb396c504807481eb0dfc48b40cf87a6199409881b88047008c09886650372008c0b58cd2804705ac58280cf088a04c4162802b002a008c0148665197e03d41f491ef03760ddc0b641bb819e0014538857d062247e413e416d819a3102067d16302d600547d9844502620b1401586650c8205b42e985c10e6a0334067416d8c8205ac00a8fb302620b140158023005219940b68cbf01ea162c43c8f4706ee189a0dcc3c9197d05ae176816b058a04c401580150052008c30b8665197e46241d4838e82d70b1401480230056111400a84bf17ce05ac3208735019a0a420dbc52f12f2225a0d9c56306c906c619788150d8200ea0d7c7fb05b600c20d4c55b0b6e13a20cecb85170e1a820cdc1f303e20c2c7ba417b82f6168c08983af230610e450f417b82f6044a0c1c029002a3e0421e41818bca0abc82787b704f905fe6a08231047a08dc6fd417b88722f1a09dce2f19be04ec6f8416791123eec04c4163a22a0fb20afc1270cd505562eb873e8293057c3bf413d8c4a04f2075c50d01d504e627f8138806b0f0401a414781c61ce20a2c569109501961c280648287110c517414190220d0a09fccdd0c2904f630e82aa81d7178407541398bb21cf2092c9a51199048e1d888ec822300344f04069824e1c3a01fc5e721f200fc083842d1172105440a8068820f2f6c89b80f716fa2144199403f845e179c87e8561020e0bd415084e3220a00fa083d0fd1f5622e42f388610bf2205420a822f055e0c4408881070186402c46280d90cda16bc2308b32820f041c89b411183ae10d201cc03d0146044409b803901730bd411740398072285c05c831f143a17ac06240b98146286c18f86e3143900e60518a1b024e044409b803d105a198c18f8a1d0172190487e90f50ac23eac1058209117208bc5a385e90f9a145c57c859f007208ca05cc0a31436049c18f8a1d0e1e1ebc01e82af0bca0c4450a80b90189044648480a3143600f441681230222139450a8437143a22e400385e90f3d048e0518a1b142e16ec091803d085a22e42f484150146286c41683d10f3e2872091ca17121200f42f2811101ee26f40518a1b048a048c18c8a1d018a17ac3f64123939e342c17d8184822300f4176822e8147028c38d803d062204dc08881178f4a1bda088c71b13be01b438d89df007a044450b85bd0bca419c32c89bc82231c6c4ef803d0bca19c45af82ef05e6124404780c500da441455f89fd0222016c50a41118bae170c1e340a39c86242201ec111142e00f40518a1b0caa418a01ec111142e028c50d803d220a27f201ec9bd018a044450b811712b6273c12480a314362d7c38d84c113be08d4390877922a6285487e90f5007a2ef489e8b2a822f044450b8123142a43f41b380a31436178c2b08117105a43d43438b5f092219544ad80c50bb619f431f8a710ede3ebc15f82e708662afc82689fc8247044450b80c512b627bc048856d0146286c5af84910caa0814107812313be2dcc78289fd011e0414378412386e2170c6ce88271d59044609181250bc6028c50d89df0b7a04443cd41258246277c2de80c5142a272c86e90c48247028c38d8a1a8223229c26089fd0226023c49d81050221028e4ad80c50bb619f400380a3142e192426140a382462854272831f0246256c50a8a1d0c8e028a091c82d086e256c06285db143a19ec86e873e8243014c37d411180da32c207bc311055e1a9a06ecc6b076e3192065c5230632143c06580dd09de103c6cf850f0a460c6406580dd09de0fb4015819101560f4206ec449147d032e291850f09e213cc0c18447179502962ae85a6811f0284052890b0196023c48840a5814a03743ea80a1086e24344888649001a242448185050436031206ec0a512221f5405084370b762432052c00d114e048a050c0f71226240c0528111014203744864111801a048a052c0f7122602944808121018903de48980a5122603dc453891081ef199c0628911120203dc065890b001a242431c800710c61ea43d8876b0eee23a44818a4b0a320442090c9110196242c0068905121219ec0904123920a031433e89090e362404090c9030bb20cda088c8cb120d03de065849f1216003448440a58e36244431c80cb1216003407b8501238e14c4481890d014a241a07bc71b1222032c48585e301ee241421c84b118ce093c2988903000e241c5db80c507c23c5207bc71b1222032c485800d1212191c33d890301ee140c06240f7800e2442050c90b0196244405091051209028648580cb12222d7c48184b9121619ec2ee890901420cdc48040a18196028206ec90b0196244438d8901120a14240ed40cb89ca03142ae85d7063e244c3f487e2811f023c38d8900811f15b42e1808f1205028638d8910811f0c64341890b0bba03dc06e820301960c440508905022224041b88ff90a8213e4882808f121a0ffc42c84968223) (ReplayFast.packedGroup 6 0xdfc1c28439116a0c442458129214e0074436804b805e0b248f2401d800a197421c84b1090a14d42458ccb116a00641888643148a172451e869b17861ef47b68060800b12c400c804b1996001400e80c100ad00761bf84b10096332c002801d070a0c44436810b08c212c4665837f087222d402080190622185c1648253132a1e7451e805d0f7a3db418a834900c20ab42b88c2a80c3047c1a4405da11e08b4100401d887222d400c831117861a6c13f8a3d18aa0c1414d833304a6466401740058962012c665837f070a10e445a80410032190c00286610db624c40fa81290e9e00bc7aa85c90a722d3c4ca8212800b12c40258ccb070a10e445a8019062201745e1801d0d36001473190a704262ff40f88fbb200a0a92002c01d169e12c46658439116a006418885390182084c002819a80bb0e1421c84b10096042c321804106c218a402e848700c222e202ec385087222d410984b106fe010400c864308f6270c163816680af3eec8028c47056209da025c385087222d415d40418962006418884390d0e1a3c34186230c5618bc34286911bda11947668e4706fe0fac0608fbd0082239402b894b147a0a040c381f70095015e34283eb0d061a1c1d081ef200a012e71083cb1995010625880190d061a1c0608623087218bc31584650e22461445c40198872199405e80310032010402484b1009618ac3cc84648097006432180bd00620104024804b0cca10e43af404b9d9a245c348805111622534258843910fa3362024c0410c8610e433280bd0062006402488a700961674027c7a5168d012e27b8a5080930064188843900922b9c026869b02d5012621c8643009200c43328bad0031012600c8041009210e43488ae7009e012c25789270375013e3158665015e40d439a82db0bed012e34286830cca24fc83e87970f4a0332024c0790d221a14341804100320b3421c839907560eb47b78049102211a4231893f204211d45c187a518fe2c745b1873516862c7c16d840501da23545948e2104e20cf46a38b2f20061b72024c43900321a4457380310721010600c8031017a20f47b3841d008201241d5804b0d061a1443b893e809720f41d586650872190c0fa8717000a13840ff40499ece20f420e864310d60ebc3488e5e80833d9c41e84b5025e006401880bd0cca10e432186db074a29443158377037e119200cc019107a01241e480408093006425a812f017a199418884390c863dfc231810d0d361a4413f8a3d028607f430b404180323d9c41e841d096a04bc01883111746458c66783530ca2185c017869b009e0124140829f02f1006600c8041096210e402584631c8e008a025c019008212c401880bd0cca0c4421c86430d361a442898511116203a41948995009615ac0a1829900e5012e258843919b20a644984041896200c405e8665062210e43218bc301ea245c1b5869b0d220e1c067827f0f3a06e200cc4390c86010400c804b08d21a4426580568097006405e84390c86012c111805d0d0e1a22025c019006220ec1c8804f0a81006618880bd00822d3c01886650872190c2f2804b08d21a4445881b900322f6c51e83131905012e0208031114e02f403a859d009501d6332864306b222c2025c31108721a3c3488b4708d2012403a40418bca010400b804b054e228a02ec28f1171010609080bd008222c401884390c8604c402e856b0b4222e202ec093017a010445881210622190c2b4805d186504c6049866500820c4421c864300ba122a090c0bd0082024c18886650c86050c02ec45d0d410106049831100ea048440882cd08721a445928b37163a118c020805d02620d2c8108b83163e1ed407686e50d66078c0f28b2911ee2caa098c6850d0610e4098813f082624fa09fc7350d0a199421c848f117e3dbc7ff82db1c422cba098cb1d0e6a1a1433282cd0b1204c42478f6f05b640845948e21163e078c5978287044104c6342862b0cca11bc16d8e230b61048601886650872117c24583530721045e029802281d305b412d40cda02e1cd2049c31110fa005c0258313210900c605e80e9116200c42b28057854e20fa018c0bd01d222c42bd80570ac610e406680310f0e024c40a87d881271994189813f03b900c60188057017a03a445883110f82162c22e866c80af00c433287ef070a06c402b87c10281015e3f780bd01d222c42b285e706220c4c12d403180620c440c08311017a03a44588565087203348c485630c86199457e81310126144c8f98291022e1f6412c81330bce015c04a81df209d024e3218665017a10e407480cd15fa04c445885e706220484234809304fe0962090c0e90c86199405e8439019a2bf409888b10aca46240878051024103a631586911fce0e4c0e084b5234206240e084af096a1a441c9862b1fce071416d82dd0d060b347d98b3d01d22c7446a8b291c42021481087b7165e2c7c0cc9003050e03b436e8fff080246120e2c6850bce3f120c4c1c1095e12d434883930c563f9c34288a70b123ecc0c483eb21f9062639a8687059a2cf416e82db03122c745948b2f050e03a483c90210d7e2c7c8bf822103d22caa074c73505b62ca459e8189165e0a1c16e8b1d010a1a141668b1901d20cf40cc90030dba3ffc2028e231685070634883930c563f9c05e843906d606ec49382dd11160ddc0dfcc071fdd)) (q (ReplayFast.packedGroup 6 0x2f45a889da817b225401040b9801a02de3b889e7016e18e400880b900421ea44a987408173279c0038011136a192c4a98ace816f02dc02689e0816f279c31c801109ca00843d58771102e1e82038c49900e102d631c89cd0e8102a678a8f1709ae39b204fc0a9009a027a01ec007018a00f465d894e815719fc64240a9804e027e18f809f06321ecc43f409f89ea0c442f2886d055e22e420a831907a210bc38e8096813317d445c405b80b60cec1ef405b8f361c6c83385e30966016c02680270bc6181c20a800d17b617fa043c2a51bd2005c04c8040809b021c40a88b9082a01342168456809b021c18990f922fe179c00680f6807b03144af85db007a031433e8007159e1cfc433831f145500f600685070079009e02680a90bc62204013831f00661a0c320865d0632040c393842d0566305c02a818c809b178c2c386c1009a02ac393404d8bc6161c360857f0c4a02d453884db009a1904318809f1e2202a4013800d038e10b43e185ae816b3c4406183751f8502a62f1865d1f561a0c32085870afe18c482040278bc6343c49a8027086d025626d8580810b178c2c0800d091a0b8a019c65d012a178c1c58439063e0c6408184370e4e0acc30385e901be1a0c3208085006502562f186830c82197421c80951836161a04fc0510109025600680950bf60c6418f81030e4e10b43e1843908d23dfc2598a5306320c7c081872705660bd4733409586320c7c08185e30eaa14dc4c040858d0643da03dc0210f52049c31c8741178a19fc5094071893e27f2010c1270cde1c3c010807100f602cc214870880f7006404a802080e3008400681270cde057c32486450c12182c29580cb22b210a42cd88c1001e0cc425284fd016e1fac08a4021863e049c33784910e1e008404f801900e201ec04280e1011e128c5544071813e0084093866f0922057c324870f076201c458184a3128e2ad44708612813f008400c81270cde12440af86490e1e027c24f80a900e226b40398b08815327840398982813f2c0403989a280f7234c24f889280e310e449883a919b201ec09988c5016a1c8c29c4021824e19bc248815f0c921914387866715de146c4bb812f035e0ea466c81452166008430f862d088211e4404888d0162197c038812b12520f6a04ac00d09e9021617685cd0011020e32181f5042a3e2c2334081a162137201bc0370d79008e5a786b9004501f677788d91de901ee11285aa80ef24941b885b880df39bc3298f870d0618fc46485f508f245d202ec1cf1191007672186a320ca01bc02e879b092200742b688a713f62afc1b980f30ea61e0c307405d8d460174338401da0ca007434183110a2a3fe202ec79b05de284c329863f00de0ec43418319066a0cec3d980770bca017435d8d21020e0364020407780de229c4fd83730bfa15b410783b1071a170c756406f94262774415887e808b01141328269184d01165f5826317dd004e06f804300f601dc23e80451dde385c0098efd00de3bd4040807d1df502061a68137089a0ecc07388df1c76055c742406f80263bf403b8045002a11f403d804301023bbc70b8efb1b7201bc0ab8e3b100a1b940ca819f1cd206f40c9809f09a63be41fa834f080a0f92040c077008a385c03d804300fb36e40b88d00802701dc022847d002a004c03d80431c2e3bbc6dc8d03033e05c40e18e691df606440c98bbb09a63be41fa807d1dea0ecc125407d8386107418a80c280eb2b7c093884e80d327dc0488962807f176c55d4037807e01d403484e510b6192c01b864e80d300dc03a8069063e212201fc03700ea00fc00390f5010500fe01b807500fa00fc01b8075001a333441b85610102234478c8891221e1f442fc81af1cf9020603a86470101020e3358649106d02063278074807f10dc6668836806f1ea401b878f106231c4062403781020c4c006803f00ea178c0498083006e0022041c075000e02140418eda81272b5c172408190261ea438f808101060bfa043c00d007d01fe0e784b680eb01d4832884480eb211403a80799c86023a03ac79b0922020403f807508962afc05184bd03a604140d286f50ea2264c40c836f103d01d63cd84b3104901ce10284e5024e177c86e81a280c3190c26888cd18ad017619184de80af121c47c8488805f0c0413c401d856e0c6400e84b50cba1a0c00280190872190c522805d1ec6015c45191db03ea0184086810b06c21ecc0174061891a190c32e8683096a294c02a87650af602a43d3833f02f1015e25a805d00ae0ab406b8c4714a5017632e8683000a006421c86430d36179c723876508c5015e341831104da021c25a865d003210e432180d5054a09e404a81f510de00bc094810b02f100be321802f0596136c898401d80320bd4188865d0872190c18c8a450bca0abc06a904e800b00740028019017101065a48280803b12c43cd40058082006418884390c8622d40028ecd122e132434d810b07de0abc2a2801d03fe1afc4ca869b00ba11441b0805720190176188828101d2252c02bc65d1f75007634d8311074a06cc27b8c07050100161c28439116a010432180050cba2eb42588005043e19741bf8385087222d402083110c8600741d383a900ae21b402e80ad190620fa02ecc47117a0a5414d827680af1974188832d10da060c0c9804a803b12c4002821f0cba) (ReplayFast.packedGroup 6 0x284404f8a13006a256402380390c8e00343a38a0a806b0134505801d1422027c01a893913da177403d40478a760074508809f1426191c33d8035024e40cc06287d702aa176c505804d12b101162e1800e806b007450884e51416113c4dd8045001a00e44fd8495206601344ac809f142600d44f64045801a40cc01c804d12b2027c509867b105627b407287ab006a3ba424f808f0c26003a01ac5e11ce500763cd84b91c86028c3cd84b3157e1c6c0078491003a27ec1ce81d300b6282c1b9806d0ead007600e86a301410076509801d00b6282a00dd0fd21ea0134896401180a6004434a8699003600d4320820f008e30fc0f88a59008a187c05c80410cf218646ee80110d2a1a6401a8641041e011c61f80b90082034c38b8246806b011400883d9006a0b4c63b80b900c2310c11f8bfe80c30b4c01ac64300c2044c34a80b90d3201ac14080350c8218fc05b406b80c22de400840618036004405c86970d321a540b48b7b170208fc42b4045802202e434c869500c2283402240619fb60042022c0110086004400d804502d205d401a806100d6032401a86410c7e2eba035c0b916f62e04134800080c318fc4b14045806a006c00880b90c821a6431f86430d2a1e9472d828115be018405b403580220114035803507b231da01ac01b002200d40b7863f017501ae00d8011109a00d2022c0450036004401a816f130e124400886190c3e3f72022c01b002200d4358816f01b617a405c86990d2a145c0e1870304f201146dd854d00e5011605c86990d2a006c00880350d62036c0e1870304f205bc321806b00ea1b640224075813e23ec24e899880d701d4008803500d61fe45c5406b80360044035803480eb006c00880350d62036c0e187030a2e01fc03a806b8a960f64035407f8bd20b4c6dd407581721a6434a8279013e0b4c6218bff185e09844b24035800e01d416980350a2e027c00d85e900221f3403f817518ed01fe321832a80eb006c34b86990d2a01840038856806b004430c861f006a0f647ee40618022190c0b48112806b00d4030406b802218fc321817509a10186321800f00e2006c00886190c3e0bc4030817502ba1222030c6410c7e190c2688c7700ea2e2a01ac01b00221a5c3b185568037004400d83d9006a004430c861f202a201a01ac0110c32190c30f8807219603bc809401b98b6003c00886410c86006c62883b9076a315c5378c4e8037006c31f8061001e004434b86990d2a00d462783bf18ae1dec0b8819d17ae06840218b64806b0044320864323e1006e320863f0c8610a40078c5b071a313c0038a3a8023004400d80b90d2e1a543038413085210b401a405381721a5430340358d5a0a8c03f4011806a01ac0084035806a003c00883c500a5004601a8011163603841698b1702a62cc2008c00f006a124408d8011166a03345a24011806a124432086190c86187c169848b00222c5a01ac035167e035400780bd0c82190c01a89b901722cb4591823f168900d605c86410c8601ac06780d5188600d463140d588de006a067c00f0786006c035846f18ed01ae007806b01aa02e461e823d019e2fe206ac00f077a02e4624823d019e300a01ac3531c06035200dc01b0c82190c1c6803481ab090c11e8c02806b006c06f8035001e0f0c1db80b90d2a03543038c6b046e08f461088a91805035605c8c48806b02e461d824318c9006e06e801b01721a5430383cd085a00d46c2401b8c32187c24286190c3e122405c80df003631141218c78806b0b7457f8b528037037c01a8429085a037400d815917c5006e06f80b90d2a181c216801b04862f4c20f80d7181500d61e480b9006a47dc1218c3a806b02e401a8c43048631da01ac53d029600d436786ff01a9037606f80e9017233f407380dd085202e467e80e30396077a073c0b919fa190431f8643001e03b40308555071a039c62b40ed817233f406ec6970d321a5406e815b10ba0672074c6190c3e12246c283cd001e037c3f286190c3e12246c283cd01be02e43208643186e313c1a98e03047a2fca073c3c1189d037e30c861f01be122406f8d85079a02e434a8607168a039c2d280d7164d039e5a286410c7e167206fc0b90c7e190c34a80df01c22cfc23a80e709a210b43038b4500362d4a073c6410c8610a4007838d017b02f45a240e181722cb434c863f0c861a541698b1701de45048188b1305022c8c134889f024610a400740df966205840a987f481bb02e40a9814f19f903560da81d4819b0efc1e18b3e808b02e40228b6116aa09845ae40538d2e1a6434a800f019a035402982d310ad035e05c823b04722cb206ac6410c860f245bf40cf80aa190432184f7072901ae03580bd01b903361e283c118c902f605e8c61167102f61da83bd166902ee09382f481731904157820f0c7e0cec62d8bf3000e2eba039c6410c861f4c03988f0816f2ebc5bd401180a62dfa007c01120ca00447218011016e00443cd84b30072003c0088abf0ce200443cd89db0ada023c24880bb0226074c1c680770eae37c470d8243068e383a007c9e30022016c06289d90bb2003c2f5864d01721f84421400f93d2004402d800e8173004428588a713b502de02d89e08023279c05b80b9022218e4008856d09ca00843d487db0e8102e64f380b7000e004434580b913c2139401087a9018a))) (q (q (ReplayFast.packedGroup 6 0xbc84181d301ba1dcc7e4851701ce0f7401940dba296006401340d586ce245c0244061804e018406240cd8852369406680d5003f003401b8007022a009c2ef8045003e15dc3c2874b01b303ac05140d5899a1e6a066cda520ca03ca065cd5104e6335204cc02d220a032a03dc09900f50186003855d0bae04742d3403d818a19fc02a87a301461d2409c402d86ce0334003800b23f2017401680f5041e035433d8b57007a024403040d580aa18ec3d18749014603ac01340cf808a001a066c0cb23f2178c87a85611f5600dc3b790ff10aa17b2065c8a70196032408d40cb914e046c1c285b7000d00263328008801f0eec007406d80da003a064c5bd001d030e1e1800e8183124c00740bd89a614e205bc4d307e102ae2698fcc8143134c0cb401d8a42007204cc18f0039024e288801c8117110400e40878d0a007203fc04d012501be369853880cf0334435405f9e7a025a010c02101d1015608180c913a624e2024c371001d010e08a85a680170c6418f800a802301c4165400b80161e6c259800b0ca600443cd87630ce5004602a800b00b6012411680110086145405b820f031901563d9874c8023002c38d800b0022194c024868320b601540db40118ca61a0c008816280ab0354729400b8146002c02a805d806e045202ac0070bba012408d855b008600e404f85050b6e10fa024c06f013217d402484a7022a083c5b78321063e0c6432d88c90d0602f40628217116e033c510865b0d0611e4050870480932dbc02e8755038d010e06d800d000e10a4062800f0ada032c4cd91590b3600742f4811b0b6a041c0d380a280830f741f0801d0d1a037a01bc5e5062200dc40a82af11724394213842f053a030c18b8086806f00b402680ab003e001c15785e5018a00842ae88b901ee45cc2f4824501b2173c2ba8540805b02ac02488cb062217940208513043234fc03f80c5015600b400e8311055e179412f8fef0182022c02183f30e6a2cbc5948b3d067a0a1c02f83e32006066401b404186222054157804d0bca047c06c80e30a820104444806709ee01540ff82f4823f0abc05585e522e502ae2f2842d1172205421282af06220db40434031807a02ac12a8030800f001c5114033800e00ca08ec00723a901a6003806881fb001c07e411b800e28a208ac007175d044600391768217001c389401f800e007a083c007147504160038a788207001c5d840f5800e269a079c00715bd03b60038b1081d3001c88440c9800e2b4a05ac007108d02ae0038a488147001c4fb409f800e275204bc007138902060038a0480d7001c4d04061800e26ca01ec00715c900c60038a6c805f001c5184027800e258a010c007009a293a005c04d004d002634382c10079001e0058007005e00c4010802f0012001c3918685001600bc5388faf01010086017804d003a002c01087a90c721744055400b800e002c002802f000e002c0048385012e1ecc48b838520de01443574007805e001c2b0806b0bc6002c88788610ff5001e04f80a314ee01ac0308abf005e001c02680b5019203a42ed896881d32afc53b8a57000e03a4535896881d3001c5678ae30bc21b0c52340c994ee001c06489b112de1b0c4b940c9949a1ebc3c58abf019209744b58990819325d44e48966816b001c05a898b135a1e242b940b594ee2afc00389690f1216fa051c02f009a01ac04bc02f0bc6002c2f780f2805700a400a802b045101ae017804d00421ea40308abf013e18e466488b280c30034017c4f5013e00bc0748a24805f03141888061005e179406480070e1e1ea407485a901da02d2030c02f0bca001c38787ab01d20c3c064806a805f03a401780070e1e1ea431c8ffd15a100be04f8061005e025c1888fbb05522d2c183402f80c203d400e86850bca0c443328441055e00bc14d80a281eb001c82940618626205403080f3884a10b41b640ed88a603a627280970406049c186802081cf13bc00e40e58fee0072070c36f001d037e1fc878681bb19ec08e40db8972428a008c0110569035e0088214805f004401740d580222f7a069c01108f5033e0088700819b004430640c980221f2a05ec01102e502ee0088b74817300448e740b780221fca051c0111905028600891e680ff0044857407d8022459203dc011057d01d60088bec80e7004446b4071802207d2029c0110d4100f6008863680670314511917715a63c0a00dc0110252120c28f4013a03a343c0fb8227041a02b418882a480170184005801b00c20134003800b013e003c00680710c72295c33487a90f5e1e2c01c80c50ed6317c01e400b80c2014c2f18881001615840038085168e25f2005c0610bc6319c33380530066003c0048007181a01cc00984d90af6002c46e807c802701842f18053006601cc6338c0d000e00342bf8085168e45cc008833b05a2004c22d8efa80e70acc8b64053809a0182009c061001e1244009805280c3003c27289bf00c2171427a8011013e1394512870f0f560c442f287cb00d7007431c89f108a634da030c09f144a171433d8039093e018427d801d119627fc4f8836f08a60932030c09f144a00e433d864b131a1c92009c00f000e12440068071001213643d280af013e10e4009815d02d23f1c7bf893700ad014e432893307720f14695404787060e2c17c40358942003a00ec0c5003a) (ReplayFast.packedGroup 6 0x3c04f84e70116198408880b91d35004e008800b005e19ec0068039010200dc0138abf1f4a00842f190f50236003c3df87a1013e1d2c38c8185012e00ec0608ea909a204bc09e858506ce0362008c037022a43d408d800b005e19ec0068027157e3e9401087a30f1a003c0628111007d003e01b8004801b003402e80cd1bfe00dc08984bb07f601a46cc4009820a00160018055000a17a4004800f021243d2007c00b0042001c08a810b001d002600580fd02350016010805500063e94005802f0cf61ee478f831300bd000e45380050006033c004400f818a03b40524009914e000c003800500120124051400980aa001c21580c48007178c0018b4f000a002421c8c67001e3dfc52986fb21fa41bc23480230c4a159405780bf181a45cc4178797026a00547f0400f8bc600140018b4f001e12d40478011013224ec063816480230044453800f096a116c2f1800500062d3c004843908ee04d401480f900263df4315804d00c6009c5ed809904ae3a7403a80fe80270b9c016804e8023000c5a78005226d003e1c585e318ce002c0018b4f000a229c0048f730126004c00c857b010a003c33091a9002202f40e1918a802300140018b4f0bc6319c7b9809300321a4421c80710912121400d80a70021003e0018f73000a2d3c2f18c670716024c00488a7002600642bd8085181a003c0bc8147090d003e0028003169e178c633838b1ee6024c00488a700260064348800b025204b400e800f0047002c5ed8a410bfe1aa2007c09323a2178c6338c0d023615ec042869f0716002c7aa8f75019200e43e380c5006202a40658041001e3c3a00ec0d31eaa02f200cc00b21ea3df4606856505fa162c8548f55025a02f2009c5e3002643d48d882f51f121b12009c57b010a023c01b82f506be29c45854003914e007400180370c6900467f0917280070034005801d003211542be857b096a01440028009087201cc0098085000645cc3029137015e054c08c87c700de015a001c8a7000a006422a801d0afa01cc2bd808500a2002400983830e86004403a811b181a180c001401d803a001437d845f02ed00760048b9b003200742b28022803b0064004801d173611541c1812d021a03bc21c80250112195c240807f06d1009645380c50032002400e8b9b08aa0e0c0868151096a03bc002843900460094885804b0902120c41380e5016e00ac05183e101223704649800f1b7900ae4538026804711541c188a7016a239200ec01d0d3a00242e480ef012a007434e838b0b0d007600e80090b9203bc1c58a64803b178c00c805900a50066002800908721a6c34f846108ba006400e888501e218cc31285650ac2008c2e4861702f5008e0048b9b1b5e07fa00ec01901de118434f869b001201442bf86331156136a00cc45d000a162c00c4011801210e4330897d00fa004200cc4610d3615fa002c0090962002c00283850fde0e4c16a82510d3e093c319856500a2050407788ab0b2d001600584b10872007466c8931039a00145a78f730126109405e4005803a24c421c84b119b207341d486610012229c003863b000a03d4005871101de21c445a8429146e0f6c21290ff06ce118401e806f003201ec496401d914e046c0028055022a001c2ad80f5001600bc2db85828033022404680228013002402d80191ece20f420e80b3063e007422a8093063a02f200ec019096a0c7c00480b31ece20f420e831309d60bb4097838507160e0c0be841908c20074011c0b100dd00660048019006600d41c283832362008c41391f30056021c05b88550e86189a015c0090bc60e0c21c804709ba1ff4015806508b602ea011c023006b00242f18439003219940048033008620442c285610236019c049831300c201ac01a8f7e80d700cc004810f08ba09441f44067801210e400c86650066010c2c2856100b211a40878397066a00aa02cc68f01f5010e538820d021e01c43488468806700240198009071643f408d80190d72005c189843915ce1e4c0498f7f00c200d6049800b01d20ff406280a3007201047e8403387161bea004c8a7006600a400b843900121a4400c809d0cca01c40498313014200d2019c009003203d485d80330d22199421c80590422035c04181ff0922023c049867f0a2613e43df877700850166004809300b20186189831d01550166004801901ea42ec0038061104e475c7bf849114a6023c00c80930cfe144c27c87bf0eee0164411806a80b3024c27c80590145018600c8035822a00d202cc67f0f7e1be404880590202035442940598356062c02c403580120064049803500b30c4c04f4035831601a46bb4033914e02d2004c0330012440c0ec8116803b06ec033400980aa00d4019811710220074092808f0012002c08280550032001c01390830ee6010e4118038806b002400c845506ce002c0828060803b00240058105000e00cc76681170fce046c2ad8367003203d402a80428013001c0198019087200242ac8055006a20441b381171ece007433f80f5008500d685d8033001600d476681170fce3d9c08d851700320154013802f01a2031201ac687217610e401080b50072019c047803500b100ce00c8439169e452c5e18293000e42ec0478cbd01b6177c019805980aa002c01c802f01ba145c28c805901cd00ce02a80070bbe002c85d81050072)) (q (ReplayFast.packedGroup 3 0x1c6c0058165000a074c0038c9d018604ea002c0010e36000c002400b80021d8c3cd400987be0002003c001008a016c5dc40058002016c1c640018006001c000811305da00dc0068abf1f4a009c04b80050012027a000c037001a2afc0038fa5000a0004079802705da027c04b8009901e0312000c00b006e00240068abf000e3e9401087bf0df201a401c81ad0002074c7f6870d013a026c866808f002e02b4176822702fd0036214801e800f015401b8005006e0444003800b005e009c1018fa500423a1c385806904d5001e7d280210016003455f802f0cf600dc00987bf0ece009c00381a9023600445fa80390102) (q (ReplayFast.packedGroup 2 0x1e438d806d00121e6c003800320ce052400289ff071a27c40708d3c800b000403c871b00da000c00280771a790026000879b097200e403c8e430e361244001804500b62ee40e9882300021dd437680790f361c6c248806d0299001e000879b0972390c38d8363000201e43cd84b90072002472180030226) (ReplayFast.packedGroup 0 0x100b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29193 : (runProg 6 (evenMask 217) (s29193,get4 s29193 0) p29193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h78 h84 h90 h95 h96 h102 h104 h107 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have good : Claims4 f s29193 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4208,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R Z5377 u26 26) u90 90),Z859,Z859⟩,⟨Z1977,Z6392,Z1977,Z1977⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7091,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4476,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z5657 u102 102),Z1128,Z1128⟩,⟨(R u107 Z2234 107),Z6713,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7446 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4787 u26 26) u90 90),Z440,Z440⟩,⟨(R Z1472 u30 30),Z5842,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6810,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3491,Z7799,Z3491,Z3491⟩⟩,⟨⟨Z598,Z5256,Z598,Z598⟩,⟨Z1741,Z6126,Z1741,Z1741⟩,⟨(R Z2608 u116 116),Z6924,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4272 u26 26) u90 90) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R (R (R Z5404 u26 26) u90 90) u117 117),Z943,Z943⟩,⟨(R u71 Z2023 71),(R Z6442 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),Z7155,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4552 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z5687,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2260,Z6735,Z2260,Z2260⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7512 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z517 u43 43),Z4844,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5972,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u107 Z2428 107),Z6832,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3593⟩,⟨⟨(R u14 Z663 14),Z5296,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1790 u43 43),Z6192,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2656,Z6960,Z2656,Z2656⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z986 20),Z5453,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6512,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7294,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4648,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),(R Z5711 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2278 107),Z6758,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3333,(R Z7591 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z553,(R Z4885 u117 117),Z553,Z553⟩,⟨(R u96 Z1643 96),Z6016,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2477 u64 64),Z6863,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3661⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z5322 u26 26) u90 90),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1833,Z6268,Z1833,Z1833⟩,⟨(R u20 Z2681 20),Z7023,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5526,Z1077,Z1077⟩,⟨Z2180,Z6602,Z2180,Z2180⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7341 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4708,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1375,(R (R Z5748 u102 102) u117 117),Z1375,Z1375⟩,⟨Z2320,Z6786,Z2320,Z2320⟩,⟨Z3413,(R Z7690 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z582,(R (R (R Z5204 u26 26) u90 90) u117 117),Z582,Z582⟩,⟨(R u65 Z1703 65),Z6058,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6890,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨Z811,(R (R Z5357 u26 26) u90 90),Z811,Z811⟩,⟨Z1879,Z6340,Z1879,Z1879⟩,⟨(R u62 Z2792 62),Z7061,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4240 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R (R Z5390 u26 26) u90 90),Z897,Z897⟩,⟨(R u7 Z1995 7),Z6404,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),Z7103,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4494,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5664,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2238 107),Z6717,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z3181 62),(R Z7477 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4792 u26 26) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u95 Z1487 95),Z5856,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u62 Z2365 62),Z6815,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3519,Z7812,Z3519,Z3519⟩⟩,⟨⟨(R u14 Z606 14),(R Z5262 u102 102),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1754,Z6148,Z1754,Z1754⟩,⟨Z2613,Z6933,Z2613,Z2613⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4282 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z5410 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6456 u28 28),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2957 121),(R Z7168 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4566,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),Z5692,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2264 u43 43),Z6741,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7527 u28 28),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4849 u102 102),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u95 Z1592 95),Z5980,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R u107 Z2434 107),(R Z6840 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3620⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z5302,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u107 Z1799 107),Z6220,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2661 u116 116),(R Z6969 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4311 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R Z5462 u102 102),Z1032,Z1032⟩,⟨(R u121 Z2128 121),(R Z6526 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z7300,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4660 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R Z5716 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2283,Z6764,Z2283,Z2283⟩,⟨Z3351,(R Z7596 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z561,(R Z4899 u117 117),Z561,Z561⟩,⟨(R (R u96 Z1658 96) u128 128),Z6028,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u104 Z2485 104),Z6868,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3675⟩,⟨⟨(R u71 Z746 71),(R (R Z5328 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1845 104),(R Z6288 u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2729,Z7038,Z2729,Z2729⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4384,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z5536 u102 102),Z1088,Z1088⟩,⟨Z2187,Z6644,Z2187,Z2187⟩,⟨(R Z3092 u64 64),(R (R Z7360 u28 28) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4768 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1384 95),Z5766,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2330,Z6793,Z2330,Z2330⟩,⟨Z3427,(R Z7728 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z586,Z5210,Z586,Z586⟩,⟨Z1717,Z6076,Z1717,Z1717⟩,⟨(R u121 Z2548 121),Z6895,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3752⟩,⟨⟨(R u1 Z823 1),(R (R Z5362 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z6352,Z1897,Z1897⟩,⟨Z2825,Z7069,Z2825,Z2825⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4258 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R Z5395 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6410 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2942 57),Z7124,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u14 Z267 14),Z4511,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1158 71),(R Z5668 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z6724,Z2242,Z2242⟩,⟨(R u126 Z3198 126),Z7490,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4797 u26 26) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5871 u117 117),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2380 126),(R Z6819 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,Z7827,Z3547,Z3547⟩⟩,⟨⟨(R Z646 u78 78),(R Z5267 u102 102),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1761 u102 102),(R Z6162 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2623,Z6939,Z2623,Z2623⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4291 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z971 20),(R (R Z5417 u26 26) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6484,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u121 Z2961 121),Z7198,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4576 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),(R Z5698 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2270 107),(R Z6746 u116 116),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3318,(R Z7566 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u107 Z535 107),Z4861,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u95 Z1598 95),(R Z5990 u28 28),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u107 Z2440 107),(R Z6845 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3642⟩,⟨⟨(R u7 Z707 7),(R Z5309 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,Z6234,Z1818,Z1818⟩,⟨Z2665,(R Z6980 u116 116),Z2665,Z2665⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4328 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,Z5471,Z1051,Z1051⟩,⟨Z2159,(R Z6542 u28 28),Z2159,Z2159⟩,⟨(R u57 Z3033 57),Z7308,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4671,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5732 u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2294,Z6772,Z2294,Z2294⟩,⟨Z3359,(R Z7632 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z574,(R (R Z5194 u26 26) u90 90),Z574,Z574⟩,⟨(R u1 Z1672 1),Z6042,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2493,(R Z6881 u116 116),Z2493,Z2493⟩,Z3710⟩,⟨⟨Z758,(R (R Z5334 u26 26) u90 90),Z758,Z758⟩,⟨Z1853,Z6304,Z1853,Z1853⟩,⟨Z2743,Z7049,Z2743,Z2743⟩,Z3914⟩⟩,⟨⟨⟨Z182,(R Z4408 u117 117),Z182,Z182⟩,⟨Z1108,Z5544,Z1108,Z1108⟩,⟨(R u107 Z2222 107),Z6664,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7411,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4774,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1430,Z5774,Z1430,Z1430⟩,⟨Z2344,Z6799,Z2344,Z2344⟩,⟨Z3439,(R Z7750 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z590,Z5221,Z590,Z590⟩,⟨Z1724,(R Z6096 u116 116),Z1724,Z1724⟩,⟨Z2581,Z6900,Z2581,Z2581⟩,Z3757⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5367 u26 26) u90 90) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6360,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2839,Z7074,Z2839,Z2839⟩,(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4267 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z919 20),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2018 71),Z6424,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z7145,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4528 u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1167 71),Z5681,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,Z6731,Z2256,Z2256⟩,⟨(R u126 Z3206 126),Z7501,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4839,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5960,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2404,Z6825,Z2404,Z2404⟩,Z3575⟩,⟨⟨Z651,Z5276,Z651,Z651⟩,⟨Z1765,Z6176,Z1765,Z1765⟩,⟨Z2635,(R Z6949 u28 28),Z2635,Z2635⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4296 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z977 20),Z5447,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6496 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7253 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4622,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1250 57),(R Z5704 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u107 Z2274 107),Z6752,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3322,Z7584,Z3322,Z3322⟩⟩,⟨⟨Z547,Z4867,Z547,Z547⟩,⟨(R u96 (R u95 Z1635 95) 96),Z6002,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2451,Z6857,Z2451,Z2451⟩,Z3649⟩,⟨⟨(R u7 Z720 7),(R (R Z5317 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1826,Z6246,Z1826,Z1826⟩,⟨Z2674,(R (R Z6999 u28 28) u116 116),Z2674,Z2674⟩,Z3873⟩⟩,⟨⟨⟨Z88,Z4344,Z88,Z88⟩,⟨(R Z1073 u117 117),(R Z5521 u102 102),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2171,(R Z6560 u28 28),Z2171,Z2171⟩,⟨(R u121 Z3048 121),Z7326,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4688,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1370,(R Z5741 u102 102),Z1370,Z1370⟩,⟨Z2313,Z6781,Z2313,Z2313⟩,⟨Z3385,Z7663,Z3385,Z3385⟩⟩,⟨⟨Z578,(R (R Z5200 u26 26) u90 90),Z578,Z578⟩,⟨(R u65 Z1695 65),Z6048,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z6886,Z2507,Z2507⟩,Z3725⟩,⟨⟨Z791,(R (R (R Z5352 u26 26) u90 90) u102 102),Z791,Z791⟩,⟨(R u104 Z1862 104),(R Z6312 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 Z2780 62),Z7055,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3992⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4471 u102 102),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1124,Z5586,Z1124,Z1124⟩,⟨(R u107 Z2226 107),(R Z6702 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3124,Z7419,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z427 65),Z4782,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,Z5788,Z1464,Z1464⟩,⟨Z2348,Z6805,Z2348,Z2348⟩,⟨Z3456,(R (R Z7757 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z594,Z5248,Z594,Z594⟩,⟨Z1734,Z6112,Z1734,Z1734⟩,⟨Z2593,Z6919,Z2593,Z2593⟩,Z3763⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5372 u26 26) u90 90) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1945 u40 40),Z6374,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 Z2858 120),(R Z7080 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4224,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R (R Z5378 u26 26) u90 90) u117 117),Z864,Z864⟩,⟨(R u7 Z1990 7),(R Z6394 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7093 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4484,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5658 u102 102),Z1129,Z1129⟩,⟨(R u107 Z2235 107),Z6714,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7449 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u14 Z447 14),(R (R (R Z4788 u26 26) u90 90) u102 102),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1481,Z5846,Z1481,Z1481⟩,⟨(R u62 Z2360 62),Z6811,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3503,Z7800,Z3503,Z3503⟩⟩,⟨⟨Z599,Z5257,Z599,Z599⟩,⟨Z1746,Z6128,Z1746,Z1746⟩,⟨(R Z2610 u116 116),Z6925,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4274 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z5406 u26 26) u90 90),Z958,Z958⟩,⟨(R u104 Z2061 104),(R Z6444 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2954 121),(R Z7156 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4560,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5688,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2261,Z6737,Z2261,Z2261⟩,⟨Z3211,Z7518,Z3211,Z3211⟩⟩,⟨⟨(R Z518 u43 43),(R Z4845 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u96 (R u95 Z1589 95) 96),Z5974,(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,⟨Z2430,Z6835,Z2430,Z2430⟩,Z3595⟩,⟨⟨(R u14 Z667 14),Z5297,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1791 u43 43),(R Z6196 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2657,(R Z6961 u28 28),Z2657,Z2657⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4306 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z989 20),(R Z5454 u102 102),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6518,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7295,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4650,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R Z5712 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2279,Z6760,Z2279,Z2279⟩,⟨Z3337,(R Z7593 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z555,Z4887,Z555,Z555⟩,⟨(R u96 Z1644 96),Z6020,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6865,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3663⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1834,Z6272,Z1834,Z1834⟩,⟨(R u20 Z2682 20),(R Z7025 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4364,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z5527,Z1079,Z1079⟩,⟨Z2183,Z6614,Z2183,Z2183⟩,⟨(R u121 Z3059 121),(R Z7354 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4716 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u95 Z1378 95),(R (R Z5749 u102 102) u117 117),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2322,Z6787,Z2322,Z2322⟩,⟨Z3422,(R (R Z7695 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z583,(R (R Z5206 u26 26) u90 90),Z583,Z583⟩,⟨(R u65 Z1704 65),Z6060,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z6891 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨(R u1 Z814 1),(R (R Z5358 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,(R Z6342 u116 116),Z1885,Z1885⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7064,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4248,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z5391 u26 26) u90 90),Z909,Z909⟩,⟨(R u7 Z1996 7),Z6406,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R Z7105 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4496,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5665,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2239 107),Z6718,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 Z3191 62),(R Z7484 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z470,(R (R Z4793 u26 26) u90 90),Z470,Z470⟩,⟨Z1498,(R Z5858 u117 117),Z1498,Z1498⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6816 u116 116),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3531,(R Z7813 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u14 Z609 14),(R Z5263 u102 102),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1758,Z6154,Z1758,Z1758⟩,⟨Z2618,Z6934,Z2618,Z2618⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4284 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R Z5411 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2074 104),Z6468,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2958 121),(R Z7170 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4568,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5693,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R Z2266 u43 43),Z6742,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u95 Z3256 95),(R (R Z7529 u28 28) u116 116),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z525,(R Z4857 u102 102),Z525,Z525⟩,⟨(R u95 Z1594 95),Z5984,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2435,(R Z6841 u28 28),Z2435,Z2435⟩,Z3632⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5303 u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u107 Z1805 107),Z6224,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2662 u116 116),(R Z6972 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4316,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5463 u102 102),Z1044,Z1044⟩,⟨Z2136,(R Z6528 u116 116),Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z7301,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4666,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1282 u90 90),(R Z5726 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2284,Z6766,Z2284,Z2284⟩,⟨Z3352,Z7614,Z3352,Z3352⟩⟩,⟨⟨Z564,(R Z4900 u117 117),Z564,Z564⟩,⟨Z1659,Z6032,Z1659,Z1659⟩,⟨Z2487,Z6871,Z2487,Z2487⟩,Z3677⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5330 u26 26) u90 90),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1848,Z6292,Z1848,Z1848⟩,⟨Z2735,Z7040,Z2735,Z2735⟩,Z3882⟩⟩,⟨⟨⟨Z141,Z4392,Z141,Z141⟩,⟨(R Z1101 u30 30),(R (R Z5538 u102 102) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2188,(R Z6646 u116 116),Z2188,Z2188⟩,⟨(R (R Z3093 u28 28) u64 64),Z7385,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4770,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,Z5768,Z1391,Z1391⟩,⟨Z2334,Z6794,Z2334,Z2334⟩,⟨Z3430,(R Z7732 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z587,(R Z5211 u102 102),Z587,Z587⟩,⟨Z1718,Z6080,Z1718,Z1718⟩,⟨(R Z2556 u117 117),Z6897,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3753⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5363 u26 26) u90 90) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1919 u102 102),Z6354,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2836,Z7070,Z2836,Z2836⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4259 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5396 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6411 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2945 57),(R Z7126 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,Z4512,Z270,Z270⟩,⟨(R u71 Z1161 71),Z5670,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2253,Z6725,Z2253,Z2253⟩,⟨(R u126 Z3199 126),(R Z7491 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4798 u26 26) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5954,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u126 Z2386 126),Z6821,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,(R Z7828 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z647 u78 78),Z5270,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1762,(R Z6164 u116 116),Z1762,Z1762⟩,⟨Z2630,Z6940,Z2630,Z2630⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4292 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z973 20),(R Z5443 u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2083,(R Z6488 u116 116),Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z7200 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4582,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5700,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u107 Z2271 107),Z6748,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3319,Z7567,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z538 107),Z4862,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u95 Z1605 95),(R Z5992 u28 28),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨Z2441,(R (R Z6846 u28 28) u116 116),Z2441,Z2441⟩,Z3644⟩,⟨⟨(R u7 Z710 7),Z5312,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,Z6236,Z1820,Z1820⟩,⟨Z2668,Z6988,Z2668,Z2668⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4332,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,Z5489,Z1054,Z1054⟩,⟨Z2162,(R Z6544 u28 28),Z2162,Z2162⟩,⟨(R u121 Z3045 121),Z7309,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4672,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5736 u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2295,Z6775,Z2295,Z2295⟩,⟨Z3375,Z7639,Z3375,Z3375⟩⟩,⟨⟨Z575,(R (R Z5196 u26 26) u90 90),Z575,Z575⟩,⟨(R u65 Z1689 65),Z6044,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2495 104),(R Z6883 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3712⟩,⟨⟨(R u14 Z771 14),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u104 Z1855 104),Z6306,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2744,(R Z7051 u116 116),Z2744,Z2744⟩,(R (R Z3986 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4416,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1113,Z5564,Z1113,Z1113⟩,⟨(R u107 Z2223 107),(R Z6668 u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7412,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4776,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1439 96),Z5777,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2345,Z6800,Z2345,Z2345⟩,⟨Z3445,(R Z7751 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z591,(R Z5231 u117 117),Z591,Z591⟩,⟨Z1726,Z6100,Z1726,Z1726⟩,⟨Z2582,Z6901,Z2582,Z2582⟩,Z3759⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1923 u117 117),(R Z6362 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2848 u56 56),Z7075,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4268 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z926 20),(R (R Z5401 u26 26) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2019 71),Z6428,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2950 121),(R Z7150 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4534 u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5682,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2257,Z6732,Z2257,Z2257⟩,⟨(R u126 Z3207 126),(R Z7502 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,Z4841,Z493,Z493⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5962,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2411,Z6826,Z2411,Z2411⟩,Z3579⟩,⟨⟨(R u14 Z653 14),(R Z5288 u117 117),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1787 u43 43),Z6180,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2651,Z6955,Z2651,Z2651⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z980 20),Z5448,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2115 121),Z6502,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7255 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4624,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1251 57),Z5707,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2275 107),(R Z6754 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3323,(R Z7586 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z548,(R Z4879 u117 117),Z548,Z548⟩,⟨(R u96 (R u95 Z1637 95) 96),Z6004,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2454,Z6859,Z2454,Z2454⟩,Z3651⟩,⟨⟨(R u7 Z723 7),(R (R Z5319 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z6248,Z1827,Z1827⟩,⟨(R u20 Z2675 20),(R Z7014 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4347,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u117 117),Z5522,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2173,(R (R Z6562 u28 28) u116 116),Z2173,Z2173⟩,⟨(R u121 Z3055 121),Z7332,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4696 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 Z1372 95),(R Z5742 u102 102),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2316,Z6782,Z2316,Z2316⟩,⟨Z3386,(R Z7676 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z579,(R (R Z5201 u26 26) u90 90),Z579,Z579⟩,⟨(R u65 Z1698 65),Z6052,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z6887,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3729⟩,⟨⟨(R u96 Z794 96),(R (R Z5353 u26 26) u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1868 u116 116),Z6324,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 Z2781 62),Z7056,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3994⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4472 u102 102),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1125,(R Z5653 u102 102),Z1125,Z1125⟩,⟨(R u107 Z2228 107),(R Z6704 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7421 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4783,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5834 u117 117),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u62 Z2351 62),Z6806,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,(R (R Z7764 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z595,Z5250,Z595,Z595⟩,⟨Z1735,Z6114,Z1735,Z1735⟩,⟨Z2596,Z6920,Z2596,Z2596⟩,Z3764⟩,⟨⟨(R u65 Z853 65),(R (R Z5374 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1948 u40 40),Z6376,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2859 120),Z7082,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4192 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4226,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z877 20),(R (R Z5380 u26 26) u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1992 7),(R Z6396 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7096,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4486,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5659 u102 102) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2236 107),Z6715,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7451 u28 28) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4789 u26 26) u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u95 Z1484 95),Z5852,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u62 Z2362 62),Z6812,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3505,(R Z7801 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z602 14),(R Z5258 u102 102),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1752,(R Z6130 u28 28),Z1752,Z1752⟩,⟨Z2611,Z6928,Z2611,Z2611⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4275 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R (R Z5407 u26 26) u90 90),Z961,Z961⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6448,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2955 121),Z7159,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4562,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5689 u117 117),Z1182,Z1182⟩,⟨Z2262,(R Z6738 u28 28),Z2262,Z2262⟩,⟨(R Z3232 u64 64),(R Z7520 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4847,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u95 Z1590 95),Z5976,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u107 Z2432 107),(R Z6837 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3596⟩,⟨⟨(R u14 Z674 14),(R Z5299 u117 117),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u107 Z1793 107),Z6208,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2658,Z6964,Z2658,Z2658⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4307 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5458 u102 102),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6522,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3018,(R Z7297 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨(R u121 Z1277 121),(R (R Z5713 u102 102) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2281,Z6761,Z2281,Z2281⟩,⟨Z3339,(R Z7594 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z557,Z4888,Z557,Z557⟩,⟨(R u96 Z1646 96),(R Z6022 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6866,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3665⟩,⟨⟨(R u71 Z742 71),(R (R Z5325 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1838,Z6280,Z1838,Z1838⟩,⟨(R u20 Z2686 20),(R Z7032 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5528 u117 117),Z1082,Z1082⟩,⟨Z2185,(R Z6622 u116 116),Z2185,Z2185⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7356 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4720 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u95 Z1379 95),(R Z5752 u102 102),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2325,Z6789,Z2325,Z2325⟩,⟨Z3424,Z7714,Z3424,Z3424⟩⟩,⟨⟨Z584,(R (R Z5207 u26 26) u90 90),Z584,Z584⟩,⟨Z1706,(R Z6062 u28 28),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z6893,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z6344 u116 116),Z1893,Z1893⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7066 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4252,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5392 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z6408,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z7114,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4500 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5666,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2240 107),Z6719,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7486 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z481,(R (R Z4794 u26 26) u90 90),Z481,Z481⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5859 u117 117),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6817,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3534,Z7814,Z3534,Z3534⟩⟩,⟨⟨Z625,(R (R Z5264 u102 102) u117 117),Z625,Z625⟩,⟨(R Z1759 u102 102),Z6156,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2619,(R Z6936 u28 28),Z2619,Z2619⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4288 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5413 u26 26) u90 90) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6472,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2959 121),(R Z7192 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4570,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1222 96),(R Z5694 u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2267 u43 43),Z6744,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u95 Z3257 95),(R Z7544 u116 116),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4858 u102 102),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u95 Z1595 95),Z5986,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R u107 Z2438 107),(R Z6842 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3633⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z5306,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u107 Z1808 107),(R Z6228 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2663 u116 116),Z6976,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,Z5466,Z1046,Z1046⟩,⟨Z2151,Z6532,Z2151,Z2151⟩,⟨(R u57 Z3029 57),Z7303,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4668,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R Z5727 u102 102),Z1341,Z1341⟩,⟨Z2287,Z6767,Z2287,Z2287⟩,⟨Z3353,(R Z7616 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z572 u28 28),Z4903,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1663 1),Z6038,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2489 104),(R Z6872 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3707⟩,⟨⟨(R u71 Z749 71),(R (R Z5332 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1849 104),Z6296,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2740,(R Z7043 u28 28),Z2740,Z2740⟩,Z3883⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4396,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1103,(R Z5540 u102 102),Z1103,Z1103⟩,⟨(R u107 Z2217 107),Z6652,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7393 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4772,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1426 96),Z5772,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2336,Z6795,Z2336,Z2336⟩,⟨Z3434,(R Z7741 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z588,Z5216,Z588,Z588⟩,⟨Z1720,Z6092,Z1720,Z1720⟩,⟨Z2560,Z6898,Z2560,Z2560⟩,Z3754⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5365 u26 26) u90 90) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6356,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2837,Z7071,Z2837,Z2837⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4260 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R (R Z5397 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6412 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2947 57),(R Z7133 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z285,(R Z4516 u102 102),Z285,Z285⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5671,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2254,Z6727,Z2254,Z2254⟩,⟨(R u126 Z3204 126),Z7497,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4820,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5956,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6822,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3572,(R Z7838 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z649 u78 78),(R Z5273 u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1763 u102 102),Z6168,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2632,Z6942,Z2632,Z2632⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4294 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z974 20),Z5444,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u57 Z2089 57),Z6492,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4584,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z5701,Z1235,Z1235⟩,⟨(R u107 Z2272 107),Z6749,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3320,(R Z7568 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z540,(R Z4864 u117 117),Z540,Z540⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5998,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u107 Z2444 107),(R Z6847 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3645⟩,⟨⟨(R u7 Z714 7),(R (R Z5315 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1821,Z6240,Z1821,Z1821⟩,⟨Z2669,(R Z6990 u116 116),Z2669,Z2669⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4340,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,Z5492,Z1070,Z1070⟩,⟨Z2164,(R Z6548 u28 28),Z2164,Z2164⟩,⟨(R u121 Z3046 121),Z7320,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4676,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5737 u102 102),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2304,(R Z6777 u116 116),Z2304,Z2304⟩,⟨Z3382,(R Z7641 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z576,(R (R (R Z5197 u26 26) u90 90) u102 102),Z576,Z576⟩,⟨(R u65 Z1692 65),Z6046,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2498 104),Z6884,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3713⟩,⟨⟨(R Z783 u32 32),(R (R Z5338 u26 26) u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u104 Z1857 104),Z6308,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2772,Z7053,Z2772,Z2772⟩,(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨Z189,Z4420,Z189,Z189⟩,⟨Z1114,(R Z5573 u117 117),Z1114,Z1114⟩,⟨(R u107 Z2224 107),Z6672,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3120 u128 128),(R Z7413 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4777,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5781,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2346,Z6802,Z2346,Z2346⟩,⟨Z3454,(R (R Z7752 u28 28) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z592,Z5234,Z592,Z592⟩,⟨Z1729,Z6106,Z1729,Z1729⟩,⟨Z2585,(R Z6915 u116 116),Z2585,Z2585⟩,Z3760⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z6364 u28 28),Z1931,Z1931⟩,⟨(R u120 Z2856 120),Z7076,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4270 u26 26) u90 90) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,(R (R Z5402 u26 26) u90 90),Z932,Z932⟩,⟨(R u71 Z2021 71),Z6436,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),Z7152,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4540 u102 102) u117 117),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1171 71),(R Z5683 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,Z6733,Z2258,Z2258⟩,⟨(R u126 Z3208 126),Z7508,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z514,Z4842,Z514,Z514⟩,⟨(R u96 (R u95 Z1585 95) 96),Z5964,(R u96 (R u95 Z1585 95) 96),(R u96 (R u95 Z1585 95) 96)⟩,⟨(R Z2423 u43 43),(R Z6829 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3589⟩,⟨⟨(R u14 Z654 14),Z5290,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1788,Z6184,Z1788,Z1788⟩,⟨Z2652,(R Z6957 u116 116),Z2652,Z2652⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z982 20),(R Z5450 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2117 121),Z6506,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7288 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4636 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1253 57),(R Z5709 u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2276 107),Z6756,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3326,(R Z7589 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z550,Z4881,Z550,Z550⟩,⟨(R u96 (R u95 Z1638 95) 96),Z6008,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2461,(R Z6861 u116 116),Z2461,Z2461⟩,Z3653⟩,⟨⟨(R u71 Z733 71),(R (R Z5320 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1828,Z6252,Z1828,Z1828⟩,⟨(R u20 Z2676 20),Z7016,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4348,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u117 117),Z5524,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2175,(R (R Z6564 u28 28) u116 116),Z2175,Z2175⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7333 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4702,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u95 Z1373 95),(R (R Z5743 u102 102) u117 117),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2318,(R Z6783 u28 28),Z2318,Z2318⟩,⟨Z3388,(R Z7683 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z580,(R (R Z5202 u26 26) u90 90),Z580,Z580⟩,⟨(R u65 Z1700 65),Z6054,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z6888,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3732⟩,⟨⟨(R u96 Z803 96),(R (R Z5355 u26 26) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1871,Z6328,Z1871,Z1871⟩,⟨(R u62 Z2789 62),(R Z7058 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3996⟩⟩,⟨⟨⟨Z194,Z4473,Z194,Z194⟩,⟨Z1126,(R Z5655 u102 102),Z1126,Z1126⟩,⟨(R u107 Z2232 107),Z6708,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7437,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4784 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5837,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u62 Z2354 62),Z6807,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,(R (R Z7766 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z596,Z5252,Z596,Z596⟩,⟨Z1736,Z6116,Z1736,Z1736⟩,⟨Z2605,Z6921,Z2605,Z2605⟩,Z3775⟩,⟨⟨(R u65 Z854 65),(R (R Z5375 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1949,Z6380,Z1949,Z1949⟩,⟨(R u120 Z2860 120),Z7084,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4234,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z889 u26 26),(R (R Z5381 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u7 Z1993 7),Z6400,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7097 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4488,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5661 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2237 107),Z6716,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7466 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z4791 u26 26) u90 90),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u95 Z1485 95),Z5855,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6814,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3517,Z7804,Z3517,Z3517⟩⟩,⟨⟨(R u14 Z603 14),(R Z5260 u102 102),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1753,(R Z6132 u28 28),Z1753,Z1753⟩,⟨(R Z2612 u116 116),Z6932,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4276 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5408 u26 26) u90 90) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6450,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2956 121),(R Z7161 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4564,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5691,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2263 u43 43),Z6740,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7521,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z522,Z4848,Z522,Z522⟩,⟨(R u95 Z1591 95),Z5978,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u107 Z2433 107),Z6838,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3613⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z5301,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u107 Z1796 107),Z6212,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2660 u116 116),Z6967,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4308 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,(R (R Z5460 u102 102) u117 117),Z1028,Z1028⟩,⟨(R u121 Z2126 121),Z6524,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z7299,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4658 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z5715 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2282,(R Z6762 u116 116),Z2282,Z2282⟩,⟨Z3341,(R (R Z7595 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z559,Z4897,Z559,Z559⟩,⟨(R u96 Z1649 96),(R Z6024 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u104 Z2482 104),(R Z6867 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3674⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5326 u26 26) u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1844 u40 40),Z6284,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2722,Z7037,Z2722,Z2722⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4380 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,Z5530,Z1086,Z1086⟩,⟨Z2186,Z6632,Z2186,Z2186⟩,⟨Z3071,(R Z7358 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z387,Z4732,Z387,Z387⟩,⟨Z1381,Z5763,Z1381,Z1381⟩,⟨Z2328,(R Z6791 u116 116),Z2328,Z2328⟩,⟨Z3425,(R Z7716 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z585,Z5208,Z585,Z585⟩,⟨Z1712,(R Z6064 u28 28),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6894,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩,⟨⟨(R u1 Z819 1),(R (R Z5361 u26 26) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1894,Z6348,Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z7068,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4256 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5393 u26 26) u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6409 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2941 57),Z7120,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,Z4508,Z247,Z247⟩,⟨(R u7 Z1148 7),Z5667,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2241 107),Z6720,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3197 126),Z7489,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4795 u26 26) u90 90) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),(R Z5865 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z6818,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3545,(R Z7821 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z644,(R Z5266 u102 102),Z644,Z644⟩,⟨(R Z1760 u102 102),Z6160,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2620,Z6938,Z2620,Z2620⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4290 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R (R Z5414 u26 26) u90 90) u117 117),Z969,Z969⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6478,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2960 121),Z7194,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4574 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5696,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u107 Z2269 107),Z6745,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3258 u128 128),(R Z7562 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u107 Z529 107),Z4860,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u95 Z1597 95),Z5988,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R u107 Z2439 107),(R Z6844 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3641⟩,⟨⟨Z705,(R Z5308 u117 117),Z705,Z705⟩,⟨Z1814,Z6232,Z1814,Z1814⟩,⟨(R Z2664 u116 116),Z6978,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4324,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1047,Z5468,Z1047,Z1047⟩,⟨Z2157,(R Z6538 u28 28),Z2157,Z2157⟩,⟨(R u57 Z3031 57),(R Z7305 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4670,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5731 u102 102),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2288,Z6768,Z2288,Z2288⟩,⟨Z3355,(R Z7628 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z573,(R (R Z5193 u26 26) u90 90),Z573,Z573⟩,⟨(R u1 Z1666 1),Z6040,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2491 104),(R Z6879 u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3708⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5333 u26 26) u90 90),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u104 Z1851 104),Z6300,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2741,Z7047,Z2741,Z2741⟩,Z3895⟩⟩,⟨⟨⟨Z163,Z4404,Z163,Z163⟩,⟨Z1105,(R Z5541 u102 102),Z1105,Z1105⟩,⟨(R u107 Z2220 107),Z6660,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7399,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4773 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1427 96),Z5773,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2342,(R Z6796 u28 28),Z2342,Z2342⟩,⟨Z3437,(R (R Z7746 u28 28) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z589,(R Z5218 u117 117),Z589,Z589⟩,⟨Z1723,(R Z6094 u116 116),Z1723,Z1723⟩,⟨Z2576,(R Z6899 u116 116),Z2576,Z2576⟩,Z3756⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5366 u26 26) u90 90) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6358,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2838,(R Z7072 u28 28),Z2838,Z2838⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4266 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5398 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6420,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2948 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4526 u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1165 71),Z5680,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,(R Z6729 u116 116),Z2255,Z2255⟩,⟨(R u126 Z3205 126),(R Z7499 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4838 u102 102),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 (R u95 Z1582 95) 96),Z5958,(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨Z2401,Z6823,Z2401,Z2401⟩,⟨Z3574,(R Z7849 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R Z650 u78 78),Z5275,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1764 u102 102),Z6172,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2634,Z6947,Z2634,Z2634⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4295 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z976 20),Z5446,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2102 57),(R Z6494 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2964 121),Z7221,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4586,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R Z5703 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2273 107),Z6751,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z546,Z4866,Z546,Z546⟩,⟨(R u96 (R u95 Z1634 95) 96),Z6000,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u107 Z2446 107),Z6856,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3647⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5316 u26 26) u90 90) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z6244,Z1822,Z1822⟩,⟨(R u20 Z2670 20),(R Z6997 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3868⟩⟩,⟨⟨⟨Z87,Z4342,Z87,Z87⟩,⟨(R Z1072 u117 117),Z5502,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2167,(R Z6554 u28 28),Z2167,Z2167⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7322 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4680 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 Z1368 95),(R (R Z5739 u102 102) u117 117),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2310,Z6780,Z2310,Z2310⟩,⟨Z3384,(R (R Z7650 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z577,(R (R Z5198 u26 26) u90 90),Z577,Z577⟩,⟨(R u65 Z1694 65),Z6047,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u128 128),Z6885,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3715⟩,⟨⟨(R u96 Z790 96),(R (R Z5339 u26 26) u90 90),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1859,(R Z6310 u28 28),Z1859,Z1859⟩,⟨(R u62 Z2777 62),Z7054,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3990⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4469 u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1123,(R Z5583 u117 117),Z1123,Z1123⟩,⟨(R u107 Z2225 107),(R Z6694 u116 116),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7416,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4778,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z5782,Z1447,Z1447⟩,⟨Z2347,(R Z6804 u116 116),Z2347,Z2347⟩,⟨Z3455,(R Z7753 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z593,(R Z5247 u102 102),Z593,Z593⟩,⟨Z1731,Z6108,Z1731,Z1731⟩,⟨Z2586,Z6918,Z2586,Z2586⟩,Z3762⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5371 u26 26) u90 90) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1943,Z6372,Z1943,Z1943⟩,⟨(R u120 Z2857 120),Z7078,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R (R Z5403 u26 26) u90 90),Z935,Z935⟩,⟨(R u71 Z2022 71),Z6440,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),Z7154,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4548 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5685,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2259,Z6734,Z2259,Z2259⟩,⟨(R u126 Z3209 126),(R Z7510 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4843,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5968,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R Z2427 u43 43),Z6831,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3591⟩,⟨⟨(R u14 Z657 14),Z5292,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1789 u43 43),Z6188,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2655,Z6959,Z2655,Z2655⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z983 20),Z5452,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 Z2119 121),Z6508,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7293,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4644,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1254 57),(R Z5710 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2277 107),Z6757,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3327,(R Z7590 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z551,Z4883,Z551,Z551⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6014,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6862,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3658⟩,⟨⟨(R u71 Z736 71),(R (R Z5321 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1832,(R Z6256 u28 28),Z1832,Z1832⟩,⟨Z2680,(R Z7020 u116 116),Z2680,Z2680⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4352,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z5525,Z1076,Z1076⟩,⟨Z2177,(R Z6568 u28 28),Z2177,Z2177⟩,⟨(R u121 Z3057 121),Z7339,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4704,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u95 Z1374 95),(R Z5746 u102 102),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2319,Z6785,Z2319,Z2319⟩,⟨Z3390,(R Z7689 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z581,(R (R Z5203 u26 26) u90 90),Z581,Z581⟩,⟨(R u65 Z1701 65),Z6056,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6889,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R Z806 u78 78),(R (R Z5356 u26 26) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1876,Z6336,Z1876,Z1876⟩,⟨(R u62 Z2790 62),Z7060,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4475,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z5656 u102 102),Z1127,Z1127⟩,⟨(R u107 Z2233 107),(R Z6712 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7442 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4785 u26 26) u90 90),Z436,Z436⟩,⟨(R (R Z1471 u30 30) u31 31),Z5838,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u62 Z2356 62),(R Z6808 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3472,(R (R Z7768 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z597,(R Z5254 u117 117),Z597,Z597⟩,⟨Z1740,Z6120,Z1740,Z1740⟩,⟨(R Z2607 u116 116),(R Z6922 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3776⟩,⟨⟨(R u65 Z856 65),(R (R Z5376 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1950 u40 40),Z6386,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2877 u117 117),(R Z7085 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29193 ok29193)
